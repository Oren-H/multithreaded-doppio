import ConLecheX86.F2.Prove.Walk.CtxGoCuts
import ConLecheX86.F2.Prove.Walk.CtxGoC
import ConLecheX86.Prove.Walk.AbsGoRApp
import ConLecheX86.F2.Prove.Walk.CtxGoStep
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Heap.Narrow

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.CtxGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk.AbsGo (node_words fv_bit grow_tr)

open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxCode

variable [XHost]

omit [XHost] in
/-- Units `h + 1`, `h + 2` of a viewed application in a grown image are its children, inside the arena. -/
theorem absApp_word1 {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hg : Grow2 img img')
    {h f a : Nat} (hv : st.viewE? h = some (.app f a)) :
    img'.us.getD (h + 1) 0 = BitVec.ofNat 32 f ∧ img'.us.getD (h + 2) 0 = BitVec.ofNat 32 a ∧
      h + 3 ≤ img'.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨-, ⟨hf1, hf2⟩, hlen, hh⟩ := node_words hok hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewE hv)
  have hspan := hok.wf2.span h ent hent
  rw [hev] at hspan
  have hu : (Node.e (.app f a)).units = 3 := units_small rfl
  rw [hu] at hspan hlen
  have htop1 : (h : Nat) + 1 < img.top := by rw [hok.top]; simp only [Handle] at hspan ⊢; lia
  have htop2 : (h : Nat) + 2 < img.top := by rw [hok.top]; simp only [Handle] at hspan ⊢; lia
  have hl : img'.us.length = img.us.length := hg.len
  refine ⟨(hg.old (h + 1) htop1).trans hf1, (hg.old (h + 2) htop2).trans hf2, ?_, hh⟩
  simp only [Handle] at hlen ⊢
  lia

omit [XHost] in
/-- The load of unit `h + 2` (`movl 8(%r15,%rbx,4), %edi`), zero-extended, as the stepper writes it. -/
theorem absApp_hi {us : List (BitVec 32)} {r : BitVec 64} {h a : Nat} (hr : r.toNat = h)
    (hf : us.getD (h + 2) 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + 2) 0#32)).toNat = a := by
  rw [hr]; exact unit_val hf ha

omit [XHost] in
/-- The text's F_FVAR test on a 32-bit header unit is bit 8 of the unit (zero-extended). -/
theorem absApp_bit32 (u : BitVec 32) : (u &&& 256#32 = 0#32) ↔ ConLecheX86.Prove.Store.fld (u.setWidth 64) 8 1 = 0 := by
  have e : BitVec.setWidth 32 (u.setWidth 64) = u := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := u.isLt
    lia
  rw [← absApp_bit, e]

omit [XHost] in
/-- **The text's cutoff test is the model's**: the F_FVAR bit of a viewed node's header unit clear iff
`fvCut`. -/
theorem absApp_cut_iff {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) :
    (img.us.getD h 0#32 &&& 256#32 = 0#32) ↔ fvCut st h = true := by
  rw [absApp_bit32, cut_fv]
  have hfv := fv_bit hok hv
  have e : (img.us.getD h 0#32).setWidth 64 = hdrAt img.us h := rfl
  rw [e]
  have hlt : ConLecheX86.Prove.Store.fld (hdrAt img.us h) 8 1 < 2 := by
    unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)
  cases hb : st.hasFV h
  · rw [hb] at hfv
    simp only [Bool.not_false, iff_true]
    have : ¬ ConLecheX86.Prove.Store.fld (hdrAt img.us h) 8 1 = 1 := by rw [hfv]; simp
    lia
  · rw [hb] at hfv
    simp only [Bool.not_true, Bool.false_eq_true, iff_false]
    have : ConLecheX86.Prove.Store.fld (hdrAt img.us h) 8 1 = 1 := by rw [hfv]
    lia

omit [XHost] in
/-- An equal compare of a child unit with the low half of a register: the register holds the child. -/
theorem absApp_same_eq {u : BitVec 32} {f : Nat} {r : BitVec 64} {f' : Nat}
    (hu : u = BitVec.ofNat 32 f) (hf : f < 2 ^ 32) (hr : r.toNat = f') (hf' : f' < 2 ^ 32)
    (he : u = BitVec.setWidth 32 r) : f' = f := by
  have := congrArg BitVec.toNat (hu.symm.trans he)
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, hr] at this
  lia

omit [XHost] in
/-- The application arm's frame below its three words (`r` = the entry's `rsp`): the callee's return cell, a
reservation `D`, the rest. -/
theorem absApp_split32 (r : BitVec 64) {dd D : Nat} (h : 32 + D ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) (dd - 24) =
      memRegion (r - 32#64) 8 ∗ (memRegion (r - 32#64 - BitVec.ofNat 64 D) D ∗
        memRegion (r - BitVec.ofNat 64 dd) (dd - 32 - D)) := by
  have hr := r.isLt
  have e0 : r - BitVec.ofNat 64 dd = (r - 24#64) - BitVec.ofNat 64 (dd - 24) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e0, region_top_split (n := 8) (by lia) (by lia)]
  have e1 : r - 24#64 - BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, show dd - 24 - 8 = dd - 32 by lia]
  rw [region_top_split (r := r - 32#64) (n := D) (by lia) (by lia)]
  have e2 : r - 32#64 - BitVec.ofNat 64 D - BitVec.ofNat 64 (dd - 32 - D) = r - 24#64 - BitVec.ofNat 64 (dd - 24) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e2]

omit [XHost] in
/-- The same with the whole rest as the callee's reservation `dd - 32`. -/
theorem absApp_split32' (r : BitVec 64) {dd : Nat} (h : 32 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) (dd - 24) =
      memRegion (r - 32#64) 8 ∗ memRegion (r - 32#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32) := by
  rw [absApp_split32 r (D := dd - 32) (by lia) hd, show dd - 32 - (dd - 32) = 0 by lia, memRegion_zero,
    sepConj_emp]

/-- The callee's stack 32 bytes below the entry's (`32 + D ≤ dd`). -/
theorem absApp_stk32 {dd D : Nat} {r : BitVec 64} (h : StackAt dd r) (hD : 32 + D ≤ dd) :
    StackAt D (r - 32#64) := by
  have hr := r.isLt
  have key : ∀ j, j < D + 8 → ((r - BitVec.ofNat 64 dd).toNat + (dd - 32 - D + j)) % 2 ^ 64 =
      ((r - 32#64 - BitVec.ofNat 64 D).toNat + j) % 2 ^ 64 := by
    intro j _
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h.1 (dd - 32 - D + j) (by lia); rwa [key j hj] at this
  · have := h.2 (dd - 32 - D + j) (by lia); rwa [key j hj] at this

omit [XHost] in
/-- The low half of the key word, zero-extended, is the visited handle (`movl 16(%rsp), %eax`). -/
theorem key_lo64 {t : MachineData} (hh : t.regs.rdi.toBitVec.toNat < 2 ^ 32) (hc : t.regs.rsi.toBitVec.toNat < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (keyOf t)) = t.regs.rdi.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [keyOf, absKey, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The high half of the key word, zero-extended, is the cursor (`movl 20(%rsp), %esi`). -/
theorem key_hi_toNat {t : MachineData} (hh : t.regs.rdi.toBitVec.toNat < 2 ^ 32)
    (hc : t.regs.rsi.toBitVec.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (keyOf t >>> 32))).toNat = cOf t := by
  simp only [keyOf, absKey, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  unfold cOf
  lia

/-- The load of the high half of the key word (`movl 20(%rsp)` with the key word at `rsp + 16`), as a memory fact
the stepping takes as an assumption. -/
theorem absApp_rd20 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} (r v : BitVec 64) (h : P ⊢ ((r + 16#64) ↦₆₄ v) ∗ F)
    (k : X86WP.MemRd (SepProp.Satisfies P) (r + 20#64) .W32 ((v >>> 32).setWidth 32) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) := by
  apply k
  have e : r + 20#64 = r + 16#64 + BitVec.ofNat 64 4 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e]
  have := MemRd.of_pts64_at (off := 4) (w := .W32) h (by decide)
  rwa [wordOfBytes_bytesW64 _ _ _ (by decide)] at this

/-- The load of the low half of the key word (`movl 16(%rsp)`), as a memory fact the stepping takes as an
assumption. -/
theorem absApp_rd16 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} (r v : BitVec 64) (h : P ⊢ ((r + 16#64) ↦₆₄ v) ∗ F)
    (k : X86WP.MemRd (SepProp.Satisfies P) (r + 16#64) .W32 (v.setWidth 32) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) := by
  apply k
  have := MemRd.of_pts64_at (off := 0) (w := .W32) h (by decide)
  rw [wordOfBytes_bytesW64 _ _ _ (by decide), Nat.mul_zero, BitVec.ushiftRight_zero,
    show r + 16#64 + BitVec.ofNat 64 0 = r + 16#64 from BitVec.add_zero _] at this
  exact this

set_option maxHeartbeats 4000000 in
theorem r_appA {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : CtxArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f a f' : Nat) (st1 : Store) (ls : LS V) :
    (cuts V mk dd x R ra t).Region ((ctxGoC V mk dd).Outcome dd x R ra t) (.appA f a f' st1 ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut, hacc,
    hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, h1, h12, h2, hdi32, hrax, hext, hdf', hls⟩ := hpre
  have hka := kids_app hiok.wf hv
  have hkl := kids_lt hiok.wf hv
  have hfh : f < hOf t := hkl f (by simp [Node.kids])
  have hah : a < hOf t := hkl a (by simp [Node.kids])
  obtain ⟨hwf1, hX1, -⟩ := clE_grows' hiok.wf hka.1 h1
  obtain ⟨-, -, hda'⟩ := clE_grows' hwf1 (isSome_ext hX1 hka.2) h2
  have hrun := cl_app_run hv hfh hah h1 h2
  have hf32 := (kid_facts2 hls.img hdf').2.2
  obtain ⟨hw1, hw2, hlen3, -⟩ := absApp_word1 hiok hls.grow hv
  have hb1 : s.regs.rax.toBitVec.toNat + 1 < ls.img.us.length := by lia
  have hb2 : s.regs.rax.toBitVec.toNat + 2 < ls.img.us.length := by lia
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := StoreAcc2.of_grow hacc hls.grow
  rw [← h14] at hwS
  rw [← h15] at hwB
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  simp only [Mem3, Pushed3, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [absApp_split32 _ (D := mk) (by lia) hd64]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  have hhO : hOf t < 2 ^ 32 := hh32
  as_aux_lemma =>
    xrun hk
    ·
      have he1 := ‹ls.img.us.getD (s.regs.rax.toBitVec.toNat + 1) 0#32 = BitVec.setWidth 32 s.regs.r12.toBitVec›
      have he2 := ‹ls.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32 = BitVec.setWidth 32 s.regs.rdi.toBitVec›
      rw [hrax] at he1 he2
      have hf32h : f < 2 ^ 32 := by lia
      have ha32h : a < 2 ^ 32 := by lia
      have hff : f' = f := absApp_same_eq hw1 hf32h h12 hf32 he1
      have haa : s.regs.rdi.toBitVec.toNat = a := absApp_same_eq hw2 ha32h rfl hdi32 he2
      subst hff
      rw [haa] at h2
      have hsame := cl_app_same hv hfh hah h1 h2 hls.img.wf hls.ext
      xcut (.outA (hOf t) ls)
      · exact ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut, hacc,
          hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hsame, hrax, hhO, hls⟩
      · simp only [Mem3, Pushed3, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [absApp_split32 _ (D := mk) (by lia) hd64, ← h14, ← h15, ht]
        xnormt
        xsep hm
    all_goals
      xcallHe hc.app with (⟨ls.st, ls.img, f', s.regs.rdi.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)
        (frame := F)
      case F =>
        exact ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyOf t) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ slotAddr x t) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
          memRegion (s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 dd) (dd - 32 - mk) ∗
          V.cells s.regs.r14.toBitVec ls.vi ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗
          (x.wbase ↦₆₄* ls.ws) ∗
          ((s.regs.r14.toBitVec + 3680#64) ↦₃₂ x.low) ∗ (X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 277872640#64) x.cw ∗ PwCells s.regs.r14.toBitVec x.lim ls.pw) ∗ R
      case hd => have := x.lim.isLt; lia
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          StoreCells2, HotCellsApp2, HotCells]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hdf', hda', ?_, ?_⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · simp only [BitVec.toNat_setWidth]; lia
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact hacc2
      case hstk =>
        show StackAt mk (s.regs.rsp.toBitVec - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact absApp_stk32 hstk (by lia)
      case hend =>
        intro ra' a' s' hends hm'
        obtain ⟨hex, -, h14', h15', hdf'', hk'⟩ := hends
        refine Runs.done (Or.inl (go_end ⟨hex ▸ GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf'',
          kept_trans hkept hk'⟩ hm' ?_))
        xaf
      case hret =>
        intro s' _
        simp only [ConLecheX86.F2.Prove.Store.binC]
        refine absApp_openE fun st' => absApp_openE fun img' => absApp_pure fun hφ => ?_
        obtain ⟨hmk, hok', hgr⟩ := hφ
        simp only [afterCall] at hmk
        obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 hdf'
        obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 hda'
        obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkApp2_spec hls.img.wf hef hea hmk
        have hr32 := (kid_facts2 hok' (by rw [hdec]; rfl)).2.2
        have hvok' := hc.keep.app hmk hls.img hok' hgr hls.vok
        simp only [callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.outA s'.regs.rax.toBitVec.toNat ⟨st', img', ls.vi, ls.ws, ls.pw⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
            hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, ?_, rfl, hr32, LS.OK.after_mk hls hX hok' hvok' hls.vacc hgr⟩
          rw [hrun]; exact hmk
        · simp only [Mem3, Pushed3, LSCells, CxCells, LiftCells]
          rw [absApp_split32 _ (D := mk) (by lia) hd64, ← h14, ← h15, ht]
          xnormt
          xsep hm

/-- The facts of the cut `appA`, as a statement (read with `rw`, so that a stepped state is not unfolded). -/
theorem cuts_pre_appA (V : Tables2) (mk dd : Nat) (x : CtxArgs V) (R : SepProp) (ra : Int64) (t s : MachineData)
    (f a f' : Nat) (st1 : Store) (ls : LS V) :
    (cuts V mk dd x R ra t).pre (.appA f a f' st1 ls) s = (ArmA mk dd x t s ∧ x.st.viewE? (hOf t) = some (.app f a) ∧
        clEnterF2 x.d x.vs f (cOf t) x.st = some (f', st1) ∧ s.regs.r12.toBitVec.toNat = f' ∧
        clEnterF2 x.d x.vs a (cOf t) st1 = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        s.regs.rax.toBitVec.toNat = hOf t ∧
        Ext st1 ls.st ∧ (ls.st.decodeE f').isSome ∧ LS.OK x t.regs.r14.toBitVec ls) := rfl

/-- The memory of the cut `appA`. -/
theorem cuts_mem_appA (V : Tables2) (mk dd : Nat) (x : CtxArgs V) (R : SepProp) (ra : Int64) (t s : MachineData)
    (f a f' : Nat) (st1 : Store) (ls : LS V) (m : DataMem) :
    (cuts V mk dd x R ra t).mem (.appA f a f' st1 ls) s m = SepProp.Satisfies (Mem3 dd x R ra t ls) m := rfl

/-- The measure of the cut `appA`. -/
theorem cuts_meas_appA (V : Tables2) (mk dd : Nat) (x : CtxArgs V) (R : SepProp) (ra : Int64) (t s : MachineData)
    (f a f' : Nat) (st1 : Store) (ls : LS V) :
    (cuts V mk dd x R ra t).meas (.appA f a f' st1 ls) s = 9 := rfl

set_option maxHeartbeats 4000000 in
theorem r_appF {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : CtxArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Nat) (ls : LS V) :
    (cuts V mk dd x R ra t).Region ((ctxGoC V mk dd).Outcome dd x R ra t) (.appF f a ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut, hacc,
    hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, h1, hdi32, hls⟩ := hpre
  have hka := kids_app hiok.wf hv
  have hda := isSome_ext hls.ext hka.2
  obtain ⟨-, -, hdf'⟩ := clE_grows' hiok.wf hka.1 h1
  obtain ⟨va, hva⟩ := view_of_isSome hda
  have hcutI := absApp_cut_iff hls.img hva
  have ha32 := kid_facts2 hls.img hda
  obtain ⟨hw1, hw2, hlen3, hh32'⟩ := absApp_word1 hiok hls.grow hv
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hf32 := (kid_facts2 hiok hka.1).2.2
  have hc32 : t.regs.rsi.toBitVec.toNat < 2 ^ 32 := by simp only [absLim] at hc0; lia
  have hlo := key_lo64 hh32 hc32
  have hhi := key_hi_toNat hh32 hc32
  have hrdi := absApp_hi (us := ls.img.us) (rfl : t.regs.rdi.toBitVec.toNat = hOf t) hw2 ha32.2.2
  have hb2 : t.regs.rdi.toBitVec.toNat + 2 < ls.img.us.length := by unfold hOf at hlen3; lia
  have hbA : (BitVec.setWidth 64 (ls.img.us.getD (t.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat <
      ls.img.us.length := by rw [hrdi]; lia
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := StoreAcc2.of_grow hacc hls.grow
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Mem3, Pushed3, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [absApp_split32' _ (by lia) hd64]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, -⟩ := stack_top hstk (n := 24) (by lia)
  rw [← hsp] at hrs
  rw [ht]
  xnormt
  refine absApp_rd16 s.regs.rsp.toBitVec (keyOf t) (by xent) (fun hrd16 => ?_)
  refine absApp_rd20 s.regs.rsp.toBitVec (keyOf t) (by xent) (fun hrd20 => ?_)
  as_aux_lemma =>
    xstep 4
    rw [hlo]
    xrun hk
    ·
      have hlow : a < x.low.toNat := low_lt hrdi ‹_›
      xcut (.appA f a s.regs.rdi.toBitVec.toNat ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
          hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, h1, ?_, ?_, ?_, rfl, Ext.refl _, hdf', hls⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · rw [hrdi]; exact clE_old hk32.2.low hlow
        · rw [hrdi]; exact ha32.2.2
      · simp only [Mem3, Pushed3, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [absApp_split32' _ (by lia) hd64, ← h14, ← h15, ht]
        xnormt
        xsep hm
    ·
      have hz := ‹ls.img.us.getD _ 0#32 &&& 256#32 = 0#32›
      rw [hrdi] at hz
      have hcT : fvCut ls.st a = true := hcutI.1 hz
      xcut (.appA f a s.regs.rdi.toBitVec.toNat ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
          hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, h1, ?_, ?_, ?_, rfl, Ext.refl _, hdf', hls⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · rw [hrdi]; exact clE_cut hcT
        · rw [hrdi]; exact ha32.2.2
      · simp only [Mem3, Pushed3, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [absApp_split32' _ (by lia) hd64, ← h14, ← h15, ht]
        xnormt
        xsep hm
    ·
      have hnz := ‹(ls.img.us.getD _ 0#32 &&& 256#32 == 0#32) = false›
      rw [hrdi] at hnz
      have hcF : fvCut ls.st a = false := by
        cases hb : fvCut ls.st a
        · rfl
        · exfalso
          have h0 := hcutI.2 hb
          rw [h0] at hnz
          exact absurd hnz (by decide)
      xcallHe (hc.go32 (by lia)) with (CtxArgs.sub x ls) (frame := F)
      case F =>
        exact ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyOf t) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ slotAddr x t) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [ctxGoC, CtxArgs.sub, StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells, callEntry,
          MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [ctxGoC, CtxArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hls.vok, by rw [h13]; exact hr13, hd32, ⟨hk32.1, by rw [h14, hrdi]; exact hk32.2.sub hls (hk32.2.view hv) (by simp [Node.kids]) ((kids_app hk32.2.bok.wf (hk32.2.view hv)).2) (by rw [hhi]; exact Nat.le_succ _)⟩, by rw [hrdi]; exact ha32.2.2,
          by rw [hrdi]; exact hda, by rw [hhi]; exact hc0, by rw [hrdi]; exact hcF, hls.len, hnw, hls.memo,
          hls.stamps, hlim, ?_⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 32 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [ctxGoC, CtxArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hls.vacc, hwA⟩
      case hstk =>
        show StackAt (dd - 32) (s.regs.rsp.toBitVec - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact absApp_stk32 hstk (by lia)
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hret =>
        intro s' _
        refine absApp_openE fun st' => absApp_openE fun img' => absApp_openE fun vi' => absApp_openE fun ws' => absApp_openE fun pw' =>
          absApp_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive', hptop', hplc'⟩ := hφ
        simp only [CtxArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
        rw [hrdi, hhi] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls hda hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive' hptop' hplc'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [CtxArgs.sub, CxCells, LiftCells, callEntry, Reg64s.get64, Reg64s.set64]
        refine absApp_rd16 s.regs.rsp.toBitVec (keyOf t) (by xent) (fun hrd16' => ?_)
        xrun hk
        refine X86WP.Loop.exit_cut (C := cuts V mk dd x R ra t)
          (.appA f a s.regs.rdi.toBitVec.toNat ls.st ⟨st', img', vi', ws', pw'⟩) rfl (fun m hm => ⟨?_, ?_, ?_⟩)
        · rw [cuts_pre_appA]
          refine ⟨⟨⟨?_, ?_, ?_, ?_, rfl, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
            hacc, hwA, hnw, hstk, hiok, hd64⟩, ?_, ?_⟩, hv, h1, ?_, ?_, ?_, ?_, hX, isSome_ext hX hdf', hOK⟩
          · xnormt; exact hsp
          · xnormt; exact h13
          · xnormt; exact h14
          · xnormt; exact h15
          · xnormt; exact hbx
          · xnormt; exact hbp
          · xnormt; simp only [BitVec.toNat_setWidth]; lia
          · xnormt
            rw [clE_go_of (st := ls.st) hls.img.wf hda hcF hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · xnormt; simp only [BitVec.toNat_setWidth]; lia
          · xnormt; rw [hlo]
        · rw [cuts_mem_appA]
          simp only [Mem3, Pushed3, LSCells, CxCells, LiftCells]
          rw [absApp_split32' _ (by lia) hd64, ← h14, ← h15, ht]
          xnormt
          xsep hm
        · rw [cuts_meas_appA]; lia

end ConLecheX86.F2.Prove.Walk.CtxGo
