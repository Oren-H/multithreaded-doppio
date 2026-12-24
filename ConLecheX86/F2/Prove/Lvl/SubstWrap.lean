import ConLecheX86.F2.Prove.Lvl.SubstFacts
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.F2.Prove.F5c (SubstArgs lvlSubstC)
open ConLecheX86.Prove.Store.MakerTail (call0_of_sat bit9_setWidth)

namespace ConLecheX86.F2.Prove.Lvl.Subst
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Lvl

variable [XHost]

/-! ## The wrapper `lvl_subst`, against its contract `lvlSubstC` -/

/-- The cuts of `lvl_subst`: its entry, the loop of its parameter arm over the two lists (`lvl_subst__look`), and
its call of the walk (`lvl_subst__full`). Beside `MakerTail.cuts`'s pre (the stack pointer, the callee-saved
registers, the direction flag, `Kept`, the entry alignment, the contract's arguments and access facts,
`StackOK 0`) the entry and the call pin the four argument registers to the caller's state `t`, which
`lvlSubstC`'s post names (`t.regs.rcx` is the handle whose answer the post asks for). At the entry, where the cut
is entered, all four are `rfl`; the code before the call writes only `rax`, `r8`, `r9` and the flags. -/
inductive WCut | entry | look | full

/-- The entry's facts, at a state `s` of the wrapper's own frame. -/
def WPre (V : Tables2) (y : SubstArgs V) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (lvlSubstC V).args y s.noMem ∧ (lvlSubstC V).acc y s.noMem ∧
    StackOK 0 s ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
    s.regs.rdx = t.regs.rdx

/-- At the loop head `lvl_subst__look`: the handle `u` (`rcx`, a `param nm` node past the cutoff) also in `rax`,
the name `nm` in `r9`, the index `i < n` in `r8`, no name `ks[j]` below `i` equal to `nm`. -/
def WLook (V : Tables2) (y : SubstArgs V) (t s : MachineData) : Prop :=
  WPre V y t s ∧ ∃ nm i : Nat, y.st.hasLP s.regs.rcx.toBitVec.toNat = true ∧
    y.st.viewL? s.regs.rcx.toBitVec.toNat = some (.param nm) ∧ nm < 2 ^ 32 ∧
    s.regs.rax.toBitVec.toNat = s.regs.rcx.toBitVec.toNat ∧ s.regs.r9.toBitVec.toNat = nm ∧
    s.regs.r8.toBitVec.toNat = i ∧ i < s.regs.rdx.toBitVec.toNat ∧ ∀ j, j < i → y.L.ksL.getD j 0 ≠ nm

/-- The cuts of the wrapper. -/
def wcuts (V : Tables2) (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts WCut where
  lab | .entry => "lvl_subst" | .look => "lvl_subst__look" | .full => "lvl_subst__full"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (lvlSubstC V).args y s.noMem ∧ (lvlSubstC V).acc y s.noMem ∧
        StackOK 0 s ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rdx = t.regs.rdx
    | .look => fun s => WLook V y t s
    | .full => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (lvlSubstC V).args y s.noMem ∧ (lvlSubstC V).acc y s.noMem ∧
        StackOK 0 s ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rdx = t.regs.rdx
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((lvlSubstC V).pre y t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64 + 2
    | .look => fun s => s.regs.rdx.toBitVec.toNat - s.regs.r8.toBitVec.toNat
    | .full => fun _ => 2 ^ 64 + 1

/-- `lvl_subst` meets its contract when the regions of its cuts hold. -/
theorem wmeets_of_region {V : Tables2}
    (h : ∀ y R ra t (i : WCut), (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) i) :
    (lvlSubstC V).Meets 0 (Kraken.Labels.label! "lvl_subst") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  exact (wcuts V y R ra t).runs_label (fun i => h y R ra t i)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk,
      rfl, rfl, rfl, rfl⟩ hmem

/-- The ghost of the walk at the wrapper's call: the wrapper's store and lists, the number of pairs from `rdx`
and the handle from `rcx`. -/
def wrapArgs (V : Tables2) (y : SubstArgs V) (n h : Nat) : GArgs V :=
  ⟨y.st, y.img, y.vi, y.L, n, y.lim, y.lo, h⟩

omit [XHost] in
/-- The wrapper's post when no maker is called: the store and its images as they were. -/
theorem wPost_intro {V : Tables2} {y : SubstArgs V} {u r : Nat} {S B rsp : BitVec 64}
    (hφ : substLWF2 y.st y.L.ksL y.L.vsL u = some (r, y.st)) (hok : StoreImgOK2 y.st y.img)
    (hV : V.ok y.st y.img y.vi) (hVA : V.acc S y.vi) :
    (StoreCells2 B S y.img ∗ V.cells S y.vi ∗ y.L.cells ∗ LimitCell S y.lim ∗ StackCells y.lo rsp) ⊢
      ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
        ⌜substLWF2 y.st y.L.ksL y.L.vsL u = some (r, st') ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧
          V.acc S vi' ∧ StoreStep2 y.st st' y.img img'⌝ ∗
        (StoreCells2 B S img' ∗ V.cells S vi' ∗ y.L.cells ∗ LimitCell S y.lim ∗ StackCells y.lo rsp) := by
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro y.st)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro y.img)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro y.vi)
  exact SepProp.pure_intro ⟨hφ, hok, hV, hVA, step_refl _ _⟩

/-- **A return of `lvl_subst` from its entry frame with no maker called**: the System V return with
`lvlSubstC`'s post (the answer `rax`, the store and its images as at the call). -/
theorem ret_wrap {V : Tables2} {y : SubstArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : substLWF2 y.st y.L.ksL y.L.vsL t.regs.rcx.toBitVec.toNat = some (st.regs.rax.toBitVec.toNat, y.st))
    (hok : StoreImgOK2 y.st y.img) (hV : V.ok y.st y.img y.vi) (hVA : V.acc t.regs.r14.toBitVec y.vi)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.img ∗ V.cells t.regs.r14.toBitVec y.vi ∗ y.L.cells ∗
        LimitCell t.regs.r14.toBitVec y.lim ∗ StackCells y.lo t.regs.rsp.toBitVec) ∗ R)) :
    (lvlSubstC V).Outcome 0 y R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, trivial⟩
  rw [memRegion_zero, emp_sepConj]
  simp only [ConLecheX86.F2.Prove.F5c.lvlSubstC, MachineData.noMem]
  exact SepProp.Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (wPost_intro hφ hok hV hVA))) hm

set_option maxHeartbeats 4000000 in
/-- The wrapper's entry: the cutoff and the parameter test before the frame. -/
theorem r_wentry {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .entry := by
  xenter hk
  have hpre0 := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hV, hL0, ⟨hks, hvs, hdx⟩, hdc, hfit⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA0, hLA, hsa⟩, hstk, hcxt, hdit, hsit, hdxt⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hL : ConLecheX86.F2.Prove.F5c.LPLists.OK y.L y.st y.img s.regs.rdx.toBitVec.toNat := hL0
  have hdh : (y.st.decodeL s.regs.rcx.toBitVec.toNat).isSome = true := hdc
  have hVA : V.acc t.regs.r14.toBitVec y.vi := by rw [← h14]; exact hVA0
  have hrr : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.1; rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hn := ConLecheX86.Link.isSome_nodes_of_decodeL hdh
  obtain ⟨hhl, hh32⟩ := kid_lt hok hn
  have hax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = s.regs.rcx.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; lia
  have hail : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat < y.img.us.length := by lia
  have hbit : (y.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat 0#32).toNat.testBit 9 =
      y.st.hasLP s.regs.rcx.toBitVec.toNat := by
    rw [hax]
    have e := kidHdr hok hn
    simp only [hdrAt, BitVec.toNat_setWidth] at e
    rw [Nat.mod_eq_of_lt (by have := (y.img.us.getD s.regs.rcx.toBitVec.toNat 0).isLt; lia)] at e
    exact e
  simp only [ConLecheX86.F2.Prove.F5c.lvlSubstC, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
    MachineData.noMem]
  rw [← h14, ← h15]
  cases hlp : y.st.hasLP s.regs.rcx.toBitVec.toNat
  ·
    have hz : y.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat 0#32 &&& 512#32 =
        0#32 := by
      rw [and512, hbit, hlp]; rfl
    have m20 := noLP_ne20 hok hax hdh hlp
    xstep 4
    all_goals bv_pruneK
    xrun hk
    xend
    refine ret_wrap (by show _ + _ = _; rw [hsp]) hdf hsaved hkept ?_ hok hV hVA ?_
    · try dsimp only
      rw [← hcxt, hax]; exact substLW_noLP hlp
    · simp only [StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
      rw [← h14, ← h15]
      rw [hsp] at hm
      xsep hm
  · have hz : y.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat 0#32 &&& 512#32 =
        512#32 := by
      rw [and512, hbit, hlp]; rfl
    have hz' : y.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat 0#32 &&& 512#32 ≠
        0#32 := by
      rw [hz]; decide
    have har := hok.arena
    obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hdh
    rcases U with _ | u1 | ⟨u1, u2⟩ | ⟨u1, u2⟩ | p
    ·
      have hv := decodeL_inv hU
      obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
      simp only [tagOf] at htag
      have m20 := tagNe8 (tag8 (us := y.img.us) hax htag) 20
      xstep 4
      all_goals bv_pruneK
      xrun hk
      xcut .full
      · exact hpre0
      · simp only [ConLecheX86.F2.Prove.F5c.lvlSubstC, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
          MachineData.noMem]
        rw [← h14, ← h15]
        xsep hm
    ·
      obtain ⟨a, hv, -, -⟩ := decodeL_inv hU
      obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
      simp only [tagOf] at htag
      have m20 := tagNe8 (tag8 (us := y.img.us) hax htag) 20
      xstep 4
      all_goals bv_pruneK
      xrun hk
      xcut .full
      · exact hpre0
      · simp only [ConLecheX86.F2.Prove.F5c.lvlSubstC, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
          MachineData.noMem]
        rw [← h14, ← h15]
        xsep hm
    ·
      obtain ⟨a, b, hv, -, -, -, -⟩ := decodeL_inv hU
      obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
      simp only [tagOf] at htag
      have m20 := tagNe8 (tag8 (us := y.img.us) hax htag) 20
      xstep 4
      all_goals bv_pruneK
      xrun hk
      xcut .full
      · exact hpre0
      · simp only [ConLecheX86.F2.Prove.F5c.lvlSubstC, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
          MachineData.noMem]
        rw [← h14, ← h15]
        xsep hm
    ·
      obtain ⟨a, b, hv, -, -, -, -⟩ := decodeL_inv hU
      obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
      simp only [tagOf] at htag
      have m20 := tagNe8 (tag8 (us := y.img.us) hax htag) 20
      xstep 4
      all_goals bv_pruneK
      xrun hk
      xcut .full
      · exact hpre0
      · simp only [ConLecheX86.F2.Prove.F5c.lvlSubstC, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
          MachineData.noMem]
        rw [← h14, ← h15]
        xsep hm
    ·
      obtain ⟨nh, hv, hlt, -⟩ := decodeL_inv hU
      obtain ⟨hlen, htag, hfo⟩ := lnode hok.wf2 har hv
      simp only [tagOf] at htag
      simp only [FieldsOK2] at hfo
      have hX8 := tag8 (us := y.img.us) hax htag
      have hail3 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat + 3 < y.img.us.length := by
        lia
      have hnm : nh < 2 ^ 32 := Nat.lt_trans hlt hh32
      have hLn := hL.1
      xrun hk
      ·
        have hnpos : 0 < s.regs.rdx.toBitVec.toNat := by
          first
            | (have h2 := ne_of_beqF ‹(s.regs.rdx.toBitVec == 0#64) = false›
               simp only [BitVec.toNat_ofNat] at h2
               lia)
            | (rename_i hz0
               have h2 := ne_of_beqF hz0
               simp only [BitVec.toNat_ofNat] at h2
               lia)
        xcut .look
        · refine ⟨hpre0, nh, 0, hlp, hv, hnm, hax, ?_, rfl, hnpos, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
          exact lo_half0 hax hfo hnm (by decide)
        · simp only [ConLecheX86.F2.Prove.F5c.lvlSubstC, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
            MachineData.noMem]
          rw [← h14, ← h15]
          xsep hm
        · have := s.regs.rdx.toBitVec.isLt
          lia
      ·
        have hn0 : s.regs.rdx.toBitVec.toNat = 0 := by
          first
            | (have := congrArg BitVec.toNat ‹s.regs.rdx.toBitVec = 0#64›
               simp only [BitVec.toNat_ofNat] at this
               lia)
            | (rename_i hz0
               have := congrArg BitVec.toNat hz0
               simp only [BitVec.toNat_ofNat] at this
               lia)
        xend
        refine ret_wrap (by show _ + _ = _; rw [hsp]) hdf hsaved hkept ?_ hok hV hVA ?_
        · try dsimp only
          rw [← hcxt, hax, substLW_param hlp hv, look_none _ _ (fun j hj => absurd hj (by lia))]; rfl
        · simp only [StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
          rw [← h14, ← h15]
          rw [hsp] at hm
          xsep hm

set_option maxHeartbeats 4000000 in
/-- The wrapper's loop, as `r_look`. -/
theorem r_wlook {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .look := by
  xenter hk
  obtain ⟨hW, nm, i, hlp, hv, hnm, hax, hr9, hcx, hin, hne⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hV, hL0, ⟨hbx0, hbp0, -⟩, hdh0, hfit⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA0, hLA, hsa⟩, hstk, hcxt, hdit, hsit, hdxt⟩ := id hW
  have hL : ConLecheX86.F2.Prove.F5c.LPLists.OK y.L y.st y.img s.regs.rdx.toBitVec.toNat := hL0
  have hbx : s.regs.rdi.toBitVec = ULoc.addr s.regs.r15.toBitVec y.L.xb y.L.ks := hbx0
  have hbp : s.regs.rsi.toBitVec = ULoc.addr s.regs.r15.toBitVec y.L.xb y.L.vs := hbp0
  have hdh : (y.st.decodeL s.regs.rcx.toBitVec.toNat).isSome = true := hdh0
  clear hL0 hbx0 hbp0 hdh0
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hVA : V.acc t.regs.r14.toBitVec y.vi := by rw [← h14]; exact hVA0
  have hrr : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.1; rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  obtain ⟨hn, hks, hvs, hdec, hxb⟩ := id hL
  have hcap : y.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have htop : y.img.top ≤ y.img.us.length := by
    rw [hok.arena.len]; have := hok.wf2.top_le; have := hok.top; lia
  have hrb : RdOK s.regs.r15.toBitVec (4 * y.img.us.length) := hBw
  have hkA := uloc_acc hrb hLA.1 hLA.2.1 hks htop hcap hxb hbx hcx hin
  have hvA := uloc_acc hrb hLA.1 hLA.2.2 hvs htop hcap hxb hbp hcx hin
  have hklt : y.L.ksL.getD i 0 < 2 ^ 32 := uloc_lt hks hin
  have hvlt : y.L.vsL.getD i 0 < 2 ^ 32 := uloc_lt hvs hin
  simp only [ConLecheX86.F2.Prove.F5c.lvlSubstC, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
    MachineData.noMem]
  rw [← h14, ← h15]
  refine wpS_have (fun M => X86WP.MemRd M (s.regs.rdi.toBitVec + s.regs.r8.toBitVec * 4#64) .W32
      (BitVec.ofNat 32 (y.L.ksL.getD i 0)) ∧
    X86WP.MemRd M (s.regs.rsi.toBitVec + s.regs.r8.toBitVec * 4#64) .W32 (BitVec.ofNat 32 (y.L.vsL.getD i 0)))
    ⟨uloc_rd (by xent) (by xent) (by xent) hks htop hcap hxb hbx hcx hin,
      uloc_rd (by xent) (by xent) (by xent) hvs htop hcap hxb hbp hcx hin⟩ fun hrd => ?_
  obtain ⟨hrK, hrV⟩ := hrd
  have hn64 := s.regs.rdx.toBitVec.isLt
  xrun hk
  ·
    rename_i hb hc
    have hkne : nm ≠ y.L.ksL.getD i 0 := fun h => by
      rw [(eq32 hr9 hnm hklt).mpr h] at hb; simp at hb
    have hi1 : i + 1 < s.regs.rdx.toBitVec.toNat := by
      have h2 := ne_of_beqF hc
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h2
      lia
    xcut .look
    · refine ⟨hW, nm, i + 1, hlp, hv, hnm, hax, hr9, ?_, hi1, ?_⟩
      · try dsimp only
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact hne j hj
        · subst hj; exact fun h => hkne h.symm
    · simp only [ConLecheX86.F2.Prove.F5c.lvlSubstC, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
        MachineData.noMem]
      rw [← h14, ← h15]
      xsep hm
    · try dsimp only
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  ·
    rename_i hb
    have hkeq : nm = y.L.ksL.getD i 0 := (eq32 hr9 hnm hklt).mp hb
    xend
    refine ret_wrap (by show _ + _ = _; rw [hsp]) hdf hsaved hkept ?_ hok hV hVA ?_
    · try dsimp only
      rw [setW_ofNat hvlt, ← hcxt, substLW_param hlp hv,
        look_found _ _ i (by lia) (by lia) (fun j hj => hne j hj) hkeq.symm]
      rfl
    · simp only [StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
      rw [← h14, ← h15]
      rw [hsp] at hm
      xsep hm
  ·
    rename_i hb hc
    have hkne : nm ≠ y.L.ksL.getD i 0 := fun h => by
      rw [(eq32 hr9 hnm hklt).mpr h] at hb; simp at hb
    have hieq : i + 1 = s.regs.rdx.toBitVec.toNat := by
      have h2 := eq_of_beqT hc
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h2
      lia
    xend
    refine ret_wrap (by show _ + _ = _; rw [hsp]) hdf hsaved hkept ?_ hok hV hVA ?_
    · try dsimp only
      rw [← hcxt, hax, substLW_param hlp hv, look_none _ _ (fun j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < i + 1 by lia) with hj' | hj'
        · exact hne j hj'
        · subst hj'; exact fun h => hkne h.symm)]; rfl
    · simp only [StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
      rw [← h14, ← h15]
      rw [hsp] at hm
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_wrap {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (hgo : (goC V).Meets 0 (Kraken.Labels.label! "lvl_subst_go"))
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .full := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hV, hL, ⟨hks, hvs, hdx⟩, hdc, hfit⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa⟩, hstk, hcxt, hdit, hsit, hdxt⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hdc' : (y.st.decodeL s.regs.rcx.toBitVec.toNat).isSome = true := hdc
  have hsa' : StackArea y.lo s.regs.rsp.toBitVec := hsa
  have hneed' : y.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := hfit.2
  have hnn := ConLecheX86.Link.isSome_nodes_of_decodeL hdc'
  obtain ⟨hhl, hh32⟩ := kid_lt hok hnn
  have hslack : y.lo.toNat + 32 ≤ y.lim.toNat := by
    have := hfit.1; unfold ConLecheX86.Prove.F7.cStackSlack at this; lia
  have hneed := hfit.2
  have hspN : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat := by rw [hsp]
  have hcx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat =
      s.regs.rcx.toBitVec.toNat := by simp only [BitVec.toNat_setWidth]; lia
  obtain ⟨hsa32, hstk32, e32⟩ :=
    stack_down2 (m := 24) (n := 8) hsa' (by lia) (by lia) (by lia)
  obtain ⟨hrdF, hwrF⟩ := StackArea.guard (slack := 32) hsa' (by lia)
  simp only [ConLecheX86.F2.Prove.F5c.lvlSubstC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
    MachineData.noMem]
  rw [← h14, ← h15, ← hsp]
  try rw [memRegion_zero]
  rw [split32 (lo := y.lo) (r := s.regs.rsp.toBitVec) (by lia)]
  xrun hk
  xcallHe hgo with (wrapArgs V y s.regs.rdx.toBitVec.toNat s.regs.rcx.toBitVec.toNat) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells, wrapArgs,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]
    first | xent | xentU
  case hal =>
    show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [goC, wrapArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hok, hV, hdx ▸ hL, hdc, hslack⟩, hks, hvs, ?_, ?_⟩
    · first | trivial | exact hdx
    · first | exact hcx | trivial
  case hacc =>
    simp only [goC, wrapArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa32⟩
  case hstk => exact hstk32
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      any_of (by xent) hm'⟩))
  case hret =>
    intro s1 hres1
    simp only [goC, wrapArgs]
    refine wpS_open3 (fun st1 img1 vi1 hφ => ?_)
    obtain ⟨hmo, hok1, hV1, hVA1, hstep1, hext1, hdec1⟩ := hφ
    simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmo hVA1
    simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
    xrun hk
    xend
    refine Or.inl ⟨rfl, ⟨?_, rfl, ?_, sysv_ret_mem (by decide) ?_⟩, hkept, trivial⟩
    · rw [hsp]
      first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | simp
    · first
        | exact hsaved
        | exact ⟨rfl, rfl, rfl, rfl, by rw [← h14]; rfl, by rw [← h15]; rfl⟩
    · rw [memRegion_zero, emp_sepConj]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono
        (pointsTo64_memRegion t.regs.rsp.toBitVec ra.toBitVec)
        (SepProp.sepConj_mono_left (show (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img1 ∗
          V.cells t.regs.r14.toBitVec vi1 ∗ y.L.cells ∗ LimitCell t.regs.r14.toBitVec y.lim ∗
          StackCells y.lo t.regs.rsp.toBitVec) ⊢ _ from ?post))) ?sat
      case post =>
        simp only [ConLecheX86.F2.Prove.F5c.lvlSubstC, MachineData.noMem]
        refine SepProp.entails_trans ?_ (SepProp.sepExists_intro st1)
        refine SepProp.entails_trans ?_ (SepProp.sepExists_intro img1)
        refine SepProp.entails_trans ?_ (SepProp.sepExists_intro vi1)
        exact SepProp.pure_intro ⟨by rw [← hcxt]; exact hmo, hok1, hV1,
          by rw [← h14]; exact hVA1, hstep1⟩
      case sat =>
        simp only [StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
        rw [← h14, ← h15]
        try rw [hsp] at hm
        rw [split32 (lo := y.lo) (r := t.regs.rsp.toBitVec) (by lia)]
        xsep hm

end ConLecheX86.F2.Prove.Lvl.Subst
