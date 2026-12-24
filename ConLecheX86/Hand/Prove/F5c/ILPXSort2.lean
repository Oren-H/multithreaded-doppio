import ConLecheX86.Hand.Prove.F5c.ILPXCuts2
import ConLecheX86.F2.Prove.F5c.LPModelT
import ConLecheX86.Hand.Lx.ModelT
import ConLecheX86.F2.Prove.Walk.LiftGoFacts
import ConLecheX86.F2.Roots.Prove.F5c.ILPGoSort
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Prove.F5c.ILPGoFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.Prove.F5c (LPLists ULoc WalkCells StackCells StackFit LvOK u32Of)
open ConLecheX86.Prove.F5c.ILPGo (Frame7 bufAt IsBin any_frame any_absorb stackCells_room stackCells_split)

namespace ConLecheX86.Hand.Prove.F5c.ILPX.Sort

open ConLecheX86.F2.Prove.F5c ConLecheX86.Hand.Prove.F5c.ILPX ConLecheX86.Hand.Lx
open ConLecheX86.F2.Prove.Walk.LiftGo (node_words)

/-- The store's cells besides the arena units. -/
def SRest (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

theorem storeCells_eq (B S : BitVec 64) (img : StoreImg2) :
    StoreCells2 B S img = (X86WP.Heap.pointsToWords32 B img.us) ∗ SRest S img := rfl

variable [XHost]

omit [XHost] in
theorem mem7_eq {V : Tables2} (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) :
    Mem7 x R ra t ls w0 w1 w2 w3 =
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ lxOff x (keyOf t)) ∗
          ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ w3) ∗
          ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ w2) ∗ ((t.regs.rsp.toBitVec - 48#64) ↦₆₄ w1) ∗
          ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ w0)) ∗
        StackCells x.lo (t.regs.rsp.toBitVec - 56#64) ∗
        ((((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec ls.img.us) ∗ SRest t.regs.r14.toBitVec ls.img) ∗
          V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
          WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells t.regs.r14.toBitVec x.lxb ls.lxws) ∗ R)) := rfl

theorem lvlSubstC_pre_eq {V : Tables2} (y : SubstArgs V) (u : MachineData) :
    (lvlSubstC V).pre y u = ((X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec y.img.us) ∗ SRest u.regs.r14.toBitVec y.img) ∗
      V.cells u.regs.r14.toBitVec y.vi ∗ y.L.cells ∗ LimitCell u.regs.r14.toBitVec y.lim ∗
      StackCells y.lo u.regs.rsp.toBitVec := rfl

omit [XHost] in
theorem ofArgs_eq {V : Tables2} (x : GXArgs V) : LS.ofArgs x = ⟨x.st, x.img, x.vi, x.tws⟩ := rfl

omit [XHost] in
theorem ce_r15' (s : MachineData) (a : Int64) : (callEntry s a).regs.r15 = s.regs.r15 := rfl
omit [XHost] in
theorem ce_r14' (s : MachineData) (a : Int64) : (callEntry s a).regs.r14 = s.regs.r14 := rfl
omit [XHost] in
theorem ce_rsp' (s : MachineData) (a : Int64) :
    (callEntry s a).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := rfl
omit [XHost] in
theorem get_rsp (r : Reg64s) : r.get64 .rsp = r.rsp.toBitVec := rfl

theorem lvlSubstC_post_eq {V : Tables2} (y : SubstArgs V) (u v : MachineData) :
    (lvlSubstC V).post y u v = (∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
      ⌜substLWF2 y.st y.L.ksL y.L.vsL u.regs.rcx.toBitVec.toNat = some (v.regs.rax.toBitVec.toNat, st') ∧
        StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc u.regs.r14.toBitVec vi' ∧ StoreStep2 y.st st' y.img img'⌝ ∗
      (((X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec img'.us) ∗ SRest u.regs.r14.toBitVec img') ∗ V.cells u.regs.r14.toBitVec vi' ∗
        y.L.cells ∗ LimitCell u.regs.r14.toBitVec y.lim ∗ StackCells y.lo u.regs.rsp.toBitVec)) := rfl

theorem mkSort_pre_eq {V : Tables2} (y : MkArgs2 V) (u : MachineData) :
    (ConLecheX86.F2.Prove.Store.mkSortVC V).pre y u =
      ((X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec y.img.us) ∗ SRest u.regs.r14.toBitVec y.img) ∗
      V.cells u.regs.r14.toBitVec y.vi ∗ emp := rfl

theorem mkSort_post_eq {V : Tables2} (y : MkArgs2 V) (u v : MachineData) :
    (ConLecheX86.F2.Prove.Store.mkSortVC V).post y u v = (∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
      ⌜y.st.mkSort2 u.regs.rdi.toBitVec.toNat = some (v.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧
        V.ok st' img' vi' ∧ V.acc u.regs.r14.toBitVec vi' ∧ Grow2 y.img img' ∧
        (∀ w ∈ [2], Fresh02 y.img img' v.regs.rax.toBitVec.toNat w) ∧
        (Store.PadsOK2 y.st y.img.us → Store.PadsOK2 st' img'.us)⌝ ∗
      (((X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec img'.us) ∗ SRest u.regs.r14.toBitVec img') ∗ V.cells u.regs.r14.toBitVec vi' ∗
        emp)) := rfl

/-! ## Opening a callee's post; ends -/

omit [XHost] in
theorem sat_open3 {α β γ : Type} {A F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

omit [XHost] in
/-- The caller's frame out of a callee's frame at an end. -/
theorem drop_to {F R X : SepProp} {m : Mem 64} (h : F ⊢ R ∗ X) (hm : m ⊨ anyHeap ∗ F) : m ⊨ anyHeap ∗ R :=
  any_absorb (Satisfies.mono (sepConj_mono_right (entails_trans h (Entails.of_eq (sepConj_comm _ _)))) hm)

omit [XHost] in
/-- The return slot and the area below it as the area in the room form of a maker call. -/
theorem area_fold {Q Rest : SepProp} {lo r : BitVec 64} (h8 : lo.toNat + 8 ≤ r.toNat)
    (h : Q ⊢ (memRegion (r - 8#64) 8 ∗ StackCells lo (r - 8#64)) ∗ Rest) :
    Q ⊢ memRegion (r - BitVec.ofNat 64 (r.toNat - lo.toNat)) (r.toNat - lo.toNat) ∗ Rest := by
  rw [← stackCells_split h8, stackCells_room lo r (by lia)] at h
  exact h

/-! ## Arithmetic of the text -/

omit [XHost] in
theorem zx32 {r : BitVec 64} (h : r.toNat < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat := by
  simp only [BitVec.toNat_setWidth]; lia

omit [XHost] in
/-- A level handle that decodes is below `2^32`. -/
theorem lvl_lt32 {st : Store} (hwf : st.WF2) {u : Handle} (h : (st.decodeL u).isSome) : u < 2 ^ 32 := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp h
  have hi := ConLecheX86.Link.decodeL_inv hl
  have hv : ∃ w, st.viewL? u = some w := by
    cases l with
    | zero => exact ⟨_, hi⟩
    | succ a => obtain ⟨b, hb, -⟩ := hi; exact ⟨_, hb⟩
    | max a b => obtain ⟨c, d, hc, -⟩ := hi; exact ⟨_, hc⟩
    | imax a b => obtain ⟨c, d, hc, -⟩ := hi; exact ⟨_, hc⟩
    | param n => obtain ⟨c, hc, -⟩ := hi; exact ⟨_, hc⟩
  obtain ⟨w, hw⟩ := hv
  exact (handle_bounds hwf.toWF (ConLecheX86.Link.node?_of_viewL hw)).2

omit [XHost] in
/-- The level of a `sort` node decodes. -/
theorem sort_lvl {st : Store} (hwf : st.WF2) {h u : Handle} {E : Expr} (hv : st.viewE? h = some (.sort u))
    (hd : st.decodeE h = some E) : (st.decodeL u).isSome := by
  have h1 := ConLecheX86.Link.decodeE_of_view hwf.toWF hv
  have h2 : Option.map Expr.sort (st.decodeL u) = some E := h1.symm.trans hd
  obtain ⟨l, hl, -⟩ := Option.map_eq_some_iff.mp h2
  rw [hl]; rfl

/-- The stack area at a lower stack pointer, as a callee's reservation. -/
theorem area_at {lo r : BitVec 64} {n d : Nat} (h : StackArea lo r) (hn : lo.toNat + n + d ≤ r.toNat) :
    StackAt d (r - BitVec.ofNat 64 n) := by
  have h1 := h.below (n := n) (by lia)
  refine h1.guard ?_
  have := r.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

end ConLecheX86.Hand.Prove.F5c.ILPX.Sort

namespace ConLecheX86.Hand.Prove.F5c.ILPX

open ConLecheX86.F2.Prove.F5c ConLecheX86.Hand.Lx ILPX.Sort
open ConLecheX86.F2.Prove.F5c.ILPGo.Sort (intern_lt32)

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_sort {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (H : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (u : Nat)
    (w0 w1 w2 w3 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.sort u w0 w1 w2 w3) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt⟩, h13, hmiss⟩, hv⟩ := hpre
  obtain ⟨hdft, ⟨⟨hpp, hpairs, hsh, hmemo, hlxb, hrbx, hrbp, hr12, hrdi, ⟨E, hdecE⟩, hlp, hfit⟩, hbnd⟩, hacc, hal⟩ := id hF
  obtain ⟨hok, hvok, hLok, hwl, hwb, hsl⟩ := id hpp
  obtain ⟨-, -, -, -, -, -, -, -, -, hus, -, hn⟩ := id hpairs
  obtain ⟨⟨hsa, hva, hla, hwa, harea⟩, hlxacc⟩ := id hacc
  obtain ⟨-, hfl, hwd, hh32⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hok hv
  have hdl := sort_lvl hok.wf2 hv hdecE
  have hu32 := lvl_lt32 hok.wf2 hdl
  have hfl2 : u64At x.img.us (t.regs.rdi.toBitVec.toNat + 2) = pack u 0 := hfl
  have hun := (u64At_pack hfl2 hu32 (by decide)).1
  have hfl' : (BitVec.setWidth 64 (x.img.us.getD (s.regs.r13.toBitVec.toNat + 2) 0#32)).toNat = u := by
    rw [h13]; exact unit_val hun hu32
  have hwd2 : t.regs.rdi.toBitVec.toNat + 6 ≤ x.img.us.length := by
    first
      | exact hwd
      | (simp only [Node.units, Node.small, Node.words, ite_true, Bool.false_eq_true, ite_false] at hwd; lia)
  have hwd' : s.regs.r13.toBitVec.toNat + 2 < x.img.us.length := by rw [h13]; lia
  have hB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hsa.arena
  have hcs : cStackSlack = 331776 := rfl
  have hfit1 := hfit.1
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hsp' : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  rw [mem7_eq, ← h15, ← h14, ← hsp, stackCells_split h8, ofArgs_eq]
  xrunH hk
  xcallRe H.callees.subst with (⟨x.st, x.img, x.vi, x.L, x.lim, x.lo⟩ : SubstArgs V)
  case room => exact 8
  case hroom => lia
  case hD => decide
  case hmem =>
    simp only [lvlSubstC_pre_eq, ce_r15', ce_r14', ce_rsp', get_rsp]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hargs =>
    refine ⟨hok, hvok, ?_, ?_, ?_, ?_⟩
    · change ConLecheX86.F2.Prove.F5c.LPLists.OK x.L x.st x.img
        (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec)).toNat
      rw [h12, r12_lo hr12 hus hn]; exact hLok
    · change s.regs.rbx.toBitVec = x.L.ks.addr s.regs.r15.toBitVec x.L.xb ∧
        s.regs.rbp.toBitVec = x.L.vs.addr s.regs.r15.toBitVec x.L.xb ∧
        (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec)).toNat =
          (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec)).toNat
      rw [hbx, hbp, h15]; exact ⟨hrbx, hrbp, rfl⟩
    · change (x.st.decodeL (BitVec.setWidth 64 (x.img.us.getD (s.regs.r13.toBitVec.toNat + 2) 0#32)).toNat).isSome
      rw [hfl']; exact hdl
    · change StackFit x.lo x.lim (s.regs.rsp.toBitVec - 8#64) 32
      exact ⟨hfit1, by rw [hs8]; lia⟩
  case hacc =>
    change StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ V.acc s.regs.r14.toBitVec x.vi ∧ x.L.acc ∧
      StackArea x.lo (s.regs.rsp.toBitVec - 8#64)
    rw [h15, h14]; exact ⟨hsa, hva, hla, harea8⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    rw [hsp, show t.regs.rsp.toBitVec - 56#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact area_at harea (by lia)
  case hend =>
    intro ra' a' s' hg hm'
    obtain ⟨hga, h14', h15', hdf', hk'⟩ := hg
    exact Runs.done (Or.inl (go_exh hga (h14'.trans h14) (h15'.trans h15) hdf' (kept_trans hkept hk')
      (drop_to (by xent) hm')))
  case hret =>
    intro s1 _
    rw [lvlSubstC_post_eq]
    refine wpS_open3 (fun st1 img1 vi1 hφ => ?_)
    obtain ⟨hsub, hok1, hvok1, hva1, hstep1⟩ := hφ
    change substLWF2 x.st x.L.ksL x.L.vsL (BitVec.setWidth 64
      (x.img.us.getD (s.regs.r13.toBitVec.toNat + 2) 0#32)).toNat = some (s1.regs.rax.toBitVec.toNat, st1) at hsub
    rw [hfl'] at hsub
    change V.acc s.regs.r14.toBitVec vi1 at hva1
    rw [h14] at hva1
    change StoreStep2 x.st st1 x.img img1 at hstep1
    obtain ⟨hwf1, hx1, hdl1⟩ := substLW_grows u x.st _ st1 hok.wf2 (ConLecheX86.F2.Prove.F5c.ILPGo.lvOK_of_OK hLok) hdl hsub
    have hr32 := lvl_lt32 hwf1 hdl1
    xrunH hk
    xcallRe H.callees.sort with (⟨st1, img1, vi1⟩ : MkArgs2 V)
    case room => exact s.regs.rsp.toBitVec.toNat - x.lo.toNat
    case hroom => have := H.callees.dm_le; lia
    case hD => lia
    case hmem =>
      simp only [mkSort_pre_eq, ce_r15', ce_r14', get_rsp]
      refine entails_trans (area_fold h8 (by xent)) (sepConj_mono_right ?_)
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => rfl
    case hargs =>
      refine ⟨hok1, hvok1, ?_⟩
      change (st1.decodeL (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat).isSome
      rw [zx32 hr32]; exact hdl1
    case hacc =>
      change StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 ∧ V.acc s.regs.r14.toBitVec vi1 ∧ True
      rw [h15, h14]; exact ⟨hsa.of_grow hstep1.1, hva1, trivial⟩
    case hstk =>
      show StackAt dm (s.regs.rsp.toBitVec - 8#64)
      rw [hsp, show t.regs.rsp.toBitVec - 56#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      have := H.callees.dm_le
      exact area_at harea (by lia)
    case hend =>
      intro ra' a' s' hg hm'
      obtain ⟨rfl, -, h14', h15', hdf', hk'⟩ := hg
      exact Runs.done (Or.inl (go_exh GiveUp.exhausted (h14'.trans h14) (h15'.trans h15) hdf'
        (kept_trans hkept hk') (drop_to (by xent) hm')))
    case hret =>
      intro s2 _
      rw [mkSort_post_eq]
      refine wpS_open3 (fun st2 img2 vi2 hφ => ?_)
      obtain ⟨hmk, hok2, hvok2, hva2, hg2, hfw2, -⟩ := hφ
      change st1.mkSort2 (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat =
        some (s2.regs.rax.toBitVec.toNat, st2) at hmk
      rw [zx32 hr32] at hmk
      change V.acc s.regs.r14.toBitVec vi2 at hva2
      rw [h14] at hva2
      have hrun := gx_sort_run (sl := slOf x.key) (k := x.key) (ks := x.L.ksL) (us := x.L.vsL)
        (s := LS.msX x (LS.ofArgs x)) hmiss hv hsub
        (internX_of (s := { LS.msX x (LS.ofArgs x) with st := st1 })
          (v := .sort s1.regs.rax.toBitVec.toNat) hmk)
      have hr2 := intern_lt32 hwf1.toWF hok2.wf (v := .e (.sort s1.regs.rax.toBitVec.toNat)) hmk
      have hls0 : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hpp hsh hmemo hva
      have hls1 := LS.OK.ofStep hls0 hx1 hok1 hvok1 hva1 hstep1
      have hls2 := LS.OK.ofMk hls1 (v := .sort s1.regs.rax.toBitVec.toNat) hdl1 hmk hok2 hvok2 hva2 hg2 hfw2
      xrunH hk
      xcut (.out s2.regs.rax.toBitVec.toNat ⟨st2, img2, vi2, x.tws⟩ w0 w1 w2 w3)
      · exact ⟨⟨hsp, hbx, hbp, h12, h14, h15, rfl, hkept, hF, hlimt⟩, hrun, rfl, hr2, hls2⟩
      · rw [mem7_eq, ← h15, ← h14, ← hsp, stackCells_room x.lo _ (by lia)]
        xsep hm

end ConLecheX86.Hand.Prove.F5c.ILPX
