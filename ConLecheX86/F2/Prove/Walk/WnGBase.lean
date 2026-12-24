import ConLecheX86.F2.Prove.Walk.WnGDefs
import ConLecheX86.F2.Prove.Walk.WnRule
import ConLecheX86.Hand.Memo.TagByte
import ConLecheX86.F2.Prove.Walk.WnGCuts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.GoN
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW wpS_callW)
open ConLecheX86.F2.Prove.Walk.GoM (frame3 frame5)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (Kid grow_trans)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.GoM
open_if_ns ConLecheX86.F2.Prove.Walk

/-! ## The two outcomes of the contract -/

/-- The exhausted end (the guard, or a callee's), the caller's frame kept. -/
theorem go_exh [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {A : SepProp} (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ R) :
    Post V dm dd x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inl (Or.inr ⟨⟨rfl, h14, h15, hdf, hkept⟩, Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm⟩)

/-- A return: the result and the stage reached, the grant whole again. -/
theorem go_ret [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hdd : dd < 2 ^ 64) (c : St V) {v : BitVec 64}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrun : Run x t st.regs.rax.toBitVec.toNat c.st) (hc : StOK x t.regs.r14.toBitVec c)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ v) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R)) :
    Post V dm dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩)
  apply sysv_ret_mem (by lia)
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right c.st (Entails.sepExists_right c.img (Entails.sepExists_right c.vi
    (Entails.sepExists_right c.ws (SepProp.pure_intro
      ⟨hrun, hc.ok, hc.vok, hc.vacc, hc.grow, hc.wlen, hc.memo, hc.stamps⟩))))

/-! ## The stages -/

theorem go_back [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {s : MachineState} {c : St V} (hpc : s.pc = Kraken.Labels.label! "wk_back")
    (h14 : s.data.regs.r14 = t.regs.r14) (h15 : s.data.regs.r15 = t.regs.r15) (hdf : s.data.df = false) (hc : StOK x t.regs.r14.toBitVec c) (hl : LeftAt x t c.st)
    (hm : s.data.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R)) :
    Post V dm dd x R ra t s := Or.inr ⟨hpc, h14, h15, hdf, c, hc, hl, hm⟩

theorem frame3_area (r0 ra key sa bx : BitVec 64) {dd : Nat} (h : 24 ≤ dd) (hd : dd < 2 ^ 64) :
    frame3 r0 ra key sa bx dd ⊢ (r0 ↦₆₄ ra) ∗ memRegion (r0 - BitVec.ofNat 64 dd) dd := by
  have hs := memRegion_split_top (d := dd) (n := 24) (r := r0) h hd
  have e1 := memRegion_split (r0 - BitVec.ofNat 64 24) 8 16 (by decide)
  have e2 := memRegion_split (r0 - BitVec.ofNat 64 24 + BitVec.ofNat 64 8) 8 8 (by decide)
  have a1 : r0 - BitVec.ofNat 64 24 + BitVec.ofNat 64 8 = r0 - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a2 : r0 - 16#64 + BitVec.ofNat 64 8 = r0 - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [a1] at e1 e2
  rw [a2] at e2
  have a3 : r0 - 24#64 - BitVec.ofNat 64 (dd - 24) = r0 - BitVec.ofNat 64 dd := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [hs, show memRegion (r0 - BitVec.ofNat 64 24) 24 = _ from e1, e2]
  unfold frame3
  rw [a3]
  refine entails_trans (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))) (Entails.of_eq ?_)
  ac_rfl

theorem frame5_area (r0 ra key sa bx bp r12 : BitVec 64) {dd : Nat} (h : 40 ≤ dd) (hd : dd < 2 ^ 64) :
    frame5 r0 ra key sa bx bp r12 dd ⊢ (r0 ↦₆₄ ra) ∗ memRegion (r0 - BitVec.ofNat 64 dd) dd := by
  refine entails_trans ?_ (frame3_area r0 ra key sa bx (by lia) hd)
  have hs := memRegion_split_top (d := dd - 24) (n := 16) (r := r0 - 24#64) (by lia) (by lia)
  have e1 := memRegion_split (r0 - 24#64 - BitVec.ofNat 64 16) 8 8 (by decide)
  have a1 : r0 - 24#64 - BitVec.ofNat 64 16 = r0 - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a2 : r0 - 40#64 + BitVec.ofNat 64 8 = r0 - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : dd - 24 - 16 = dd - 40 := by lia
  rw [a1] at e1 hs
  rw [a2] at e1
  rw [a3] at hs
  have a4 : r0 - 40#64 - BitVec.ofNat 64 (dd - 40) = r0 - 24#64 - BitVec.ofNat 64 (dd - 24) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  unfold frame5 frame3
  rw [hs, show memRegion (r0 - 40#64) 16 = _ from e1, a4]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))) (Entails.of_eq ?_)
  ac_rfl

theorem go_back3 [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {s : MachineState} {c : St V} {key sa bx : BitVec 64} (h24 : 24 ≤ dd) (hdd : dd < 2 ^ 64)
    (hpc : s.pc = Kraken.Labels.label! "wk_back") (h14 : s.data.regs.r14 = t.regs.r14) (h15 : s.data.regs.r15 = t.regs.r15) (hdf : s.data.df = false) (hc : StOK x t.regs.r14.toBitVec c)
    (hl : LeftAt x t c.st) (hm : s.data.dmem ⊨ frame3 t.regs.rsp.toBitVec ra.toBitVec key sa bx dd ∗ (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R)) : Post V dm dd x R ra t s :=
  go_back hpc h14 h15 hdf hc hl (Satisfies.mono (entails_trans (sepConj_mono_left (frame3_area _ _ _ _ _ h24 hdd)) (Entails.of_eq (sepConj_assoc _ _ _))) hm)

theorem go_back5 [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {s : MachineState} {c : St V} {key sa bx bp r12 : BitVec 64} (h40 : 40 ≤ dd)
    (hdd : dd < 2 ^ 64) (hpc : s.pc = Kraken.Labels.label! "wk_back") (h14 : s.data.regs.r14 = t.regs.r14) (h15 : s.data.regs.r15 = t.regs.r15) (hdf : s.data.df = false)
    (hc : StOK x t.regs.r14.toBitVec c) (hl : LeftAt x t c.st)
    (hm : s.data.dmem ⊨ frame5 t.regs.rsp.toBitVec ra.toBitVec key sa bx bp r12 dd ∗ (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R)) : Post V dm dd x R ra t s :=
  go_back hpc h14 h15 hdf hc hl (Satisfies.mono (entails_trans (sepConj_mono_left (frame5_area _ _ _ _ _ _ _ h40 hdd)) (Entails.of_eq (sepConj_assoc _ _ _))) hm)

theorem args_size {V : Tables2} (x : GoMArgs V) : x.args.size = x.vs.length := by
  simp [GoMArgs.args]

/-- The entry's stage. -/
theorem StOK.init [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {t : MachineData} {S : BitVec 64}
    (hx : (goMC V dm true dd).args x t) (hva : V.acc S x.vi) : StOK x S (St.init x) := by
  obtain ⟨hok, hvok, hAD, -, -, -, -, -, -, -, -, hwl, -, hmi1, hmi2, hsl, -, -, -⟩ := hx
  exact ⟨hok, hvok, hva, Grow2.refl _, hwl, hmi2 (hmi1 rfl), hsl, Ext.refl _, hAD⟩

theorem StOK.of_kid {V : Tables2} {x : GoMArgs V} {S : BitVec 64} {c c' : St V} {E : Expr} (hc : StOK x S c) (h : StOK (kidArgs x c E) S c') : StOK x S c' :=
  ⟨h.ok, h.vok, h.vacc, grow_trans hc.grow h.grow, h.wlen, h.memo, h.stamps, Ext.trans hc.ext h.ext, h.args⟩

/-- A stage after a recursive call on a walked child: the callee's post gives the next stage, and the child's
model run in the `instRevEnter` form. -/
theorem StOK.kidE {V : Tables2} {x : GoMArgs V} {S : BitVec 64} {c : St V} (hc : StOK x S c) {ch d r : Nat}
    {E : Expr} {st' : Store} {img' : StoreImg2} {vi' : V.Img} {ws' : MemN}
    (hkn : x.k ≤ x.vs.length) (hcut : lbrCut c.st ch d = false) (hdec : c.st.decodeE ch = some E)
    (hrun : instRevGoF2 memoNever x.args x.vs.length x.k ch d { st := c.st } = some (r, { st := st' }))
    (hok' : StoreImgOK2 st' img') (hvok' : V.ok st' img' vi') (hva' : V.acc S vi') (hgr : Grow2 c.img img')
    (hwl' : ws'.length = aWords) (hm' : MemoInv x.r x.q x.args x.vs.length st' x.gen ws') (hsl' : StampsLe x.gen ws') :
    StOK x S ⟨st', img', vi', x.gen, ws'⟩ ∧ Enter x ch d c.st r st' ∧ (∃ E', st'.decodeE r = some E') ∧
      Ext c.st st' := by
  obtain ⟨-, hx, ha', hr⟩ := run_specE (args_size x ▸ Nat.le_refl _) hkn hc.ok.wf hc.args hdec hrun
  exact ⟨⟨hok', hvok', hva', grow_trans hc.grow hgr, hwl', hm', hsl', Ext.trans hc.ext hx, ha'⟩,
    by rw [Enter, enter_go hcut]; exact hrun, ⟨_, hr⟩, hx⟩

/-- The same below the saturation. -/
theorem StOK.kid {V : Tables2} {x : GoMArgs V} {S : BitVec 64} {c : St V} (hc : StOK x S c) {ch d r : Nat}
    {E : Expr} {st' : Store} {img' : StoreImg2} {vi' : V.Img} {ws' : MemN}
    (hkn : x.k ≤ x.vs.length) (_ : d < satLbr) (hcut : lbrCut c.st ch d = false) (hdec : c.st.decodeE ch = some E)
    (hrun : instRevGoF2 memoNever x.args x.vs.length x.k ch d { st := c.st } = some (r, { st := st' }))
    (hok' : StoreImgOK2 st' img') (hvok' : V.ok st' img' vi') (hva' : V.acc S vi') (hgr : Grow2 c.img img')
    (hwl' : ws'.length = aWords) (hm' : MemoInv x.r x.q x.args x.vs.length st' x.gen ws') (hsl' : StampsLe x.gen ws') :
    StOK x S ⟨st', img', vi', x.gen, ws'⟩ ∧ Enter x ch d c.st r st' ∧ (∃ E', st'.decodeE r = some E') ∧
      Ext c.st st' :=
  hc.kidE hkn hcut hdec hrun hok' hvok' hva' hgr hwl' hm' hsl'

/-- A stage after a maker (the store and its image change; the tables' image may change). -/
theorem StOK.maker {V : Tables2} {x : GoMArgs V} {S : BitVec 64} {c : St V} (hc : StOK x S c) {st' : Store}
    {img' : StoreImg2} {vi' : V.Img} (hok' : StoreImgOK2 st' img') (hvok' : V.ok st' img' vi') (hva' : V.acc S vi')
    (hgr : Grow2 c.img img') (hx : Ext c.st st') :
    StOK x S ⟨st', img', vi', c.gen, c.ws⟩ :=
  ⟨hok', hvok', hva', grow_trans hc.grow hgr, hc.wlen,
    memoInv_ext (args_size x ▸ Nat.le_refl _) hc.memo hc.ok.wf2 hc.args hok'.wf2 hx, hc.stamps, Ext.trans hc.ext hx,
    ArgsDec.ext hc.args hx⟩

/-- **A variable that a visit meets names a shut value**: past the cutoff `d'` its place is below the count of values in sight, and its value is cut at every depth. `hb`: the
bound of the variable's node, from the visited node's. -/
theorem StOK.var [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {t : MachineData} {S : BitVec 64} {c : St V}
    (hc : StOK x S c) (hx : (goMC V dm true dd).args x t) {ch i d : Nat} (hv : c.st.viewE? ch = some (.bvar i)) {E : Expr} (hE : c.st.decodeE ch = some E)
    (hb : Bnd x.r (d + x.b) E) (hdi : d ≤ i) :
    i - d < x.k ∧ ∀ w, x.args[x.vs.length - 1 - (i - d)]? = some w → ∀ d', lbrCut c.st w d' = true := by
  obtain ⟨-, -, hAD, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hf, hs⟩ := hx
  have hj := ConLecheX86.F2.Prove.Walk.Wn.bvar_below hc.ok.wf hv hE hb.1 hdi
  exact ⟨Nat.lt_of_lt_of_le hj hf.2.2, fun w hw d' => (hs.ext hAD hc.ext).at hj hw d'⟩

/-- **A child of the visited node at the same depth is bounded as it is**, at any stage. -/
theorem StOK.noLP [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {t : MachineData} {S : BitVec 64} {c : St V}
    (hc : StOK x S c) (hx : (goMC V dm true dd).args x t) {v : NodeE}
    (hv : x.st.viewE? t.regs.rdi.toBitVec.toNat = some v) {ch : Nat} (hk : KidS v ch) {e0 E : Expr}
    (h0 : x.st.decodeE ch = some e0) (hE : c.st.decodeE ch = some E) : Bnd x.r (t.regs.rbp.toBitVec.toNat + x.b) E := by
  obtain ⟨-, -, -, -, -, -, -, -, hdec, -, -, -, -, -, -, -, -, -, -, hr⟩ := hx
  rw [decodeE_ext hc.ext h0] at hE
  cases hE
  exact Bnd.kidS hdec hv hk h0 hr.1.1

/-- **Any child of the visited node**: one more, for a binder's body. -/
theorem StOK.noLPb [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {t : MachineData} {S : BitVec 64} {c : St V}
    (hc : StOK x S c) (hx : (goMC V dm true dd).args x t) {v : NodeE}
    (hv : x.st.viewE? t.regs.rdi.toBitVec.toNat = some v) {ch : Nat} (hk : Kid v ch) {e0 E : Expr}
    (h0 : x.st.decodeE ch = some e0) (hE : c.st.decodeE ch = some E) : Bnd x.r (t.regs.rbp.toBitVec.toNat + 1 + x.b) E := by
  obtain ⟨-, -, -, -, -, -, -, -, hdec, -, -, -, -, -, -, -, -, -, -, hr⟩ := hx
  rw [decodeE_ext hc.ext h0] at hE
  cases hE
  have h := Bnd.kid hdec hv hk h0 hr.1.1
  rwa [show t.regs.rbp.toBitVec.toNat + x.b + 1 = t.regs.rbp.toBitVec.toNat + 1 + x.b by lia] at h

/-! ## A recursive call of the walk from the compound frame -/

/-- The callee's arguments at a stage. Its `r13` is the caller's: the cut's fact at the call, or the saved registers'. -/
theorem kid_args [XHost] {V : Tables2} {dm dd dd' : Nat} {x : GoMArgs V} {t t' : MachineData} {S : BitVec 64}
    {c : St V} {E : Expr} (hx : (goMC V dm true dd).args x t) (hc : StOK x S c)
    (hlp : Bnd x.r (t.regs.rbp.toBitVec.toNat + x.b) E) (hbp' : t'.regs.rbp = t.regs.rbp) (hdi : t'.regs.rdi.toBitVec.toNat < 2 ^ 32) (hdec : c.st.decodeE t'.regs.rdi.toBitVec.toNat = some E)
    (hsi : t'.regs.rbp.toBitVec.toNat < satLbr)
    (hcut : lbrCut c.st t'.regs.rdi.toBitVec.toNat t'.regs.rbp.toBitVec.toNat = false)
    (hrsp : x.lim.toNat ≤ t'.regs.rsp.toBitVec.toNat → t'.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd' + x.lim.toNat)
    (h13 : t'.regs.r13 = t.regs.r13 := by first | assumption | exact h13 | exact hsaved.2.2.2.1 | (simp only [callEntry, MachineData.noMem]; assumption)) :
    (goMC V dm true dd').args (kidArgs x c E) t' := by
  obtain ⟨-, -, hAD, hkn, hk16, hc48, htop, -, -, -, -, -, hwb, -, -, -, hlim, -, hr13, hr⟩ := hx
  exact ⟨hc.ok, hc.vok, hc.args, hkn, hk16,
    fun _ => trivial,
    htop, hdi, hdec, hsi, hcut, hc.wlen, hwb, fun _ => rfl, fun _ => hc.memo, hc.stamps, hlim, hrsp,
    fun h => by rw [h13, hbp']; exact hr13 h, ⟨by rw [hbp']; exact hlp, hr.1.2⟩, hr.2.ext hAD hc.ext⟩

/-- The callee's access facts at a stage. -/
theorem kid_acc [XHost] {V : Tables2} {dm dd dd' : Nat} {memo : Bool} {x : GoMArgs V} {t t' : MachineData}
    {c : St V} {E : Expr} (hx : (goMC V dm true dd).acc x t) (hc : StOK x t.regs.r14.toBitVec c)
    (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15) :
    (goMC V dm memo dd').acc (kidArgs x c E) t' := by
  obtain ⟨hsa, -, hw, hr, hwn⟩ := hx
  refine ⟨?_, ?_, hw, hr, by rw [h14]; exact hwn⟩
  · show StoreAcc2 t'.regs.r15.toBitVec t'.regs.r14.toBitVec c.img
    rw [h14, h15]; exact hsa.of_grow hc.grow
  · show V.acc t'.regs.r14.toBitVec c.vi
    rw [h14]; exact hc.vacc

/-- Four ghosts under one pure fact. -/
theorem wpS_open4 [XHost] {α β γ δ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A F : SepProp}
    {φ : α → β → γ → δ → Prop} {C : α → β → γ → δ → SepProp} (h : ∀ a b c d, φ a b c d → wpS p Q E s (Satisfies (A ∗ (C a b c d ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F))) := by
  intro m hm
  obtain ⟨h', hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, d, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c d⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact h a b c d hh.1 m ⟨h', hh.2, hk⟩

theorem room_back {r a : BitVec 64} {D d : Nat} (h : D = d + 8) (hD : D < 2 ^ 64) {A F : SepProp} :
    ((r - 8#64) ↦₆₄ a) ∗ memRegion (r - 8#64 - BitVec.ofNat 64 d) d ∗ (A ∗ (memRegion (r - BitVec.ofNat 64 D) (D - 8 - d) ∗ F)) ⊢ memRegion (r - BitVec.ofNat 64 D) D ∗ (A ∗ F) := by
  subst h
  have hs := memRegion_split_top (d := d + 8) (n := 8) (r := r) (by lia) hD
  have e0 : d + 8 - 8 - d = 0 := by lia
  have e1 : d + 8 - 8 = d := by lia
  have e2 : r - 8#64 - BitVec.ofNat 64 d = r - BitVec.ofNat 64 (d + 8) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [hs, e0, e1, e2, memRegion_zero, emp_sepConj]
  refine entails_trans (sepConj_mono_left (pointsTo64_memRegion _ _)) (Entails.of_eq ?_)
  show memRegion (r - BitVec.ofNat 64 8) 8 ∗ _ = _
  ac_rfl

/-- **A recursive call of `inst_rev_go_n` on a child, from the compound frame** (five words below the return
cell, the room `dd - 40` in one piece; the callee's reservation `dd - 48`): the callee's post opened into the
next stage. -/
theorem kid_call [XHost] {V : Tables2} {dm dd : Nat} (ih : GoBelow V dm dd)
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {x : GoMArgs V} {c : St V} {E : Expr} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      (Kraken.Labels.label! "inst_rev_go_n").toBitVec)
    (h48 : 48 ≤ dd) (hdd : dd < 2 ^ 64)
    (hrm : dm ≤ dd - 48 ∧ dm ≤ (s.regs.rsp.toBitVec - 8).toNat)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
      (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec c ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : (goMC V dm true (dd - 48)).args (kidArgs x c E) (callEntry s 0).noMem)
    (hacc : (goMC V dm true (dd - 48)).acc (kidArgs x c E) (callEntry s 0).noMem)
    (hstk : StackAt (dd - 48) (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hway : ∀ (s' : MachineState) (c' : St V), s'.pc = Kraken.Labels.label! "wk_back" → s'.data.regs.r14 = s.regs.r14 → s'.data.regs.r15 = s.regs.r15 → s'.data.df = false →
      StOK (kidArgs x c E) s.regs.r14.toBitVec c' → Left x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat c.st c'.st →
      (s'.data.dmem ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗ (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec c' ∗ F)) → Ex s'.pc s'.data)
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32)
      (ws' : MemN),
      instRevGoF2 memoNever x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat
          { st := c.st } = some (s'.regs.rax.toBitVec.toNat, { st := st' }) →
      StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc s.regs.r14.toBitVec vi' → Grow2 c.img img' →
      ws'.length = aWords → MemoInv x.r x.q x.args x.vs.length st' x.gen ws' → StampsLe x.gen ws' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
        (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec ⟨st', img', vi', gen', ws'⟩ ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine wpS_callW (x := kidArgs x c E) (D := dd - 40) (F := F) htgt (ih (dd - 48) (by lia)) (by lia)
    (by lia) hmem hal hdf ⟨hargs, hrm⟩ ?_ ?_ ?_ hacc hstk
  · intro s' _
    refine wpS_open4 (fun st' img' vi' ws' hφ => ?_)
    obtain ⟨hrun, hok', hvok', hva', hgr, hwl', hm', hsl'⟩ := hφ
    exact hret s' st' img' vi' x.gen ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
  · intro ra a' s' hends hm'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'
  · intro m ra st hb
    obtain ⟨h1, h2, h3, h4, c', hc', hl, hm'⟩ := hb
    refine hway st c' h1 h2 h3 h4 hc' hl ?_
    have hr : (callEntry { s with dmem := m } ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp _ _
    rw [hr] at hm'
    exact Satisfies.mono (room_back (by lia) (by lia)) hm'

theorem kid_call3 [XHost] {V : Tables2} {dm dd : Nat} {e : Int64} (ih : ∀ dd', dd' < dd → MeetsW (goRC V dm dd') (Back dd') dd' e)
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {x : GoMArgs V} {c : St V} {E : Expr} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      e.toBitVec)
    (h32 : 32 ≤ dd) (hdd : dd < 2 ^ 64)
    (hrm : dm ≤ dd - 32 ∧ dm ≤ (s.regs.rsp.toBitVec - 8).toNat)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
      (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec c ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : (goMC V dm true (dd - 32)).args (kidArgs x c E) (callEntry s 0).noMem)
    (hacc : (goMC V dm true (dd - 32)).acc (kidArgs x c E) (callEntry s 0).noMem)
    (hstk : StackAt (dd - 32) (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hway : ∀ (s' : MachineState) (c' : St V), s'.pc = Kraken.Labels.label! "wk_back" → s'.data.regs.r14 = s.regs.r14 → s'.data.regs.r15 = s.regs.r15 → s'.data.df = false →
      StOK (kidArgs x c E) s.regs.r14.toBitVec c' → Left x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat c.st c'.st →
      (s'.data.dmem ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗ (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec c' ∗ F)) → Ex s'.pc s'.data)
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32)
      (ws' : MemN),
      instRevGoF2 memoNever x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat
          { st := c.st } = some (s'.regs.rax.toBitVec.toNat, { st := st' }) →
      StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc s.regs.r14.toBitVec vi' → Grow2 c.img img' →
      ws'.length = aWords → MemoInv x.r x.q x.args x.vs.length st' x.gen ws' → StampsLe x.gen ws' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
        (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec ⟨st', img', vi', gen', ws'⟩ ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine wpS_callW (x := kidArgs x c E) (D := dd - 24) (F := F) htgt (ih (dd - 32) (by lia)) (by lia)
    (by lia) hmem hal hdf ⟨hargs, hrm⟩ ?_ ?_ ?_ hacc hstk
  · intro s' _
    refine wpS_open4 (fun st' img' vi' ws' hφ => ?_)
    obtain ⟨hrun, hok', hvok', hva', hgr, hwl', hm', hsl'⟩ := hφ
    exact hret s' st' img' vi' x.gen ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
  · intro ra a' s' hends hm'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'
  · intro m ra st hb
    obtain ⟨h1, h2, h3, h4, c', hc', hl, hm'⟩ := hb
    refine hway st c' h1 h2 h3 h4 hc' hl ?_
    have hr : (callEntry { s with dmem := m } ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp _ _
    rw [hr] at hm'
    exact Satisfies.mono (room_back (by lia) (by lia)) hm'

def kidArgsW {V : Tables2} (x : GoMArgs V) (c : St V) (E : Expr) (_ : BitVec 64) : GoMArgs V := kidArgs x c E

def cellsAtW {V : Tables2} (x : GoMArgs V) (B S : BitVec 64) (c : St V) (_ : BitVec 64) : SepProp := cellsAt x B S c

/-- The callee's arguments on a body child. -/
theorem kid_argsB [XHost] {V : Tables2} {dm dd dd' : Nat} {x : GoMArgs V} {t t' : MachineData} {S : BitVec 64}
    {c : St V} {E : Expr} {cw : BitVec 64} (hx : (goMC V dm true dd).args x t) (hc : StOK x S c)
    (hlp : Bnd x.r (t'.regs.rbp.toBitVec.toNat + x.b) E) (hdi : t'.regs.rdi.toBitVec.toNat < 2 ^ 32) (hdec : c.st.decodeE t'.regs.rdi.toBitVec.toNat = some E)
    (hsi : t'.regs.rbp.toBitVec.toNat < satLbr)
    (hcut : lbrCut c.st t'.regs.rdi.toBitVec.toNat t'.regs.rbp.toBitVec.toNat = false)
    (hrsp : x.lim.toNat ≤ t'.regs.rsp.toBitVec.toNat → t'.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd' + x.lim.toNat)
    (h13 : t'.regs.r13.toBitVec = keyN 0 t'.regs.rbp.toBitVec.toNat x.gen.toNat) :
    (goMC V dm true dd').args (kidArgsW x c E cw) t' := by
  obtain ⟨-, -, hAD, hkn, hk16, hc48, htop, -, -, -, -, -, hwb, -, -, -, hlim, -, hr13, hr⟩ := hx
  exact ⟨hc.ok, hc.vok, hc.args, hkn, hk16, fun _ => trivial, htop, hdi, hdec, hsi, hcut, hc.wlen, hwb, fun _ => rfl, fun _ => hc.memo, hc.stamps, hlim, hrsp,
    fun _ => h13, ⟨hlp, hr.1.2⟩, hr.2.ext hAD hc.ext⟩

theorem kid_accW [XHost] {V : Tables2} {dm dd dd' : Nat} {memo : Bool} {x : GoMArgs V} {t t' : MachineData}
    {c : St V} {E : Expr} {cw : BitVec 64} (hx : (goMC V dm true dd).acc x t) (hc : StOK x t.regs.r14.toBitVec c)
    (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15) :
    (goMC V dm memo dd').acc (kidArgsW x c E cw) t' :=
  kid_acc (dd' := dd') (memo := memo) (E := E) hx hc h14 h15

/-- **A recursive call of `inst_rev_go_n` on a body child, from the compound frame**: as `kid_call`, the cell 3840
holding `cw` before and after the call. -/
theorem kid_callB [XHost] {V : Tables2} {dm dd : Nat} (ih : GoBelow V dm dd)
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {x : GoMArgs V} {c : St V} {E : Expr} {cw : BitVec 64} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      (Kraken.Labels.label! "inst_rev_go_n").toBitVec)
    (h48 : 48 ≤ dd) (hdd : dd < 2 ^ 64)
    (hrm : dm ≤ dd - 48 ∧ dm ≤ (s.regs.rsp.toBitVec - 8).toNat)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
      (cellsAtW x s.regs.r15.toBitVec s.regs.r14.toBitVec c cw ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : (goMC V dm true (dd - 48)).args (kidArgsW x c E cw) (callEntry s 0).noMem)
    (hacc : (goMC V dm true (dd - 48)).acc (kidArgsW x c E cw) (callEntry s 0).noMem)
    (hstk : StackAt (dd - 48) (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hway : ∀ (s' : MachineState) (c' : St V), s'.pc = Kraken.Labels.label! "wk_back" → s'.data.regs.r14 = s.regs.r14 → s'.data.regs.r15 = s.regs.r15 → s'.data.df = false →
      StOK (kidArgsW x c E cw) s.regs.r14.toBitVec c' → Left x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat c.st c'.st →
      (s'.data.dmem ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗ (cellsAtW x s.regs.r15.toBitVec s.regs.r14.toBitVec c' cw ∗ F)) → Ex s'.pc s'.data)
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32)
      (ws' : MemN),
      instRevGoF2 memoNever x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat
          { st := c.st } = some (s'.regs.rax.toBitVec.toNat, { st := st' }) →
      StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc s.regs.r14.toBitVec vi' → Grow2 c.img img' →
      ws'.length = aWords → MemoInv x.r x.q x.args x.vs.length st' x.gen ws' → StampsLe x.gen ws' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
        (cellsAtW x s.regs.r15.toBitVec s.regs.r14.toBitVec ⟨st', img', vi', gen', ws'⟩ cw ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine wpS_callW (x := kidArgsW x c E cw) (D := dd - 40) (F := F) htgt (ih (dd - 48) (by lia)) (by lia)
    (by lia) hmem hal hdf ⟨hargs, hrm⟩ ?_ ?_ ?_ hacc hstk
  · intro s' _
    refine wpS_open4 (fun st' img' vi' ws' hφ => ?_)
    obtain ⟨hrun, hok', hvok', hva', hgr, hwl', hm', hsl'⟩ := hφ
    exact hret s' st' img' vi' x.gen ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
  · intro ra a' s' hends hm'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'
  · intro m ra st hb
    obtain ⟨h1, h2, h3, h4, c', hc', hl, hm'⟩ := hb
    refine hway st c' h1 h2 h3 h4 hc' hl ?_
    have hr : (callEntry { s with dmem := m } ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp _ _
    rw [hr] at hm'
    exact Satisfies.mono (room_back (by lia) (by lia)) hm'

/-! ## A hot maker (`binC`: st_mk_app, st_mk_lam, st_mk_pi) from the compound frame -/

/-! ## A bound variable read inline -/

end ConLecheX86.F2.Prove.Walk.GoN
