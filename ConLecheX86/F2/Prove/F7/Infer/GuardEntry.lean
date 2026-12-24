import ConLecheX86.F2.Prove.F7.Infer.GuardCuts
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Infer.Guard
open_if_ns ConLecheX86.Prove.F7.Infer.Guard ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7 ConLecheX86.Prove

open ConLecheX86.Prove.F7.Infer

/-! ## The machine side: the cut table -/

section Machine
variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
theorem viewE_of_nodeG {st : Store} {h : Handle} {v : NodeE} (hv : st.node? h = some (.e v)) :
    st.viewE? h = some v := by
  delta Store.viewE?; rw [hv]

omit [XHost] in
theorem live_factsGE {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) :
    ConLecheX86.Prove.Store.fld (hdrAt img.us h) 0 8 = tagOf (.e v) ∧ FieldsOK2 img.us h (.e v) ∧ 2 ≤ h ∧
      h + (Node.e v).units ≤ img.us.length ∧ h < 2 ^ 32 :=
  ConLecheX86.Prove.Store.live_facts2 hok hv

omit [XHost] in
/-- Every expression node takes at least 3 units (12 bytes for app/lam/pi, twice its words, at least 4, else). -/
theorem units3G (v : NodeE) : 3 ≤ (Node.e v).units := by
  unfold Node.units; split
  · lia
  · have := two_le_words (Node.e v); lia

omit [XHost] in
/-- The zero-extended low byte of a live expression node's header unit is its tag. -/
theorem tag_valG {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  obtain ⟨ent, hn, he⟩ := node?_eq_some hn
  have ht := har.tag_byte hn
  rw [he] at ht
  have hlt : tagOf (.e e) < 256 := by cases e <;> exact of_decide_eq_true rfl
  have ht' : (us.getD h 0#32).toNat % 256 = tagOf (.e e) := ht
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

omit [XHost] in
theorem tag_ofG {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : Nat} (hc : c < 256)
    (ht : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 c) : tagOf (.e e) = c := by
  rw [tag_valG har hv] at ht
  have := congrArg BitVec.toNat ht
  simp only [BitVec.toNat_ofNat] at this
  have hlt : tagOf (.e e) < 256 := by cases e <;> exact of_decide_eq_true rfl
  lia

omit [XHost] in
theorem tag_neG {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : Nat}
    (ht : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) == BitVec.ofNat 32 c) = false) :
    tagOf (.e e) ≠ c := by
  intro hte
  rw [tag_valG har hv, hte] at ht
  simp at ht

omit [XHost] in
/-- A handle that decodes as an expression is live. -/
theorem live_of_decodeGE {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  obtain ⟨v, hv⟩ := live_of_decodeE hd
  show (st.viewE? h).isSome
  rw [viewE_of_nodeG hv]; rfl

omit [XHost] in
/-- The children of a live `forallE` node are below it and live. -/
theorem forall_kidsG {st : Store} (hwf : st.WF) {h ty b : Nat} (hv : st.viewE? h = some (.forallE ty b)) :
    ty < h ∧ b < h ∧ LiveE st ty ∧ LiveE st b := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨et, eb, ht, hb, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨ty', b', hv', hty, hbb, -, -⟩ := ConLecheX86.Link.decodeE_forallE_inv hE
  rw [hv] at hv'
  cases hv'
  exact ⟨hty, hbb, live_of_decodeGE (by rw [ht]; rfl), live_of_decodeGE (by rw [hb]; rfl)⟩

omit [XHost] in
/-- The level of a live `sort` node is below it and decodes. -/
theorem sort_levelG {st : Store} (hwf : st.WF) {h u : Nat} (hv : st.viewE? h = some (.sort u)) :
    u < h ∧ ∃ l, st.decodeL u = some l := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  have hE : st.decodeE h = (st.decodeL u).map Expr.sort := ConLecheX86.Link.decodeE_of_view hwf hv
  rw [hE, Option.isSome_map] at hs
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hs
  have hE' : st.decodeE h = some (.sort l) := by rw [hE, hl]; rfl
  obtain ⟨uh, hv', huh, -⟩ := ConLecheX86.Link.decodeE_sort_inv hE'
  rw [hv] at hv'
  cases hv'
  exact ⟨huh, l, hl⟩

omit [XHost] in
/-- `FrameG` / `FrameG2` at the locals' base `b = t.rsp - 88` (the addresses the text's `d(%rsp)` give), the free
8 bytes at `32(%rsp)` as `G`, the depth at `40(%rsp)`, 8 bytes free. -/
def FrameS (ra : Int64) (t : MachineData) (b : BitVec 64) (G : SepProp) : SepProp :=
  ((b + 88#64) ↦₆₄ ra.toBitVec) ∗ ((b + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((b + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((b + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    (b ↦₆₄ t.regs.rdi.toBitVec) ∗ ((b + 8#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.rdx.toBitVec) ∗
    ((b + 24#64) ↦₆₄ t.regs.rcx.toBitVec) ∗ G ∗ ((b + 40#64) ↦₆₄ t.regs.r8.toBitVec) ∗ memRegion (b + 48#64) 8

omit [XHost] in
/-- `FrameS` is monotone in its free slot. -/
theorem frameS_mono {ra : Int64} {t : MachineData} {b : BitVec 64} {G G' : SepProp} (h : G ⊢ G') :
    FrameS ra t b G ⊢ FrameS ra t b G' := by
  delta FrameS
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left h)))))))))

omit [XHost] in
theorem frame_relG {ra : Int64} {t : MachineData} {b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 88#64) :
    FrameG ra t = FrameS ra t b (memRegion (b + 32#64) 8) := by
  delta FrameG FrameS
  rw [hb]
  have e1 : b + 88#64 - 8#64 = b + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 88#64 - 16#64 = b + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 88#64 - 24#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 88#64 - 32#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 88#64 - 88#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 88#64 - 80#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : b + 88#64 - 72#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : b + 88#64 - 64#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : b + 88#64 - 56#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e10 : b + 88#64 - 48#64 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e11 : b + 88#64 - 40#64 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]

omit [XHost] in
theorem frame_relG2 {ra : Int64} {t : MachineData} {b : BitVec 64} {g : Nat} (hb : t.regs.rsp.toBitVec = b + 88#64) :
    FrameG2 ra t g = FrameS ra t b ((b + 32#64) ↦₆₄ BitVec.ofNat 64 g) := by
  delta FrameG2 FrameS
  rw [hb]
  have e1 : b + 88#64 - 8#64 = b + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 88#64 - 16#64 = b + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 88#64 - 24#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 88#64 - 32#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 88#64 - 88#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 88#64 - 80#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : b + 88#64 - 72#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : b + 88#64 - 64#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : b + 88#64 - 56#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e10 : b + 88#64 - 48#64 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e11 : b + 88#64 - 40#64 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]

omit [XHost] in
theorem msplit (a : BitVec 64) (n i j : Nat) (hn : n = i + j) (c : BitVec 64) (hc : a + BitVec.ofNat 64 i = c)
    (h : i + j ≤ 2 ^ 64) : memRegion a n = memRegion a i ∗ memRegion c j := by
  rw [hn, memRegion_split a i j h, hc]

omit [XHost] in
/-- The 88 bytes of the frame at the locals' base `b`, as the cells `FrameS` names. -/
theorem frame88 (b : BitVec 64) :
    memRegion b 88 = memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 8 ∗ memRegion (b + 24#64) 8 ∗
      memRegion (b + 32#64) 8 ∗ memRegion (b + 40#64) 8 ∗ memRegion (b + 48#64) 8 ∗ memRegion (b + 56#64) 8 ∗ memRegion (b + 64#64) 8 ∗
      memRegion (b + 72#64) 8 ∗ memRegion (b + 80#64) 8 := by
  rw [msplit b 88 8 80 rfl (b + 8#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    msplit (b + 8#64) 80 8 72 rfl (b + 16#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    msplit (b + 16#64) 72 8 64 rfl (b + 24#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    msplit (b + 24#64) 64 8 56 rfl (b + 32#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    msplit (b + 32#64) 56 8 48 rfl (b + 40#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    msplit (b + 40#64) 48 8 40 rfl (b + 48#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    msplit (b + 48#64) 40 8 32 rfl (b + 56#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    msplit (b + 56#64) 32 8 24 rfl (b + 64#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    msplit (b + 64#64) 24 8 16 rfl (b + 72#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    msplit (b + 72#64) 16 8 8 rfl (b + 80#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide)]

omit [XHost] in
/-- The stack area up to the entry's `rsp = b + 88`: the frame's 88 bytes above the area below `b`. -/
theorem area88 {b lo : BitVec 64} (h1 : lo.toNat ≤ b.toNat) (h2 : b.toNat + 88 < 2 ^ 64) :
    memRegion lo ((b + 88#64).toNat - lo.toNat) = memRegion b 88 ∗ memRegion lo (b.toNat - lo.toNat) := by
  have e : (b + 88#64).toNat - lo.toNat = (b.toNat - lo.toNat) + 88 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [e, msplit lo _ (b.toNat - lo.toNat) 88 rfl b (by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := lo.isLt; lia) (by lia), sepConj_comm]

omit [XHost] in
theorem sw64G (x : BitVec 32) : BitVec.ofNat 64 x.toNat = BitVec.setWidth 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]

omit [XHost] in
theorem t_of_sG {s t : BitVec 64} (h : s = t - 88#64) : t = s + 88#64 := by rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- `piResultS` unfolded once, without equation lemmas (`WellFounded.Nat.fix_eq`). -/
theorem pr_unfold (st : Store) (h : Handle) : Red.piResultS st h = (match st.viewE? h with
    | some (.forallE _ b) => if b < h then Red.piResultS st b else none
    | some _ => some h
    | none => none) := by
  delta Red.piResultS
  rw [WellFounded.Nat.fix_eq]
  cases st.viewE? h with
  | none => rfl
  | some v => cases v <;> rfl

omit [XHost] in
theorem pr_forall {st : Store} {h ty b : Handle} (hv : st.viewE? h = some (.forallE ty b)) (hb : b < h) :
    Red.piResultS st h = Red.piResultS st b := by
  rw [pr_unfold, hv]; simp only [hb, if_true]

omit [XHost] in
theorem pr_other {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hnf : ∀ ty b, v ≠ .forallE ty b) : Red.piResultS st h = some h := by
  rw [pr_unfold, hv]
  cases v with
  | forallE ty b => exact absurd rfl (hnf ty b)
  | _ => rfl

/-- An end's memory: the callee's or the function's cells absorbed. -/
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- The stack area split below the frame of 88 bytes. -/
theorem area_split88 {lo r : BitVec 64} (h : lo.toNat + 88 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 88) 88 ∗ memRegion lo ((r - 88#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 88) h]
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-- The environment's cells but ENV's words from `o` on. -/
def EnvAt (S : BitVec 64) (e : EnvImg) (o : Nat) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.eb ↦₆₄* e.ews.take o) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

theorem env_at (S : BitVec 64) (e : EnvImg) {o : Nat} {C : BitVec 64}
    (hC : C = e.eb + BitVec.ofNat 64 (8 * o)) (ho : o ≤ e.ews.length) :
    EnvCells S e = (C ↦₆₄* e.ews.drop o) ∗ EnvAt S e o := by
  have hw : (e.eb ↦₆₄* e.ews) = (e.eb ↦₆₄* e.ews.take o) ∗ (C ↦₆₄* e.ews.drop o) := by
    conv => lhs; rw [← List.take_append_drop o e.ews]
    rw [ConLecheX86.WordArrays.pointsToWords64_append, List.length_take, Nat.min_eq_left ho, hC]
  delta EnvCells
  unfold EnvAt
  rw [hw]
  simp only [sepConj_assoc, sepConj_left_comm, sepConj_comm]

/-- The cells of `KCells` with ENV's words from `o` on apart. -/
def KAt' (W : KView) (S B : BitVec 64) (x : KImg (KView.withEnv W)) (o : Nat) : SepProp :=
  StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ EnvAt S x.env o ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    W.keptCells S B x.kept

theorem kcells_at (S B : BitVec 64) (x : KImg (KView.withEnv W)) {o : Nat} {C : BitVec 64}
    (hC : C = x.env.eb + BitVec.ofNat 64 (8 * o)) (ho : o ≤ x.env.ews.length) :
    KCells (KView.withEnv W) S B x = (C ↦₆₄* x.env.ews.drop o) ∗ KAt' W S B x o := by
  show StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ W.keptCells S B x.kept = _
  rw [env_at S x.env hC ho]
  unfold KAt'
  simp only [sepConj_assoc, sepConj_left_comm, sepConj_comm]

/-- A u32 load zero-extended: the low half of the word. -/
theorem sw_low' (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = ConLecheX86.Prove.Store.fld w 0 32 := by
  delta ConLecheX86.Prove.Store.fld
  simp only [BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]
  lia

theorem getD_drop' (ws : List (BitVec 64)) (o i : Nat) : (ws.drop o).getD i 0#64 = ws.getD (o + i) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

omit [XHost] in
/-- A level handle that decodes is a node of the store, so below `2^32`. -/
theorem lt32_of_decodeLG {st : Store} (hwf : st.WF) {h : Handle} {l : Level} (hd : st.decodeL h = some l) :
    h < 2 ^ 32 := by
  obtain ⟨w, hw⟩ := ConLecheX86.Prove.Lvl.Zww.view_of_decodeL hd
  have hw' : (match st.node? h with | some (.l v) => some v | _ => none) = some w := hw
  revert hw'
  cases e : st.node? h with
  | none => intro hw'; simp at hw'
  | some v => intro _; exact (ConLecheX86.Prove.Store.handle_bounds hwf e).2

omit [XHost] in
theorem ls_factsG {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {us : List Handle}
    (hv : st.viewLs? h = some us) :
    u64At img.us (h + 2) = BitVec.ofNat 64 us.length ∧
      (∀ i (hi : i < us.length), (img.us.getD (h + 4 + i) 0).toNat = us[i]) ∧
      h + 4 + us.length ≤ img.top ∧ h + 4 ≤ img.us.length ∧ h < 2 ^ 32 ∧
      ∀ v ∈ us, (st.decodeL v).isSome := by
  have hn := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  obtain ⟨-, hF⟩ := hok.arena.node h ent hent
  have h1 := hok.wf2.span h ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  rw [hev] at hF h1
  have hu : (Node.ls us).units = 2 * (2 + (us.length + 1) / 2) := rfl
  have h1' : (h : Nat) + 2 * (2 + (us.length + 1) / 2) ≤ (st.top : Nat) := hu ▸ h1.2
  have hF' : u64At img.us (h + 2) = BitVec.ofNat 64 us.length ∧
      ∀ i (hi : i < us.length), (img.us.getD (h + 4 + i) 0).toNat = us[i] := hF
  have hd := ConLecheX86.Link.decodeLs_isSome_of_view hok.wf hv
  have hd' : (if us.all (· < h) then st.decodeLList us else none).isSome = true := by
    have := hd
    change (match st.viewLs? h with
      | some us => if us.all (· < h) then st.decodeLList us else none
      | none => none).isSome = true at this
    rw [hv] at this; exact this
  have hall : ∀ v ∈ us, (st.decodeL v).isSome := by
    split at hd'
    · rw [ConLecheX86.Link.decodeLList_isSome, List.all_eq_true] at hd'
      exact hd'
    · exact absurd hd' (by simp)
  have htop : img.top = st.top := hok.top
  refine ⟨hF'.1, hF'.2, ?_, ?_, ?_, hall⟩
  · rw [htop]; lia
  · lia
  · lia

omit [XHost] in
/-- M3a's `lsView` of a level list node. -/
theorem lsView_runG {h : Handle} {σ : RState} {L : List Handle} (hv : σ.store.viewLs? h = some L) :
    Red.lsView h σ = .ok (L, σ) := by
  delta Red.lsView Red.readS
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hv, Pure.pure, StateT.pure,
    Except.pure, Except.bind]

/-- `KAt` and `inst_lparams`'s argument cells, by `rfl` (no equation lemma of another module's definition). -/
theorem katG {β : Type} {V : KView} (y : KArgs V β) (x : KImg V) (φ : Nat) (xc : SepProp) (r : BitVec 64)
    (F : SepProp) : KAt V y x φ xc r F =
      (KCells V y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗ xc ∗ memRegion y.lo (r.toNat - y.lo.toNat) ∗ F) := rfl

omit [XHost] in
theorem ilaxc (b : BitVec 64) (q q' : Nat) (ksL vsL : List Handle) (h : Handle) :
    ILA.xcells ⟨.env b q, .arena q', ksL, vsL, h⟩ = (emp ∗ emp) := rfl

/-- `KCells` at `withEnv`, ENV's cells named (by `rfl`). -/
theorem kcells_env (S B : BitVec 64) (x : KImg (KView.withEnv W)) :
    KCells (KView.withEnv W) S B x = StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ EnvCells S x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ W.keptCells S B x.kept := rfl

theorem zpost_eq (x : Lvl.Zeroness.Args) (t r : MachineData) :
    Lvl.Zeroness.zC.post x t r = Lvl.Zeroness.Cells x t.regs.rsp.toBitVec := rfl

omit [XHost] in
theorem zcells_eq (x : Lvl.Zeroness.Args) (rsp : BitVec 64) : Lvl.Zeroness.Cells x rsp =
    ((X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ memRegion x.lo (rsp.toNat - x.lo.toNat)) := rfl

theorem wpS_ent' {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

set_option maxHeartbeats 4000000 in
/-- **The entry**: the stack guard, the frame, the arguments saved, the structure's type loaded (`C + 16`). -/
theorem r_entry {k : Nat} (hk : XInfixAt InferGuard.code k) (n : Nat) (y : KArgs (KView.withEnv W) GArg)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K n y R ra t).Region ((guardC2 W K n).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hst, hal, ⟨⟨⟨h14, h15, hregs, hrep, hn, htop, hlo, -⟩, htab, hilt⟩, h1, htypes,
    hctor⟩, ⟨hacc, -, harea⟩⟩ := hpre
  obtain ⟨o, cvT, caps, hC, hf, hcrec⟩ := struct_found hrep.2.2.1.1 htab h1
  have hlive : LiveE y.σ.store cvT.type := found_type_live htypes hf
  have hr := hrep.2.2.1.1
  have ho6 : o + 6 ≤ y.x.env.et := hcrec.1
  have hetl : y.x.env.et ≤ y.x.env.ews.length := hr.et_le
  have hdx : s.regs.rdx.toBitVec = (envOf y.x).eb + BitVec.ofNat 64 (8 * o) := by
    rw [← hC]; exact hregs.2.2.1
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have hS : WrOK s.regs.r14.toBitVec 4096 := h14 ▸ hacc.1.1
  have hB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := h15 ▸ hacc.1.2.1
  refine wpS_ent' (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
    (KCells (KView.withEnv W) y.S y.B y.x ∗ ((y.S + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗
      ((y.S + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat) ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) ?_ ?_
  · delta guardC2 guardC rmCX
    simp only [rmC, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, h14, hrt]
    xent
  xstep 3
  ·
    xend
    rw [guardC2_outcome]
    exact rmC.out_end (KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hdf hkept (end_any hm (by xent))
  rename_i hg
  have hg' : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    simpa [BitVec.ult] using hg
  have hlo' : y.lo.toNat + 88 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  obtain ⟨hsr, hsw⟩ : StackAt 88 s.regs.rsp.toBitVec := harea.guard (by lia)
  have hE : WrOK s.regs.rdx.toBitVec (8 * y.x.env.ews.length - 8 * o) := by
    have h0 : WrOK y.x.env.eb (8 * y.x.env.ews.length) := hacc.2.2.1.1
    rw [hdx]; exact h0.sub (8 * o) _ (by lia)
  refine wpS_ent' (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗
    (s.regs.rdx.toBitVec ↦₆₄* y.x.env.ews.drop o) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 88) 88 ∗
    (KAt' W y.S y.B y.x o ∗ ((y.S + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗ ((y.S + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat) ∗
      memRegion y.lo ((s.regs.rsp.toBitVec - 88#64).toNat - y.lo.toNat)) ∗ R) ?_ ?_
  · rw [kcells_at W y.S y.B y.x hdx (by lia), area_split88 hlo']
    xent
  have hd2 : 2 < (y.x.env.ews.drop o).length := by rw [List.length_drop]; lia
  have hts : t.regs = s.regs := hst.symm
  xrun hk
  xcut (.gres o cvT caps cvT.type)
  · refine ⟨by rw [hrt], hdf, hkept, by rw [hts], by rw [hts], by rw [hts], ?_, ?_, hlive, rfl⟩
    · have hS' : t.regs.r14.toBitVec = y.S := by rw [hts]; exact h14
      have hB' : t.regs.r15.toBitVec = y.B := by rw [hts]; exact h15
      have hal' : t.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hts]; exact hal
      have hroom : y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by rw [hrt]; exact hg'
      have harea' : StackArea y.lo t.regs.rsp.toBitVec := by rw [hts]; exact harea
      have hregs' : GArg.regs y.σ y.a t := by delta GArg.regs; rw [hts]; exact hregs
      exact ⟨hS', hB', hal', hroom, harea', hlo, htop, hn, hregs', hrep, htab, hilt, htypes, hctor, hacc, hC,
        hf, hcrec⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop o y.x.env.ews).getD 2 0#64))).toNat = cvT.type
      rw [sw_low', getD_drop']
      exact hcrec.2.2.2.1
  · simp only [FrameG, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [kcells_at W y.S y.B y.x hdx (by lia), hts]
    rw [h14] at hm
    xsep hm
  · show 7 * PW + cvT.type < 8 * PW
    have h32 := hlive.lt32 hrep.1.wf
    have h32' : (cvT.type : Nat) < 4294967296 := h32
    delta PW
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h32' _) (by decide)

set_option maxHeartbeats 4000000 in
theorem r_gres {k : Nat} (hk : XInfixAt InferGuard.code k) (n : Nat) (y : KArgs (KView.withEnv W) GArg)
    (R : SepProp) (ra : Int64) (t : MachineData) (o : Nat) (cvT : CValH) (caps : IndCapsH) (h : Handle) :
    (cuts W K n y R ra t).Region ((guardC2 W K n).Outcome 0 y R ra t) (.gres o cvT caps h) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, h12, fx, hax, hlive, hpr⟩ := hpre
  have hok := fx.rep.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hlive
  obtain ⟨htag, hfl, hh1, hlen, hh32⟩ := live_factsGE hok hv
  have hu3 : 3 ≤ (Node.e v).units := units3G v
  have hS : y.S = s.regs.r14.toBitVec := by rw [← fx.S, h14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [← fx.B, h15]
  have hBr : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := hB ▸ fx.acc.1.2.1
  have hb := t_of_sG hsp
  rw [frame_relG hb, ← hsp]
  simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  delta StoreCells2
  simp only [hS, hB]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := y.x.img.us) (by xent) hBr (fun hUs => ?_)
  obtain ⟨rsg, asg⟩ := hUs.tag s.regs.rax.toBitVec (by lia)
  obtain ⟨rs2, as2⟩ := hUs.unit s.regs.rax.toBitVec 8 2 rfl (by lia)
  xrun hk
  ·
    rename_i h7
    rw [hax] at h7
    have hn7 := tag_neG hok.arena hv h7
    xcut (.gresend o cvT caps h v)
    · refine ⟨⟨hsp, hdf, hkept, h14, h15, h12⟩, fx, hax, ?_, hv, ?_, ?_⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
          (y.x.img.us.getD s.regs.rax.toBitVec.toNat 0#32)))).toNat = tagOf (.e v)
        rw [hax]
        have := tag_valG hok.arena hv
        rw [BitVec.toNat_setWidth, this, BitVec.toNat_ofNat]
        have hlt : tagOf (.e v) < 256 := by cases v <;> exact of_decide_eq_true rfl
        lia
      · intro a b he; exact hn7 (by rw [he]; rfl)
      · rw [hpr]; exact pr_other hv (fun a b he => hn7 (by rw [he]; rfl))
    · rw [frame_relG hb, ← hsp]
      simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      delta StoreCells2
      simp only [hS, hB]
      xsep hm
    · show 6 * PW + 1 < 7 * PW + h
      delta PW; lia
  ·
    rename_i h7
    rw [hax] at h7
    have hte := tag_ofG hok.arena hv (by decide) h7
    obtain ⟨dom, body, rfl⟩ : ∃ a b, v = .forallE a b := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd hte (of_decide_eq_true rfl)
    have hpk : y.x.img.us.getD (h + 2) 0 = BitVec.ofNat 32 body := hfl.2
    obtain ⟨hdw, hbw, hld, hlb⟩ := forall_kidsG hok.wf hv
    have hd32 : dom < 2 ^ 32 := Nat.lt_trans hdw hh32
    have hb32 : body < 2 ^ 32 := Nat.lt_trans hbw hh32
    xcut (.gres o cvT caps body)
    · refine ⟨hsp, hdf, hkept, h14, h15, h12, fx, ?_, hlb, ?_⟩
      · show (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = body
        rw [hax]; exact unit_val hpk hb32
      · rw [hpr, pr_forall hv hbw]
    · rw [frame_relG hb, ← hsp]
      simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      delta StoreCells2
      simp only [hS, hB]
      xsep hm
    · show 7 * PW + body < 7 * PW + h
      exact Nat.add_lt_add_left hbw _

set_option maxHeartbeats 4000000 in
theorem r_gresend {k : Nat} (hk : XInfixAt InferGuard.code k) (n : Nat) (y : KArgs (KView.withEnv W) GArg)
    (R : SepProp) (ra : Int64) (t : MachineData)
    (hz : Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    (hH : ∀ fe x σ, KRep (KView.withEnv W) fe x σ → InferH fe σ.store x.hs)
    (hL : ∀ fe x σ, KRep (KView.withEnv W) fe x σ → 83 ≤ x.hs.length)
    (o : Nat) (cvT : CValH) (caps : IndCapsH) (h : Handle) (v : NodeE) :
    (cuts W K n y R ra t).Region ((guardC2 W K n).Outcome 0 y R ra t) (.gresend o cvT caps h v) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12⟩, fx, hax, hcx, hv, hnf, hpr⟩ := hpre
  have hok := fx.rep.1
  obtain ⟨htag, hfl, hh1, hlen, hh32⟩ := live_factsGE hok hv
  have hu3 : 3 ≤ (Node.e v).units := units3G v
  have hS : y.S = s.regs.r14.toBitVec := by rw [← fx.S, h14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [← fx.B, h15]
  have hBr : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := hB ▸ fx.acc.1.2.1
  have hb := t_of_sG hsp
  rw [frame_relG hb, ← hsp]
  simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  delta StoreCells2
  simp only [hS, hB]
  have hlt : tagOf (.e v) < 256 := by cases v <;> exact of_decide_eq_true rfl
  have hcx32 : BitVec.setWidth 32 s.regs.rcx.toBitVec = BitVec.ofNat 32 (tagOf (.e v)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, hcx, BitVec.toNat_ofNat]
  have hr88 : (t.regs.rsp.toBitVec - 88#64).toNat = t.regs.rsp.toBitVec.toNat - 88 := by
    have := fx.room; have := fx.lo; unfold cStackSlack at *
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 88 := by rw [hsp]; exact hr88
  have hroom := fx.room
  have hlo := fx.lo
  unfold cStackSlack at hlo
  have htl := t.regs.rsp.toBitVec.isLt
  xrun hk
  ·
    rename_i h3
    have hn3 : tagOf (.e v) ≠ 3 := by
      intro he; rw [hcx32, he] at h3; exact absurd h3 (by decide)
    xcut (.gformer o cvT caps h)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12⟩, fx, hpr, v, hv, fun u he => hn3 (by rw [he]; rfl)⟩
    · rw [frame_relG hb, ← hsp]
      simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      delta StoreCells2
      simp only [hS, hB]
      xsep hm
    · show 6 * PW < 6 * PW + 1
      lia
  ·
    rename_i h3
    have hte : tagOf (.e v) = 3 := by
      rw [hcx32] at h3
      have := congrArg BitVec.toNat h3
      simp only [BitVec.toNat_ofNat] at this
      lia
    obtain ⟨u, rfl⟩ : ∃ u, v = .sort u := by
      cases v <;> first | exact ⟨_, rfl⟩ | exact absurd hte (of_decide_eq_true rfl)
    obtain ⟨huh, l, hl⟩ := sort_levelG hok.wf hv
    have hu32 : u < 2 ^ 32 := Nat.lt_trans huh hh32
    have hpk : y.x.img.us.getD (h + 2) 0 = BitVec.ofNat 32 u := (u64At_pack (hfl : u64At _ _ = pack u 0) hu32
      (by decide)).1
    rw [ConLecheX86.Prove.Lvl.Zeroness.split8 (r := s.regs.rsp.toBitVec) (by lia)]
    have hSa : WrOK s.regs.r14.toBitVec 4096 := hS ▸ fx.acc.1.1
    obtain ⟨hsr, hsw⟩ : StackAt 96 t.regs.rsp.toBitVec := fx.area.guard (by lia)
    xcallHe hz with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, y.σ.store, y.x.img.us, y.lo, y.lim, u, l⟩ :
      Lvl.Zeroness.Args) (frame := F)
    case hd => decide
    case hmem =>
      delta Lvl.Zeroness.zC Lvl.Zeroness.Cells
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero]
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      have := fx.al; lia
    case hdf => exact hdf
    case hargs =>
      refine ⟨rfl, rfl, ?_, hok.wf2, hok.arena, hl, ?_⟩
      · show (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat % 2 ^ 32 = u
        rw [hax, unit_val hpk hu32]
        exact Nat.mod_eq_of_lt hu32
      · show y.lo.toNat + 32 ≤ y.lim.toNat
        lia
    case hacc =>
      delta Lvl.Zeroness.zC
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hBr, by xacc, ?_⟩
      have h96 := fx.area.below (n := 96) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - (8 : BitVec 64) by
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h96
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - (8 : BitVec 64))
      rw [show s.regs.rsp.toBitVec - (8 : BitVec 64) = t.regs.rsp.toBitVec - BitVec.ofNat 64 96 + 0#64 by
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact ⟨hsr.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_add]; lia),
        hsw.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_add]; lia)⟩
    case hend =>
      intro ra' a' s' hends hm'
      refine Runs.done (Or.inl ?_)
      rw [guardC2_outcome]
      exact rmC.out_end_of (KView.withEnv W) hends h14 h15 hkept (end_any hm' (by xent))
    case hret =>
      intro s' hres
      simp only [afterCall, MachineData.noMem] at hres
      have hHL : 83 ≤ y.x.hs.length := hL y.fe y.x y.σ fx.rep
      have hIH : InferH y.fe y.σ.store y.x.hs := hH y.fe y.x y.σ fx.rep
      have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * y.x.hs.length) := hS ▸ fx.acc.2.2.2.1
      have hH66 : RdOK (s.regs.r14.toBitVec + 8456#64) 4 := by
        refine hHr.within ?_
        rw [show s.regs.r14.toBitVec + 8456#64 - (s.regs.r14.toBitVec + 8192#64) = 264#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        show 264 + 4 ≤ 4 * y.x.hs.length
        lia
      rw [ConLecheX86.Prove.Store.words32_cell (s.regs.r14.toBitVec + 8192#64) y.x.hs 66 (by lia),
        show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * 66) = s.regs.r14.toBitVec + 8456#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xstep 3
      ·
        rename_i hne
        have hz1 : Lvl.Zeroness.zclass l ≠ 1 := by
          intro he
          rw [hres, he] at hne
          exact absurd hne (by decide)
        have hza : l.isAlwaysZero = false := by
          cases e : l.isAlwaysZero
          · rfl
          · exact absurd ((Lvl.Zeroness.zclass_eq_one_iff l).2 e) hz1
        xcut (.gok o cvT caps y.σ y.x y.φ)
        · refine ⟨⟨hsp, rfl, hkept, h14, h15, h12⟩, fx, ?_, fx.rep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩
          delta gM
          rw [guard_found (en := y.a.tb.entryH y.a.i) fx.found, run_bind_ok (sortPart_sort hpr hv hl)]
          simp only [hza]
          rfl
        · rw [frame_relG hb, ← hsp]
          simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          delta StoreCells2
          simp only [hS, hB]
          rw [ConLecheX86.Prove.Lvl.Zeroness.split8 (r := s.regs.rsp.toBitVec) (by lia),
            ConLecheX86.Prove.Store.words32_cell (s.regs.r14.toBitVec + 8192#64) y.x.hs 66 (by lia),
            show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * 66) = s.regs.r14.toBitVec + 8456#64 by
              ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.r14.toBitVec + 8456#64 + 4#64 = s.regs.r14.toBitVec + 8460#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
            show 66 + 1 = 67 from rfl]
          simp only [zpost_eq, zcells_eq, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
          xsep hm
        · show 0 < 6 * PW + 1
          lia
      ·
        rename_i heq
        have hz1 : Lvl.Zeroness.zclass l = 1 := by
          have h2 := Lvl.Zeroness.zclass_le l
          rw [hres] at heq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
          lia
        have hza : l.isAlwaysZero = true := (Lvl.Zeroness.zclass_eq_one_iff l).1 hz1
        delta Lvl.Zeroness.zC Lvl.Zeroness.Cells
        simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, FrameS]
        xrun hk
        xcut (.grows o cvT caps y.σ y.x y.φ (y.x.hs.getD 66 0#32).toNat .zero)
        · refine ⟨⟨hsp, rfl, hkept, h14, h15, h12⟩, fx, ?_, hIH.lzero.1, BitVec.isLt _, by decide, fx.rep,
            KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩
          delta gM
          rw [guard_found (en := y.a.tb.entryH y.a.i) fx.found, run_bind_ok (sortPart_sort hpr hv hl)]
          simp only [hza, ite_true]
          rfl
        · rw [frame_relG2 hb, ← hsp, sw64G]
          simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, FrameS]
          delta StoreCells2
          simp only [hS, hB]
          rw [ConLecheX86.Prove.Lvl.Zeroness.split8 (r := s.regs.rsp.toBitVec) (by lia),
            ConLecheX86.Prove.Store.words32_cell (s.regs.r14.toBitVec + 8192#64) y.x.hs 66 (by lia),
            show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * 66) = s.regs.r14.toBitVec + 8456#64 by
              ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.r14.toBitVec + 8456#64 + 4#64 = s.regs.r14.toBitVec + 8460#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
            show 66 + 1 = 67 from rfl]
          xsep hm
        · show 5 * PW < 6 * PW + 1
          delta PW
          lia

omit [XHost] in
/-- The frame given back at the return: the return cell, and the 88 bytes below it to the stack area. -/
theorem frameS_ent (ra : Int64) (t : MachineData) (b : BitVec 64) :
    FrameS ra t b (memRegion (b + 32#64) 8) ⊢ memRegion (b + 88#64) 8 ∗ memRegion b 88 := by
  rw [frame88]
  unfold FrameS
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _)))))))))))) ?_
  xent

theorem r_gok {k : Nat} (hk : XInfixAt InferGuard.code k) (n : Nat) (y : KArgs (KView.withEnv W) GArg)
    (R : SepProp) (ra : Int64) (t : MachineData)
    (o : Nat) (cvT : CValH) (caps : IndCapsH) (σ1 : RState) (x1 : KImg (KView.withEnv W)) (φ1 : Nat) :
    (cuts W K n y R ra t).Region ((guardC2 W K n).Outcome 0 y R ra t) (.gok o cvT caps σ1 x1 φ1) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12⟩, fx, hM, hrep, hgeo, hext, hφ, hext_pk⟩ := hpre
  have hb := t_of_sG hsp
  rw [frame_relG hb, ← hsp]
  simp only [FrameS]
  have hroom := fx.room
  have hlo := fx.lo
  unfold cStackSlack at hlo
  have htl := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 88 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨hsr, hsw⟩ : StackAt 96 t.regs.rsp.toBitVec := fx.area.guard (by lia)
  xrun hk
  xend
  rw [guardC2_outcome]
  refine rmC.out_ret (KView.withEnv W) () σ1 x1 φ1 ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hM, trivial, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  · show s.regs.rsp.toBitVec + 96#64 = t.regs.rsp.toBitVec + 8#64
    rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · show m ⊨ _
    rw [hb, area88 (b := s.regs.rsp.toBitVec) (by lia) (by lia)]
    have hm2 := SepProp.Satisfies.mono (sepConj_mono_left (frameS_ent ra t s.regs.rsp.toBitVec)) hm
    refine SepProp.Satisfies.mono ?_ hm2
    dsimp only
    xent

set_option maxHeartbeats 4000000 in
/-- **The former's path** (`infer_guard__gformer`): `inst_lparams` of the structure's type at the projection's
universe arguments, `former_sort_loop` over its parameters and indices, `lvl_zeroness` of the sort found. -/
theorem r_gformer {k : Nat} (hk : XInfixAt InferGuard.code k) (n : Nat) (y : KArgs (KView.withEnv W) GArg)
    (R : SepProp) (ra : Int64) (t : MachineData)
    (hz : Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    {nl : Nat} (hnl : nl + 512 ≤ cStackSlack)
    (hilp : (instLPK W nl).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hfsl : (formerSortLoopC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "former_sort_loop"))
    (o : Nat) (cvT : CValH) (caps : IndCapsH) (r : Handle) :
    (cuts W K n y R ra t).Region ((guardC2 W K n).Outcome 0 y R ra t) (.gformer o cvT caps r) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12⟩, fx, hpr, v, hv, hns⟩ := hpre
  have hok := fx.rep.1
  have hr := fx.rep.2.2.1.1
  have hcrec := fx.crec
  have ho6 : o + 6 ≤ y.x.env.et := hcrec.1
  have hetl : y.x.env.et ≤ y.x.env.ews.length := hr.et_le
  have hS : y.S = s.regs.r14.toBitVec := by rw [← fx.S, h14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [← fx.B, h15]
  have hb := t_of_sG hsp
  have hdx : t.regs.rdx.toBitVec = y.x.env.eb + BitVec.ofNat 64 o * 8#64 := by
    rw [fx.regs.2.2.1, fx.hC, Nat.mul_comm, BitVec.ofNat_mul]
  rw [frame_relG hb, ← hsp, kcells_env]
  simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, FrameS]
  delta StoreCells2 EnvCells
  simp only [hS, hB, hdx]
  have hroom := fx.room
  have hlo := fx.lo
  unfold cStackSlack at hlo
  have htl := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 88 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨hsr, hsw⟩ : StackAt 96 t.regs.rsp.toBitVec := fx.area.guard (by lia)
  have hSa : WrOK s.regs.r14.toBitVec 4096 := hS ▸ fx.acc.1.1
  have hBr : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := hB ▸ fx.acc.1.2.1
  have hEa : WrOK y.x.env.eb (8 * y.x.env.ews.length) := fx.acc.2.2.1.1
  have hcap := hr.ews_cap
  have hoN : (BitVec.ofNat 64 o).toNat = o := Nat.mod_eq_of_lt (by lia)
  obtain ⟨hlw, hlc, hli⟩ : ListAt y.x.env.ews y.x.env.et
      (ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 1) 0) 32 32) cvT.lps := hcrec.2.2.1
  have hoff32 : ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 1) 0) 32 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hX : BitVec.setWidth 64 (BitVec.setWidth 32 (y.x.env.ews.getD ((BitVec.ofNat 64 o).toNat + 1) 0#64 >>> 32)) =
      BitVec.ofNat 64 (ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 1) 0) 32 32) := by
    rw [hoN]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rfl
  have hlw1 : 1 ≤ listWords cvT.lps.length := by show 1 ≤ (cvT.lps.length + 2) / 2; lia
  have hoffl : ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 1) 0) 32 32 < y.x.env.ews.length := by lia
  have hus : t.regs.rsi.toBitVec.toNat = y.a.us := fx.regs.2.1
  obtain ⟨usL, husL⟩ := Option.isSome_iff_exists.1 fx.regs.2.2.2.2.1
  have husL0 := husL
  obtain ⟨u, hu⟩ : ∃ u : Nat, u = y.a.us := ⟨_, rfl⟩
  rw [← hu] at husL hus
  obtain ⟨hlen1, hcells, hext, hul, hu32, hdec⟩ := ls_factsG hok husL
  have hrd : RdOK (y.x.env.eb +
      BitVec.ofNat 64 (ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 1) 0) 32 32) * 8#64) 4 := by
    refine RdOK.within_wr hEa ?_
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    lia
  generalize hfd : ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 1) 0) 32 32 = f at hX hoffl hoff32 hrd hlw hlc hli
  have he12 : RdOK (y.x.env.eb + BitVec.ofNat 64 o * 8#64 + 12#64) 4 := by
    refine RdOK.within_wr hEa ?_
    rw [BitVec.add_assoc, BitVec.add_comm y.x.env.eb, BitVec.add_sub_cancel]
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
  refine ConLecheX86.F2.Store.Given.wpS_rd (w := .W32) (ea := y.x.env.eb + BitVec.ofNat 64 o * 8#64 + 12#64) (v := BitVec.setWidth 32 (y.x.env.ews.getD ((BitVec.ofNat 64 o).toNat + 1) 0#64 >>> 32))
    (MemRd.of_words64_ix_at (a := y.x.env.eb) (idx := BitVec.ofNat 64 o) (c := 12) (j := (BitVec.ofNat 64 o).toNat + 1) (o := 4) rfl rfl rfl rfl (by xent) (by decide) (by lia)) (fun re1 => ?_)
  xstep 5
  clear re1 he12
  rw [hX]
  xstep 4
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := y.x.img.us) (by xent) hBr (fun hUl => ?_)
  obtain ⟨rl2, al2⟩ := hUl.pair t.regs.rsi.toBitVec 8 2 rfl (by rw [hus]; lia)
  xstep 1
  clear rl2 al2 hUl
  xstep 4
  have hi1 : BitVec.toNat (BitVec.ofNat 64 f * 8#64) / 8 = f := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
  have hi3 : (BitVec.ofNat 64 o * 8#64 + 16#64).toNat / 8 = o + 2 := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
  have hlen1' : u64At y.x.img.us (t.regs.rsi.toBitVec.toNat + 2) = BitVec.ofNat 64 usL.length := by
    rw [hus]; exact hlen1
  simp only [hi1, hi3, hlen1']
  have hcnt : (BitVec.setWidth 64 (BitVec.setWidth 32 (y.x.env.ews.getD f 0#64))).toNat = cvT.lps.length := by
    rw [sw_low']; exact hlc
  have hty : (BitVec.setWidth 64 (BitVec.setWidth 32 (y.x.env.ews.getD (o + 2) 0#64))).toNat = cvT.type := by
    rw [sw_low']; exact hcrec.2.2.2.1
  have hlive : LiveE y.σ.store cvT.type := found_type_live fx.types fx.found
  obtain ⟨vT, hvT⟩ := Option.isSome_iff_exists.1 hlive
  have hdecT := ConLecheX86.Link.decodeE_isSome_of_view hok.wf hvT
  have hulen : usL.length < 2 ^ 64 := by
    have h1 : u + 4 + usL.length ≤ y.x.img.top := hext
    have h2 : y.x.img.top = y.σ.store.top := hok.top
    have h3 : (y.σ.store.top : Nat) ≤ y.σ.store.cap := hok.wf.top_le
    have h4 : (y.σ.store.cap : Nat) ≤ 2 ^ 32 := hok.wf.cap_le
    lia
  have hmin : (if (BitVec.setWidth 64 (BitVec.setWidth 32 (y.x.env.ews.getD f 0#64))).ult
      (BitVec.ofNat 64 usL.length) = true then BitVec.setWidth 64 (BitVec.setWidth 32 (y.x.env.ews.getD f 0#64))
      else BitVec.ofNat 64 usL.length).toNat = min cvT.lps.length usL.length := by
    have hl : (BitVec.ofNat 64 usL.length).toNat = usL.length := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
    split
    · rename_i hlt
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, hcnt, hl] at hlt
      rw [hcnt]; lia
    · rename_i hlt
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, hcnt, hl] at hlt
      rw [hl]; lia
  xcallKX2 hilp with ({ y with a := (⟨.env y.x.env.eb (2 * f + 1), .arena (u + 4), cvT.lps, usL,
      cvT.type⟩ : ILA) } : KArgs (KView.withEnv W) ILA) (frame := F)
  case hmem =>
    simp only [katG, ilaxc, kcells_env, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    delta StoreCells2 EnvCells
    simp only [hS, hB]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs =>
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    show (_ ∧ _ ∧ _ ∧ _ ∧ _) ∧ _
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hdecT⟩
    · show y.x.env.eb + BitVec.ofNat 64 f * 8#64 + 4#64 = y.x.env.eb + BitVec.ofNat 64 (4 * (2 * f + 1))
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    · show s.regs.r15.toBitVec + t.regs.rsi.toBitVec * 4#64 + 16#64 =
        s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (u + 4))
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hus]; lia
    · exact hmin
    · exact hty
    · intro v hv; exact hdec v (List.mem_of_mem_take hv)
  case hxi =>
    have hA : areaWs y.x.env y.x.env.eb = y.x.env.ews := by
      show (if y.x.env.eb = y.x.env.eb then y.x.env.ews else y.x.env.rws) = _
      exact if_pos rfl
    show ((y.x.env.eb = y.x.env.eb ∨ y.x.env.eb = y.x.env.rb) ∧
        2 * f + 1 + min cvT.lps.length usL.length ≤ 2 * (areaWs y.x.env y.x.env.eb).length ∧
        ∀ i, i < min cvT.lps.length usL.length →
          u32W (areaWs y.x.env y.x.env.eb) (2 * f + 1 + i) = cvT.lps.getD i 0) ∧
      (u + 4 + min cvT.lps.length usL.length ≤ y.x.img.top ∧
        ∀ i, i < min cvT.lps.length usL.length → (y.x.img.us.getD (u + 4 + i) 0).toNat = usL.getD i 0)
    rw [hA]
    have hlwd : listWords cvT.lps.length = (cvT.lps.length + 2) / 2 := rfl
    have hm1 : min cvT.lps.length usL.length ≤ cvT.lps.length := Nat.min_le_left _ _
    have hm2 : min cvT.lps.length usL.length ≤ usL.length := Nat.min_le_right _ _
    generalize min cvT.lps.length usL.length = mn at hm1 hm2 ⊢
    have hext' : u + 4 + usL.length ≤ y.x.img.top := hext
    refine ⟨⟨Or.inl rfl, ?_, ?_⟩, ?_, ?_⟩
    · lia
    · intro i hi
      have hi' : i < cvT.lps.length := by lia
      have hu := hli i hi'
      show (y.x.env.ews.getD ((2 * f + 1 + i) / 2) 0#64).toNat / 2 ^ (32 * ((2 * f + 1 + i) % 2)) % 2 ^ 32 =
        cvT.lps.getD i 0
      rw [show (2 * f + 1 + i) / 2 = f + (i + 1) / 2 by lia, show (2 * f + 1 + i) % 2 = (i + 1) % 2 by lia,
        show cvT.lps.getD i 0 = cvT.lps[i] by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]]
      exact hu
    · lia
    · intro i hi
      have hi' : i < usL.length := by lia
      have hu := hcells i hi'
      rw [show usL.getD i 0 = usL[i] by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]]
      exact hu
  case hrep => exact fx.rep
  case hn => exact fx.top
  case htop => exact fx.top
  case hlo => exact fx.lo
  case hneed =>
    show y.lo.toNat + nl + 8 ≤ s.regs.rsp.toBitVec.toNat
    unfold cStackSlack at hnl; lia
  case hacc => exact fx.acc
  case hxacc => exact ⟨trivial, trivial⟩
  case harea =>
    show StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
    have h96 := fx.area.below (n := 96) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h96
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    have := fx.al; lia
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl ?_)
    rw [guardC2_outcome]
    exact rmC.out_end_of (KView.withEnv W) hends h14 h15 hkept (end_any hm' (by xent))
  case hret =>
    intro s1 r1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hm1' : Red.instLPHF2 cvT.lps usL cvT.type y.σ = .ok (r1, σ1) := hm1
    obtain ⟨hr1, hl1⟩ : s1.regs.rax.toBitVec.toNat = r1 ∧ LiveE σ1.store r1 := hres1
    have hrep1' : KRep (KView.withEnv W) y.fe x1 σ1 := hrep1
    have hgeo1' : KGeom (KView.withEnv W) y.x x1 := hgeo1
    have hext1' : y.σ.store.Ext σ1.store := hext1
    have hext1'_pk := hext1_pk
    have hφ1' : φ1 ≤ y.φ := hφ1
    have hx1e : x1.env = y.x.env := hgeo1'.2.2.1
    have hr32 : r1 < 2 ^ 32 := hl1.lt32 hrep1'.1.wf
    have hknp := hcrec.2.2.2.2.2.2.2.2.1
    have hkni := hcrec.2.2.2.2.2.2.2.2.2.1
    simp only [katG, ilaxc, kcells_env, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, hx1e, afterCall]
    delta StoreCells2 EnvCells
    simp only [hS, hB]
    xstep 2
    have he28 : RdOK (y.x.env.eb + BitVec.ofNat 64 o * 8#64 + 28#64) 4 := by
      refine RdOK.within_wr hEa ?_
      rw [BitVec.add_assoc, BitVec.add_comm y.x.env.eb, BitVec.add_sub_cancel]
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    refine ConLecheX86.F2.Store.Given.wpS_rd (w := .W32) (ea := y.x.env.eb + BitVec.ofNat 64 o * 8#64 + 28#64) (v := BitVec.setWidth 32 (y.x.env.ews.getD ((BitVec.ofNat 64 o).toNat + 3) 0#64 >>> 32))
      (MemRd.of_words64_ix_at (a := y.x.env.eb) (idx := BitVec.ofNat 64 o) (c := 28) (j := (BitVec.ofNat 64 o).toNat + 3) (o := 4) rfl rfl rfl rfl (by xent) (by decide) (by lia)) (fun re3 => ?_)
    xstep 1
    clear re3 he28
    xstep 4
    have hknp' : ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 3) 0#64) 0 32 = caps.nparams := hknp
    have hkni' : ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 3) 0#64) 32 32 = caps.nIdx := hkni
    have hi4 : (BitVec.ofNat 64 o * 8#64 + 24#64).toNat / 8 = o + 3 := by
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    have hA' : (BitVec.setWidth 64 (BitVec.setWidth 32
        (y.x.env.ews.getD ((BitVec.ofNat 64 o).toNat + 3) 0#64 >>> 32))).toNat = caps.nIdx := by
      rw [hoN, ← hkni']
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      show _ = (y.x.env.ews.getD (o + 3) 0#64).toNat / 2 ^ 32 % 2 ^ 32
      lia
    have hB' : (BitVec.setWidth 64 (BitVec.setWidth 32
        (y.x.env.ews.getD ((BitVec.ofNat 64 o * 8#64 + 24#64).toNat / 8) 0#64))).toNat = caps.nparams := by
      rw [hi4, sw_low']; exact hknp'
    have hnp32 : caps.nparams < 2 ^ 32 := by rw [← hknp']; exact Nat.mod_lt _ (by decide)
    have hni32 : caps.nIdx < 2 ^ 32 := by rw [← hkni']; exact Nat.mod_lt _ (by decide)
    xcallK2 hfsl with ({ y with x := x1, σ := σ1, φ := φ1, a := (⟨r1, caps.nparams + caps.nIdx, y.a.D⟩ : HND) } :
      KArgs (KView.withEnv W) HND) (frame := F2)
    case hmem =>
      simp only [katG, kcells_env, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, hx1e]
      delta StoreCells2 EnvCells
      simp only [hS, hB]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs =>
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨?_, ?_, fx.regs.2.2.2.2.2, hl1⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = r1
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hr1, Nat.mod_eq_of_lt hr32,
          Nat.mod_eq_of_lt (by lia)]
      · show (BitVec.setWidth 64 (BitVec.setWidth 32
          (y.x.env.ews.getD ((BitVec.ofNat 64 o).toNat + 3) 0#64 >>> 32)) +
          BitVec.setWidth 64 (BitVec.setWidth 32
            (y.x.env.ews.getD ((BitVec.ofNat 64 o * 8#64 + 24#64).toNat / 8) 0#64))).toNat =
          caps.nparams + caps.nIdx
        rw [BitVec.toNat_add, hA', hB']; lia
    case hrep => exact hrep1'
    case hn => exact Nat.le_trans hφ1' fx.rank
    case htop => exact Nat.le_trans hφ1' fx.top
    case hlo => exact fx.lo
    case hneed =>
      show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
      lia
    case hacc => exact fx.acc.of_geom hgeo1'
    case hxacc => trivial
    case harea =>
      show StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
      have h96 := fx.area.below (n := 96) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h96
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      have := fx.al; lia
    case hdf => rfl
    case hend =>
      intro ra' a' s' hends hm'
      refine Runs.done (Or.inl ?_)
      rw [guardC2_outcome]
      exact rmC.out_end_of (KView.withEnv W) hends h14 h15 hkept (end_any hm' (by xent))
    case hret =>
      intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      have hm2' : formerSortLoopHF2 (K y.fe n y.e) y.a.D (caps.nparams + caps.nIdx) r1 σ1 = .ok (v2, σ2) := hm2
      have hres2' : resOL v2 σ2 s2 := hres2
      have hrep2' : KRep (KView.withEnv W) y.fe x2 σ2 := hrep2
      have hgeo2' : KGeom (KView.withEnv W) x1 x2 := hgeo2
      have hext2' : σ1.store.Ext σ2.store := hext2
      have hext2'_pk := hext2_pk
      have hφ2' : φ2 ≤ φ1 := hφ2
      have hx2e : x2.env = y.x.env := hgeo2'.2.2.1.trans hx1e
      have hgeo12 : KGeom (KView.withEnv W) y.x x2 := hgeo1'.trans hgeo2'
      have hext12 : y.σ.store.Ext σ2.store := hext1'.trans hext2'
      have hext12_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1' hext2' hext1'_pk hext2'_pk)
      have hφ12 : φ2 ≤ y.φ := Nat.le_trans hφ2' hφ1'
      simp only [katG, kcells_env, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, hx2e, afterCall]
      delta StoreCells2 EnvCells
      simp only [hS, hB]
      xstep 2
      ·
        xend
        rw [guardC2_outcome]
        exact rmC.out_end (KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept
          (end_any hm (by xent))
      rename_i hnz
      rcases v2 with _ | h2
      · exfalso
        have h0 : s2.regs.rax.toBitVec.toNat = 0 := hres2'
        have h00 : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, h0, Nat.zero_mod]; rfl)
        rw [h00] at hnz
        exact absurd hnz (by decide)
      obtain ⟨hr2, hd2⟩ : s2.regs.rax.toBitVec.toNat = h2 ∧ (σ2.store.decodeL h2).isSome := hres2'
      obtain ⟨oL, hoL⟩ := Option.isSome_iff_exists.1 hd2
      have hok2 := hrep2'.1
      have hh2 : h2 < 2 ^ 32 := lt32_of_decodeLG hok2.wf hoL
      have hrax2 : s2.regs.rax.toBitVec = BitVec.ofNat 64 h2 :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hr2, Nat.mod_eq_of_lt (by lia)])
      have hacc2 := fx.acc.of_geom hgeo12
      have hBr2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := hB ▸ hacc2.1.2.1
      have hsp2 : projGuardSortHF2 (K y.fe n y.e) y.a.D cvT caps y.a.us y.σ =
          .ok ((if (Level.zeronessOf oL).isNever then none else some oL), σ2) := by
        rw [sortPart_former hpr hv hns]
        have hilp' : instLevelParamsHF2 cvT.lps y.a.us cvT.type y.σ = .ok (r1, σ1) := by
          show (Red.lsView y.a.us >>= fun usL => Red.instLPHF2 cvT.lps usL cvT.type) y.σ = _
          rw [run_bind_ok (lsView_runG husL0)]; exact hm1'
        rw [run_bind_ok hilp']
        exact formerPart_some hm2' hoL
      xstep 2
      rw [ConLecheX86.Prove.Lvl.Zeroness.split8 (r := s.regs.rsp.toBitVec) (by lia)]
      xcallHe hz with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, σ2.store, x2.img.us, y.lo, y.lim, h2, oL⟩ :
        Lvl.Zeroness.Args) (frame := F3)
      case hd => decide
      case hmem =>
        delta Lvl.Zeroness.zC Lvl.Zeroness.Cells
        simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        have := fx.al; lia
      case hdf => rfl
      case hargs =>
        refine ⟨rfl, rfl, ?_, hok2.wf2, hok2.arena, hoL, ?_⟩
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat % 2 ^ 32 = h2
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hr2, Nat.mod_eq_of_lt hh2,
            Nat.mod_eq_of_lt (Nat.lt_trans hh2 (by decide)), Nat.mod_eq_of_lt hh2]
        · show y.lo.toNat + 32 ≤ y.lim.toNat
          lia
      case hacc =>
        delta Lvl.Zeroness.zC
        simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hBr2, by xacc, ?_⟩
        have h96 := fx.area.below (n := 96) (by lia)
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - (8 : BitVec 64) by
          rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h96
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - (8 : BitVec 64))
        rw [show s.regs.rsp.toBitVec - (8 : BitVec 64) = t.regs.rsp.toBitVec - BitVec.ofNat 64 96 + 0#64 by
          rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact ⟨hsr.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_add]; lia),
          hsw.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_add]; lia)⟩
      case hend =>
        intro ra' a' s' hends hm'
        refine Runs.done (Or.inl ?_)
        rw [guardC2_outcome]
        exact rmC.out_end_of (KView.withEnv W) hends h14 h15 hkept (end_any hm' (by xent))
      case hret =>
        intro s3 hres3
        simp only [afterCall, MachineData.noMem] at hres3
        have hz3 : s3.regs.rax.toBitVec = BitVec.ofNat 64 (Lvl.Zeroness.zclass oL) := hres3
        have hzle := Lvl.Zeroness.zclass_le oL
        xstep 2
        ·
          rename_i hzt
          have hzc : Lvl.Zeroness.zclass oL = 0 := by
            rw [hz3] at hzt
            rcases (show Lvl.Zeroness.zclass oL = 0 ∨ Lvl.Zeroness.zclass oL = 1 ∨
                Lvl.Zeroness.zclass oL = 2 by lia) with h | h | h
            · exact h
            · rw [h] at hzt; exact absurd hzt (by decide)
            · rw [h] at hzt; exact absurd hzt (by decide)
          have hnev : (Level.zeronessOf oL).isNever = true := (Lvl.Zeroness.zclass_eq_zero_iff oL).1 hzc
          xcut (.gok o cvT caps σ2 x2 φ2)
          · refine ⟨⟨hsp, rfl, hkept, h14, h15, h12⟩, fx, ?_, hrep2', hgeo12, hext12, hφ12, hext12_pk⟩
            delta gM
            rw [guard_found (en := y.a.tb.entryH y.a.i) fx.found, run_bind_ok hsp2]
            simp only [hnev, ite_true]
            rfl
          · rw [frame_relG hb, ← hsp]
            refine SepProp.Satisfies.mono (sepConj_mono_left (frameS_mono
              (pointsTo64_memRegion _ s2.regs.rax.toBitVec))) ?_
            rw [kcells_env]
            simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, FrameS]
            delta StoreCells2 EnvCells
            simp only [hS, hB, hx2e, hdx]
            rw [ConLecheX86.Prove.Lvl.Zeroness.split8 (r := s.regs.rsp.toBitVec) (by lia)]
            simp only [zpost_eq, zcells_eq, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
            xsep hm
          · show 0 < 6 * PW
            delta PW
            lia
        ·
          rename_i hzf
          have hz0 : Lvl.Zeroness.zclass oL ≠ 0 := by
            intro h
            rw [hz3, h] at hzf
            exact absurd hzf (by decide)
          have hnev : (Level.zeronessOf oL).isNever = false := by
            cases e : (Level.zeronessOf oL).isNever
            · rfl
            · exact absurd ((Lvl.Zeroness.zclass_eq_zero_iff oL).2 e) hz0
          have hnn : Level.zeronessOf oL ≠ .never := by
            intro he
            rw [he] at hnev
            exact absurd hnev (by decide)
          xrun hk
          xcut (.grows o cvT caps σ2 x2 φ2 h2 oL)
          · refine ⟨⟨hsp, rfl, hkept, h14, h15, h12⟩, fx, ?_, hoL, hh2, hnn, hrep2', hgeo12, hext12, hφ12, hext12_pk⟩
            delta gM
            rw [guard_found (en := y.a.tb.entryH y.a.i) fx.found, run_bind_ok hsp2]
            simp only [hnev, Bool.false_eq_true, ite_false, ↓reduceIte]
            rfl
          · rw [frame_relG2 hb, ← hsp, ← hrax2, kcells_env]
            simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, FrameS]
            delta StoreCells2 EnvCells
            simp only [hS, hB, hx2e, hdx]
            rw [ConLecheX86.Prove.Lvl.Zeroness.split8 (r := s.regs.rsp.toBitVec) (by lia)]
            simp only [zpost_eq, zcells_eq, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
            xsep hm
          · show 5 * PW < 6 * PW
            delta PW
            lia

theorem infer_guard_meets_of_grows {k : Nat} (hk : XInfixAt InferGuard.code k) (n : Nat)
    (hH : ∀ fe x σ, KRep (KView.withEnv W) fe x σ → InferH fe σ.store x.hs)
    (hL : ∀ fe x σ, KRep (KView.withEnv W) fe x σ → 83 ≤ x.hs.length)
    {nl : Nat} (hnl : nl + 512 ≤ cStackSlack)
    (hilp : (instLPK W nl).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hfsl : (formerSortLoopC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "former_sort_loop"))
    (hz : Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    (hgrows : ∀ (y : KArgs (KView.withEnv W) GArg) (R : SepProp) (ra : Int64) (t : MachineData) (o : Nat)
      (cvT : CValH) (caps : IndCapsH) (σ1 : RState) (x1 : KImg (KView.withEnv W)) (φ1 : Nat) (g : Handle)
      (gs : Level),
      (cuts W K n y R ra t).Region ((guardC2 W K n).Outcome 0 y R ra t) (.grows o cvT caps σ1 x1 φ1 g gs)) :
    (guardC2 W K n).Meets 0 (Kraken.Labels.label! "infer_guard") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts W K n y R ra t).runs_label
    (fun
      | .entry => r_entry W K hk n y R ra t
      | .gres o cvT caps h => r_gres W K hk n y R ra t o cvT caps h
      | .gresend o cvT caps h v => r_gresend W K hk n y R ra t hz hH hL o cvT caps h v
      | .gformer o cvT caps r => r_gformer W K hk n y R ra t hz hnl hilp hfsl o cvT caps r
      | .grows o cvT caps σ1 x1 φ1 g gs => hgrows y R ra t o cvT caps σ1 x1 φ1 g gs
      | .gok o cvT caps σ1 x1 φ1 => r_gok W K hk n y R ra t o cvT caps σ1 x1 φ1)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hal, hargs, hacc⟩ hmem

end Machine

end ConLecheX86.F2.Prove.F7.Infer.Guard
