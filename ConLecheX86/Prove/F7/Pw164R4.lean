import ConLecheX86.Prove.F7.Pw164Base
import ConLecheX86.Prove.Env.FindLemmas

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7.PropPw

namespace ConLecheX86.Prove.F7.Pw164

open ConLecheX86.Prove.F7

/-- A 32-bit value put into a register by a 32-bit write: its low half is itself. -/
theorem p4_sw32_64 (v : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 v) = v := by
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp only [BitVec.toNat_setWidth]
  omega

/-- Tag 7 is `forallE`. -/
theorem p4_tag_pi_iff (v : NodeE) : tagOf (.e v) = 7 ↔ ∃ ty b, v = .forallE ty b := by
  cases v <;> simp [tagOf]

/-- Tag 3 is `sort`. -/
theorem p4_tag_sort_iff (v : NodeE) : tagOf (.e v) = 3 ↔ ∃ u, v = .sort u := by
  cases v <;> simp [tagOf]

/-- Tag 1 is `bvar`. -/
theorem p4_tag_bvar_iff (v : NodeE) : tagOf (.e v) = 1 ↔ ∃ i, v = .bvar i := by
  cases v <;> simp [tagOf]

/-- Tag 2 is `fvar`. -/
theorem p4_tag_fvar_iff (v : NodeE) : tagOf (.e v) = 2 ↔ ∃ i ty, v = .fvar i ty := by
  cases v <;> simp [tagOf]

/-- Tag 4 is `const`. -/
theorem p4_tag_const_iff (v : NodeE) : tagOf (.e v) = 4 ↔ ∃ I us, v = .const I us := by
  cases v <;> simp [tagOf]

/-- A node whose view is known is live. -/
theorem p4_live {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) : LiveE st h := by
  show (st.viewE? h).isSome = true
  rw [hv]; rfl

/-- `Store.WF.fits` at any node of the store (`p4_fits`'s shape for `node?`). -/
theorem p4_fits_node {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v) :
    v.fits = true := by
  obtain ⟨ent, he, hn⟩ := node?_eq_some hv
  have h2 := hwf.fits h ent he
  rwa [hn] at h2

variable [XHost] (W : KView)

omit [XHost] in
/-- The fuel of a cut is a 64-bit number. -/
theorem p4_fuel64 {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ fuelTop) : a < 2 ^ 64 := by
  unfold fuelTop at h2; omega

/-- Three stack words peeled off the top of the area below `r`, **at the folded offsets** (`r - 16#64`, not
`r - 8#64 - 8#64`): the stepper folds a chain of `pushq`s to one offset and `xsep` does not fold, so a cell
written at `r - 16#64` is unpickable from a region named `r - 8#64 - 8#64`. -/
theorem p4_peel24 {lo r : BitVec 64} (h : lo.toNat + 24 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat)
      = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗
        memRegion lo ((r - 24#64).toNat - lo.toNat) := by
  have hb := r.isLt
  have e1 : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e2 : (r - 16#64).toNat = r.toNat - 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e3 : (r - 24#64).toNat = r.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have f2 : r - 8#64 - 8#64 = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [rsp_sub8_toNat (r - 8#64) (by omega), e1, e2]; omega
  have f3 : r - 16#64 - 8#64 = r - 24#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [rsp_sub8_toNat (r - 16#64) (by omega), e2, e3]; omega
  rw [memRegion_split_below (n := 8) (show lo.toNat + 8 ≤ r.toNat by omega),
    show r.toNat - 8 - lo.toNat = (r - 8#64).toNat - lo.toNat by rw [e1],
    memRegion_split_below (n := 8) (show lo.toNat + 8 ≤ (r - 8#64).toNat by omega), f2,
    show (r - 8#64).toNat - 8 - lo.toNat = (r - 16#64).toNat - lo.toNat by rw [e1, e2]; omega,
    memRegion_split_below (n := 8) (show lo.toNat + 8 ≤ (r - 16#64).toNat by omega), f3,
    show (r - 16#64).toNat - 8 - lo.toNat = (r - 24#64).toNat - lo.toNat by rw [e2, e3]; omega]

theorem p4_push3 {lo r : BitVec 64} (harea : StackArea lo r) (hneed : lo.toNat + 256 ≤ r.toNat)
    (hal : r.toNat % 16 = 8) :
    (r - 8#64).toNat = r.toNat - 8 ∧ (r - 16#64).toNat = r.toNat - 16 ∧
      (r - 24#64).toNat = r.toNat - 24 ∧ (r - 32#64).toNat = r.toNat - 32 ∧
      StackAt 8 r ∧ StackAt 16 r ∧ StackAt 24 r ∧
      StackArea lo (r - 24#64 - 8#64) ∧ StackArea lo (r - 32#64) ∧
      lo.toNat + 24 ≤ r.toNat ∧ lo.toNat + 8 ≤ (r - 24#64).toNat ∧
      (r - 24#64).toNat % 16 = 0 := by
  have hb := r.isLt
  have e1 : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e2 : (r - 16#64).toNat = r.toNat - 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e3 : (r - 24#64).toNat = r.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e4 : (r - 32#64).toNat = r.toNat - 32 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hb32 : StackArea lo (r - BitVec.ofNat 64 32) := harea.below (n := 32) (by omega)
  have f4 : r - 24#64 - 8#64 = r - 32#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [rsp_sub8_toNat (r - 24#64) (by omega), e3, e4]; omega
  have hb32' : StackArea lo (r - 32#64) := by
    have e : r - BitVec.ofNat 64 32 = r - 32#64 := rfl
    rwa [e] at hb32
  exact ⟨e1, e2, e3, e4, harea.guard (by omega), harea.guard (by omega), harea.guard (by omega),
    f4 ▸ hb32', hb32', by omega, by omega, by omega⟩

omit [XHost] in
/-- A field of a word is below `2 ^ n`. -/
theorem p4_fld_lt (v : BitVec 64) (k n : Nat) : _root_.ConLecheX86.Prove.Store.fld v k n < 2 ^ n :=
  Nat.mod_lt _ (Nat.two_pow_pos n)

omit [XHost] in
/-- A 64-bit register whose number is known, in literal form. -/
theorem p4_bvOfToNat {r : BitVec 64} {c : Nat} (hr : r.toNat = c) : r = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← hr, Nat.mod_eq_of_lt r.isLt]

omit [XHost] in
theorem p4_toNatOfNat {c : Nat} (hc : c < 2 ^ 64) : (BitVec.ofNat 64 c).toNat = c := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

omit [XHost] in
theorem p4_ofNatNe {n v c : Nat} (h : (BitVec.ofNat n v == BitVec.ofNat n c) = false) (hv : v < 2 ^ n)
    (hc : c < 2 ^ n) : v ≠ c := by
  intro he; subst he; simp at h

omit [XHost] in
theorem p4_ofNatEq {n v c : Nat} (h : BitVec.ofNat n v = BitVec.ofNat n c) (hv : v < 2 ^ n)
    (hc : c < 2 ^ n) : v = c := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hc] at this
  exact this

omit [XHost] in
theorem p4_swFld (v : BitVec 64) (k n : Nat) : (v >>> k).setWidth n = BitVec.ofNat n (fld v k n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    _root_.ConLecheX86.Prove.Store.fld, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_mod]

omit [XHost] in
theorem p4_rdFld {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {o j b c : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hr : r = a + BitVec.ofNat 64 (8 * o)) (hc : c = 8 * j + b)
    (hin : b + w.bytes ≤ 8) (hj : o + j < ws.length) :
    MemRd (Satisfies P) (r + BitVec.ofNat 64 c) w
      (BitVec.ofNat w.bits (fld (ws.getD (o + j) 0#64) (8 * b) w.bits)) := by
  have hm := MemRd.of_words64_word (j := o + j) (o := b) h hin hj
  rw [p4_swFld] at hm
  have e : a + BitVec.ofNat 64 (8 * (o + j)) + BitVec.ofNat 64 b = r + BitVec.ofNat 64 c := by
    rw [hr, hc, Nat.mul_add, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_assoc]
  rwa [e] at hm

/-- The access check of such a load. -/
theorem p4_rdokFld {a r : BitVec 64} {N o c n : Nat} (hw : WrOK a N) (hr : r = a + BitVec.ofNat 64 (8 * o))
    (hb : 8 * o + c + n ≤ N) (hN : N ≤ 2 ^ 64) : RdOK (r + BitVec.ofNat 64 c) n := by
  refine RdOK.within_wr hw ?_
  have e : r + BitVec.ofNat 64 c - a = BitVec.ofNat 64 (8 * o + c) := by
    rw [hr, BitVec.ofNat_add]; bv_omega
  rw [e, BitVec.toNat_ofNat]
  have := Nat.mod_le (8 * o + c) (2 ^ 64)
  omega

omit [XHost] in
theorem p4_anyHere {X B : SepProp} : X ∗ B ⊢ X ∗ anyHeap := sepConj_mono_right (entails_anyHeap _)

omit [XHost] in
theorem p4_anySkip {A B X : SepProp} (h : B ⊢ X ∗ anyHeap) : A ∗ B ⊢ X ∗ anyHeap := by
  refine SepProp.entails_trans (sepConj_mono_right h) ?_
  rw [← sepConj_assoc, sepConj_comm A X, sepConj_assoc]
  exact p4_anyHere

omit [XHost] in
theorem p4_anyLast {X : SepProp} : X ⊢ X ∗ anyHeap := by
  have h := sepConj_mono_right (P := X) (entails_anyHeap emp)
  rwa [sepConj_emp] at h

omit [XHost] in
theorem p4_anyChain {P Q A : SepProp} (h1 : P ⊢ Q ∗ anyHeap) (h2 : Q ⊢ A ∗ anyHeap) : P ⊢ A ∗ anyHeap := by
  refine SepProp.entails_trans h1 (SepProp.entails_trans (sepConj_mono_left h2) ?_)
  rw [sepConj_assoc]
  exact p4_anyHere

omit [XHost] in
theorem p4_rdFld0 {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {o : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hr : r = a + BitVec.ofNat 64 (8 * o)) (hj : o < ws.length)
    (hw : w.bytes ≤ 8) :
    MemRd (Satisfies P) r w (BitVec.ofNat w.bits (fld (ws.getD o 0#64) 0 w.bits)) := by
  have hm := p4_rdFld (j := 0) (b := 0) (c := 0) (w := w) h hr rfl (by omega) (by omega)
  simp only [BitVec.add_zero, Nat.add_zero, Nat.mul_zero] at hm
  exact hm

/-- The access check of such a load. -/
theorem p4_rdokFld0 {a r : BitVec 64} {N o n : Nat} (hw : WrOK a N)
    (hr : r = a + BitVec.ofNat 64 (8 * o)) (hb : 8 * o + n ≤ N) (hN : N ≤ 2 ^ 64) : RdOK r n := by
  have := p4_rdokFld (c := 0) hw hr (by omega) hN
  simpa using this

/-- A word list inside the environment's cells, out of an assertion that holds them. -/
theorem p4_envWordsE {P F A : SepProp} {S : BitVec 64} {e : EnvImg} (hP : P ⊢ EnvCells S e ∗ F)
    (hE : EnvCells S e ⊢ A ∗ anyHeap) : P ⊢ A ∗ anyHeap :=
  p4_anyChain (SepProp.entails_trans hP p4_anyHere) hE

omit [XHost] in
/-- A 32-bit literal written to a 32-bit register, read back as 64 bits. -/
theorem p4_zxOfNat32 {v : Nat} (hv : v < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat = v := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (by omega)]

/-- A load the proof states itself, handed to the stepper as an assumption. -/
theorem p4_wpSRd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : MemRd (Satisfies P) a w v)
    (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

set_option maxHeartbeats 4000000

end ConLecheX86.Prove.F7.Pw164
