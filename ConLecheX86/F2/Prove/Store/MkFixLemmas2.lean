import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.Store.GenMk2Base
import ConLecheX86.F2.Prove.Store.GenFix0Proof2

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenMk
open_if_ns ConLecheX86.Prove.Store.GenMk ConLecheX86.Prove.Store ConLecheX86.Prove

set_option linter.unusedSectionVars false

variable [XHost]

omit [XHost] in
/-- The tag byte of a unit equals the constant `n`. -/
theorem tag_unit_eqC {u : BitVec 32} {n : Nat} (h : BitVec.setWidth 8 u = BitVec.ofNat 8 n) (hn : n < 256) :
    u.toNat % 256 = n := by
  have e := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow] at e
  omega

omit [XHost] in
/-- The tag byte of a unit differs from the constant `n`. -/
theorem tag_unit_neC {u : BitVec 32} {n : Nat} (h : (BitVec.setWidth 8 u == BitVec.ofNat 8 n) = false)
    (hn : n < 256) : u.toNat % 256 ≠ n := by
  intro he
  have e : BitVec.setWidth 8 u = BitVec.ofNat 8 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
    omega
  rw [e] at h
  simp at h

omit [XHost] in
/-- A unit that is 0 never matches a constant tag that is not 0. -/
theorem tag_unit_zero_neC {u : BitVec 32} {n : Nat} (hu : u = 0#32) (hn0 : n ≠ 0) (hn : n < 256) :
    (BitVec.setWidth 8 u == BitVec.ofNat 8 n) = false := by
  cases h : (BitVec.setWidth 8 u == BitVec.ofNat 8 n)
  · rfl
  · exfalso
    have e := tag_unit_eqC (beq_iff_eq.mp h) hn
    rw [hu] at e
    exact hn0 (by simpa using e.symm)

omit [XHost] in
/-- The high half of word 1 `pack f a` is `a`. -/
theorem pack_shr32 {f a : Nat} (hf : f < 2 ^ 32) (ha : a < 2 ^ 32) : (pack f a >>> 32).toNat = a := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold pack
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.add_mul_div_right _ _ (Nat.two_pow_pos 32),
    Nat.div_eq_of_lt hf, Nat.zero_add]

/-- The hash word of a fixed node whose tag is the constant `n` and whose word 3 is 0: `st_gen_fix0`'s, with the
header's low byte read as `n`. -/
theorem h64_c {v : Node} {n : Nat} (hvar : genVar v = false) (htag : tagOf v = n) (hn : n < 256)
    (hw3 : genW3 v = 0#64) :
    (genW1 v ^^^ BitVec.ofNat 64 n) * 11400714819323198485#64 = genH64 v := by
  have hf : ConLecheX86.Prove.Store.fld (BitVec.ofNat 64 n) 0 8 = tagOf v := by
    rw [htag]; unfold ConLecheX86.Prove.Store.fld; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  have h := ConLecheX86.F2.Prove.Store.GenFix0.h64_ok0 (rsi := genW1 v) hvar hf rfl hw3
  have e : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 64 n))) = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
    omega
  rwa [e] at h

/-- An outcome of `st_gen_fix0`'s find, run inside a maker entered at `t`, is the maker's outcome, when
`st_gen_fix0`'s post gives the maker's post and the maker's ends are `MakerEnds`. -/
theorem fix0_out {A : Type} {C : Contract A} {y : A} {xf : ConLecheX86.F2.Prove.Store.GenFix.Args} {R : SepProp}
    {ra : Int64} {t : MachineData} {r : MachineState}
    (hpost : ∀ u, ConLecheX86.F2.Prove.Store.GenFix.genFixC.post xf t.noMem u ∗ emp ⊢ C.post y t.noMem u)
    (hres : ∀ u, C.res y t.noMem u)
    (hends : ∀ a u, MakerEnds t.noMem a u → C.ends y t.noMem a u)
    (h : ConLecheX86.F2.Prove.Store.GenFix0.genFix0C.Outcome 0 xf R ra t r) : C.Outcome 0 y R ra t r :=
  tail (F := emp) (xf := xf) (s := t) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hpost hres hends
    (by rw [emp_sepConj]; exact h)

end ConLecheX86.F2.Prove.Store.GenMk
