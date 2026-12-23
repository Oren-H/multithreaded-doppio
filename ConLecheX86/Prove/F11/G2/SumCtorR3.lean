import ConLecheX86.Prove.F11.G2.SumCtorCuts
import X86WP.Heap.Words

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G2.SumCtor

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section R3

variable [XHost] (T : TierI)

omit [XHost] in
/-- The sixteenth factor of a right-nested chain replaced (the chunks `ROCells` of a loop head's memory). -/
theorem r_doms_at16 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 X Y Z : SepProp} (h : X ⊢ Y) :
    A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ A12 ∗ A13 ∗ A14 ∗ A15 ∗ X ∗ Z ⊢
      A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ A12 ∗ A13 ∗ A14 ∗ A15 ∗ Y ∗ Z := by
  iterate 15 apply sepConj_mono_right
  exact sepConj_mono_left h

omit [XHost] in
/-- A give-up's memory: the 25 parts of a loop head's memory (after the call) dropped into `anyHeap`. -/
theorem r_doms_drop {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 A21 A22 A23 A24 A25
    R : SepProp} {m : DataMem}
    (hm : m ⊨ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ A12 ∗ A13 ∗ A14 ∗ A15 ∗ A16 ∗ A17 ∗ A18 ∗
      A19 ∗ A20 ∗ A21 ∗ A22 ∗ A23 ∗ A24 ∗ A25 ∗ R) : m ⊨ anyHeap ∗ R := by
  iterate 24 apply any_absorb
  exact any_frame hm

omit [XHost] in
/-- The high half of a packed word of two handles below `2^32`, zero-extended: the second. -/
theorem r_doms_hi {i ty : Nat} (hi : i < 2 ^ 32) (ht : ty < 2 ^ 32) :
    (BitVec.setWidth 64 ((pack i ty).extractLsb' 32 32)).toNat = ty := by
  unfold pack
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
  have h1 : i + ty * 2 ^ 32 < 2 ^ 64 := by
    have : ty * 2 ^ 32 ≤ (2 ^ 32 - 1) * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [Nat.mod_eq_of_lt h1, Nat.shiftRight_eq_div_pow]
  have h2 : (i + ty * 2 ^ 32) / 2 ^ 32 = ty := by
    rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hi, Nat.zero_add]
  rw [h2, Nat.mod_eq_of_lt ht]
  exact Nat.mod_eq_of_lt (Nat.lt_trans ht (by decide))

end R3

end ConLecheX86.Prove.F11.G2.SumCtor
