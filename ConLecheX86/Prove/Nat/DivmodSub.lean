import ConLecheX86.Prove.Nat.DivmodCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Nat.Divmod

open ConLecheX86.Prove.Nat

variable [XHost]

/-! ## Helpers of the subtraction region (names `sub_*`) -/

omit [XHost] in
/-- The cell at `j` of a buffer whose first `j` words were replaced. -/
theorem sub_cell_getD (W o : List (BitVec 64)) {j : Nat} (hW : W.length = j) :
    (W ++ o.drop j).getD j 0#64 = o.getD j 0#64 := by
  subst hW; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

omit [XHost] in
/-- The count of `shlq %cl`: `t % 64`. -/
theorem sub_cnt (v : BitVec 64) : (BitVec.extractLsb' 0 8 v).toNat &&& 63 = v.toNat % 64 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, show (63 : Nat) = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)]

end ConLecheX86.Prove.Nat.Divmod
