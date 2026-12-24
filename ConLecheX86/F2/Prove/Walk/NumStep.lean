import ConLecheX86.F2.Prove.Walk.WnC

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk.Wn

/-- The number's word stepped: no carry. -/
theorem numW_up {N : Nat} (h : N + 1 < 2 ^ 16) : numW N + 65536#32 = numW (N + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, numW_toNat (by lia), numW_toNat h]
  simp only [BitVec.toNat_ofNat]
  lia

/-- The number's word stepped from the last number: 0. -/
theorem numW_over {N : Nat} (h1 : N < 2 ^ 16) (h : ¬ N + 1 < 2 ^ 16) : numW N + 65536#32 = numW 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, numW_toNat h1, numW_toNat (by decide)]
  simp only [BitVec.toNat_ofNat]
  lia

end ConLecheX86.F2.Prove.Walk.Wn
