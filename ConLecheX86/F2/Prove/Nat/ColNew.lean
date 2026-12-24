import ConLecheX86.Prove.Nat.Mul

open Kraken.X64

open X86WP
open ConLecheX86.Prove.Nat.Mul

namespace ConLecheX86.F2.Prove.Nat.Col

/-- The out word of a column: `k + (b[j] * a[i] + w)` (mod `2^64`). -/
theorem col_lo' (bj ai k w : BitVec 64) :
    k + (bj * ai + w) = BitVec.ofNat 64 (bj.toNat * ai.toNat + k.toNat + w.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The carry word of a column: the high word of the product and the two carries. -/
theorem col_hi' (bj ai k w : BitVec 64) :
    BitVec.ofInt 64 ((bj.unsigned * ai.unsigned) >>> 64) +
        BitVec.ofNat 64 (decide (18446744073709551616 ≤ (bj * ai).toNat + w.toNat)).toNat +
      BitVec.ofNat 64 (decide (18446744073709551616 ≤ k.toNat + (bj * ai + w).toNat)).toNat =
    BitVec.ofNat 64 ((bj.toNat * ai.toNat + k.toNat + w.toNat) / 2 ^ 64) := by
  rw [X86WP.mul_hi_eq]
  have hx := bj.isLt; have hy := ai.isLt; have hk := k.isLt; have hw := w.isLt
  have hP : bj.toNat * ai.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (2 ^ 64 - 1) * (2 ^ 64 - 1) = 2 ^ 128 - 2 ^ 65 + 1 := by decide
  rw [h2] at hP
  have hm : (bj * ai).toNat = bj.toNat * ai.toNat % 2 ^ 64 := BitVec.toNat_mul bj ai
  have hwa : (bj * ai + w).toNat = (bj.toNat * ai.toNat % 2 ^ 64 + w.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_add, hm]
  rw [hm, hwa]
  generalize bj.toNat * ai.toNat = P at *
  apply BitVec.eq_of_toNat_eq
  have hdm := Nat.div_add_mod P (2 ^ 64)
  by_cases c1 : 18446744073709551616 ≤ P % 2 ^ 64 + w.toNat <;>
  by_cases c2 : 18446744073709551616 ≤ k.toNat + (P % 2 ^ 64 + w.toNat) % 2 ^ 64 <;>
  simp only [c1, c2, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false, BitVec.toNat_add,
    BitVec.toNat_ofNat] <;>
  omega

end ConLecheX86.F2.Prove.Nat.Col
