import ConLecheX86.Prove.Nat.DivmodMath
import ConLecheX86.Prove.Nat.Mul

namespace ConLecheX86.F2.Prove.Nat.DivWords

open ConLecheX86.Prove.Nat ConLecheX86.Limbs

/-! ## The quotient of the top parts against the quotient -/

/-- The quotient of the top parts is never below the quotient. -/
theorem top_ge {N B P nt nl bt bl : Nat} (hN : N = nt * P + nl) (hB : B = bt * P + bl) (hnl : nl < P) (hbt : 0 < bt) :
    N / B ≤ nt / bt := by
  rw [Nat.le_div_iff_mul_le hbt]
  have h := Nat.div_mul_le_self N B
  generalize N / B = q at h ⊢
  have h1 : q * bt * P ≤ q * B := by rw [hB, Nat.mul_assoc]; exact Nat.mul_le_mul_left q (Nat.le_add_right _ _)
  have h2 : q * bt * P < (nt + 1) * P := by rw [Nat.succ_mul]; omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h2)

/-! ## Three words by two, with `divq` -/

/-! ## The digit's estimate: the top words of the window and of the divisor, shifted -/

end ConLecheX86.F2.Prove.Nat.DivWords
