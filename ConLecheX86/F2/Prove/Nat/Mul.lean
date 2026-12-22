import ConLecheX86.Prove.Nat.Mul
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie

open X86WP (XHost XInfixAt)
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Prove.Nat ConLecheX86.Prove.Nat.Mul

namespace ConLecheX86.F2.Prove.Nat.Mul

variable [XHost]

omit [XHost] in
theorem text_eq_f2 : ConLecheX86.Text.F2.fn.nat_mul = ConLecheX86.Text.NatMul1.fn.nat_mul :=
  (ConLecheX86.F2.Tie.Checker5_nat_mul_f2.trans ConLecheX86.Compose.CutTieC3.NatMul1_nat_mul_c3)

theorem nat_mul_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_mul k) :
    natMulC.Meets 8 (Kraken.Labels.label! "nat_mul") :=
  ConLecheX86.Prove.Nat.Mul.nat_mul_meets (text_eq_f2 ▸ hk)

end ConLecheX86.F2.Prove.Nat.Mul
