import ConLecheX86.Prove.Nat.Mul1Add
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.Nat.Mul1AddText

open Kraken.X64

open X86WP (XHost XInfixAt)
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs ConLecheX86.Prove.Nat.Mul1Add

namespace ConLecheX86.F2.Prove.Nat.Mul1Add

variable [XHost]

omit [XHost] in
theorem text_eq_f2 : ConLecheX86.Text.F2.fn.nat_mul1add = ConLecheX86.Text.Nat6.fn.nat_mul1add :=
  (ConLecheX86.F2.Tie.Checker5_nat_mul1add_f2.trans ConLecheX86.Compose.CutTieC3.Nat6_nat_mul1add_c3)

theorem nat_mul1add_inplace_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_mul1add k) :
    mulIPC.Meets 0 (Kraken.Labels.label! "nat_mul1add") :=
  ConLecheX86.Prove.Nat.Mul1Add.nat_mul1add_inplace_meets (text_eq_f2 ▸ hk)

end ConLecheX86.F2.Prove.Nat.Mul1Add
