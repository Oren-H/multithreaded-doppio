import ConLecheX86.Prove.Nat.Or
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie

open Kraken.X64

open X86WP (XHost XInfixAt)
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs ConLecheX86.Prove.Nat.Or

namespace ConLecheX86.F2.Prove.Nat.Or

variable [XHost]

omit [XHost] in
theorem text_eq_f2 : ConLecheX86.Text.F2.fn.nat_or = ConLecheX86.Text.Nat6.fn.nat_or :=
  (ConLecheX86.F2.Tie.Checker5_nat_or_f2.trans ConLecheX86.Compose.CutTieC3.Nat6_nat_or_c3)

theorem nat_or_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_or k) :
    natOrC.Meets 0 (Kraken.Labels.label! "nat_or") :=
  ConLecheX86.Prove.Nat.Or.nat_or_meets (text_eq_f2 ▸ hk)

end ConLecheX86.F2.Prove.Nat.Or
