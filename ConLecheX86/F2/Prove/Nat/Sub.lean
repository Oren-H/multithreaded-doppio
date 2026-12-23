import ConLecheX86.Prove.Nat.Sub
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie

open Kraken.X64

open X86WP (XHost XInfixAt)
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs ConLecheX86.Prove.Nat.Sub

namespace ConLecheX86.F2.Prove.Nat.Sub

variable [XHost]

omit [XHost] in
theorem text_eq_f2 : ConLecheX86.Text.F2.fn.nat_sub = ConLecheX86.Text.Nat6.fn.nat_sub :=
  (ConLecheX86.F2.Tie.Checker5_nat_sub_f2.trans ConLecheX86.Compose.CutTieC3.Nat6_nat_sub_c3)

theorem nat_sub_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_sub k) :
    natSubC.Meets 0 (Kraken.Labels.label! "nat_sub") :=
  ConLecheX86.Prove.Nat.Sub.nat_sub_meets (text_eq_f2 ▸ hk)

end ConLecheX86.F2.Prove.Nat.Sub
