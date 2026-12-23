import ConLecheX86.Prove.Nat.Xor
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie

open Kraken.X64

open X86WP (XHost XInfixAt)
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs ConLecheX86.Prove.Nat.Xor

namespace ConLecheX86.F2.Prove.Nat.Xor

variable [XHost]

omit [XHost] in
theorem text_eq_f2 : ConLecheX86.Text.F2.fn.nat_xor = ConLecheX86.Text.Nat6.fn.nat_xor :=
  (ConLecheX86.F2.Tie.Checker5_nat_xor_f2.trans ConLecheX86.Compose.CutTieC3.Nat6_nat_xor_c3)

theorem nat_xor_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_xor k) :
    natXorC.Meets 0 (Kraken.Labels.label! "nat_xor") :=
  ConLecheX86.Prove.Nat.Xor.nat_xor_meets (text_eq_f2 ▸ hk)

end ConLecheX86.F2.Prove.Nat.Xor
