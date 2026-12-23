import ConLecheX86.Prove.Nat.Shr
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie

open Kraken.X64

open X86WP (XHost XInfixAt)
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Prove.Nat ConLecheX86.Prove.Nat.Shr

namespace ConLecheX86.F2.Prove.Nat.Shr

variable [XHost]

omit [XHost] in
theorem text_eq_f2 : ConLecheX86.Text.F2.fn.nat_shr = ConLecheX86.Text.Nat4.fn.nat_shr :=
  (ConLecheX86.F2.Tie.Checker5_nat_shr_f2.trans ConLecheX86.Compose.CutTieC3.Nat4_nat_shr_c3)

theorem nat_shr_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_shr k) :
    natShrC.Meets 0 (Kraken.Labels.label! "nat_shr") :=
  ConLecheX86.Prove.Nat.Shr.nat_shr_meets (text_eq_f2 ▸ hk)

end ConLecheX86.F2.Prove.Nat.Shr
