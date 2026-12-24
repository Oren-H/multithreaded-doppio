import ConLecheX86.Prove.Nat.Shl
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.Nat.ShlText

open Kraken.X64

open X86WP (XHost XInfixAt)
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Prove.Nat ConLecheX86.Prove.Nat.Shl

namespace ConLecheX86.F2.Prove.Nat.Shl

variable [XHost]

omit [XHost] in
theorem text_eq_f2 : ConLecheX86.Text.F2.fn.nat_shl = ConLecheX86.Text.Nat4.fn.nat_shl :=
  (ConLecheX86.F2.Tie.Checker5_nat_shl_f2.trans ConLecheX86.Compose.CutTieC3.Nat4_nat_shl_c3)

theorem nat_shl_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_shl k) :
    natShlC.Meets 0 (Kraken.Labels.label! "nat_shl") :=
  ConLecheX86.Prove.Nat.Shl.nat_shl_meets (text_eq_f2 ▸ hk)

end ConLecheX86.F2.Prove.Nat.Shl
