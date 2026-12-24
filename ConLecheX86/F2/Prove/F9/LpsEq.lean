import ConLecheX86.Prove.F9.LpsEq
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.F9.LpsEqText

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.LpsEq

theorem code_f2 : ConLecheX86.Text.F2.fn.lps_eq = ConLecheX86.Text.Lps.fn.lps_eq :=
  ConLecheX86.F2.Tie.Checker5_lps_eq_f2.trans ConLecheX86.Compose.CutTieC3.Lps_lps_eq_c3

variable [XHost]

theorem lps_eq_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.lps_eq k) :
    ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq") :=
  ConLecheX86.Prove.F9.LpsEq.lps_eq_meets (code_f2 ▸ hk)

end ConLecheX86.F2.Prove.F9.LpsEq
