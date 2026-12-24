import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.F9.LpsHasText

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.LpsHas

theorem code_f2 : ConLecheX86.Text.F2.fn.lps_has = ConLecheX86.Text.Lps.fn.lps_has :=
  ConLecheX86.F2.Tie.Checker5_lps_has_f2.trans ConLecheX86.Compose.CutTieC3.Lps_lps_has_c3

variable [XHost]

theorem lps_has_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.lps_has k) :
    ConLecheX86.Prove.F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has") :=
  ConLecheX86.Prove.F9.LpsHas.lps_has_meets (code_f2 ▸ hk)

end ConLecheX86.F2.Prove.F9.LpsHas
