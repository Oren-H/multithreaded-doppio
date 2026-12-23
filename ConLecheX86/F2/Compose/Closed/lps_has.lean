import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F9.LpsHas

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

variable [XHost]

theorem lps_has_closed {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.lps_has k) :
    ConLecheX86.Prove.F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has") :=
  ConLecheX86.F2.Prove.F9.LpsHas.lps_has_meets_f2 hk

end ConLecheX86.F2.Compose.Closed
