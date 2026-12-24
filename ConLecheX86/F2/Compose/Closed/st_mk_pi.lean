import ConLecheX86Text.Version29
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

variable [XHost]

theorem st_mk_pi_closed {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.st_mk_pi k) :
    ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi") :=
  ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets hk

end ConLecheX86.F2.Compose.Closed
