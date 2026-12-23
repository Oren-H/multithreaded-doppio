import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Kept.LeqvGet

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

variable [XHost]

theorem leqv_get_closed {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.leqv_get k) :
    ConLecheX86.Prove.Kept.leqvGetC.Meets 0 (Kraken.Labels.label! "leqv_get") :=
  ConLecheX86.F2.Prove.Kept.LeqvGet.leqv_get_meets_f2 hk

end ConLecheX86.F2.Compose.Closed
