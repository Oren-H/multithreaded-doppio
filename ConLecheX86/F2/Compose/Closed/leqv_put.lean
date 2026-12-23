import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Kept.LeqvPut

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

variable [XHost]

theorem leqv_put_closed {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.leqv_put k) :
    ConLecheX86.Prove.Kept.leqvPutC.Meets 0 (Kraken.Labels.label! "leqv_put") :=
  ConLecheX86.F2.Prove.Kept.LeqvPut.leqv_put_meets_f2 hk

end ConLecheX86.F2.Compose.Closed
