import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Walk.Wrap

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

variable [XHost]

theorem walk_wrap_closed {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k) :
    ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap") :=
  ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_f2 hk

end ConLecheX86.F2.Compose.Closed
