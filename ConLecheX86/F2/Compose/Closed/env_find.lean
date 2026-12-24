import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Env.EnvFindText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

variable [XHost]

theorem env_find_closed {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_find k) :
    ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") :=
  ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hk

end ConLecheX86.F2.Compose.Closed
