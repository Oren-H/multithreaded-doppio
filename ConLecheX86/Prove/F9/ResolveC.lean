import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.M4b.Shim
import ConLecheX86.M4a.Names
import ConLecheX86.M4a.Walks
import ConLecheX86.Prove.F9.SorryLive

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F9.Resolve

/-- The ghost of `all_lparams_defined(rdi L, rsi e)`. -/
structure LpsArg where
  L : BitVec 64
  lps : List Handle
  e : Handle

/-- The ghost of a one-handle call (`consts_resolve(rdi e)`). -/
structure EArg where
  e : Handle

variable [XHost]

/-- The exit label of a stop class. -/
def stopLabel : Stop → Int64
  | .reject => Kraken.Labels.label! "cl_reject"
  | .decline => Kraken.Labels.label! "cl_decline"
  | .exhausted => Kraken.Labels.label! "cl_exhausted"

/-- The class `unres_class` leaves by: M4a's `unresolvedExitH` at the view's `sorryAx` name and string flag
(`.getD .exhausted`, as the model's `resolveAt`). -/
def unresClass (st : Store) (fe : EnvV) (h : Handle) : Stop :=
  (unresolvedExitH st (fe.wk.get .sorryAxName) (strLitH st fe fe.wk) h).getD .exhausted

end ConLecheX86.Prove.F9.Resolve
