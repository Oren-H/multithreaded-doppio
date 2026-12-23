import ConLecheX86.M4a.Exit
import ConLecheX86.M4a.WkBase
import ConLecheX86.Prove.F9.SorryLive
import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.F9.Uc

variable [X86WP.XHost]

/-- The exit label of a model exit. -/
def exitLab : Exit → Int64
  | .decline => Kraken.Labels.label! "cl_decline"
  | .reject => Kraken.Labels.label! "cl_reject"
  | .exhausted => Kraken.Labels.label! "cl_exhausted"

/-- **The class clause**: the end is a give-up (`cl_exhausted`), or the exit `o` of the model. -/
def ClassAt (o : Option Exit) (a : Int64) : Prop :=
  a = Kraken.Labels.label! "cl_exhausted" ∨ ∃ e, o = some e ∧ a = exitLab e

omit [X86WP.XHost] in
/-- The H slot `BI_N_SORRY_AX` (slot 24, `S + 8288`) is `sorryAx`'s name handle at the view. -/
def HSorry (hs : List (BitVec 32)) (wk : Wk) : Prop :=
  25 ≤ hs.length ∧ (hs.getD 24 0#32).toNat = wk.get .sorryAxName

end ConLecheX86.Prove.F9.Uc
