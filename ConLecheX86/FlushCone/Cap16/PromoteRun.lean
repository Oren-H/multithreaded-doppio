import ConLecheX86.FlushCone.Cap16.PromoteArea
import ConLecheX86Text.Checker3C16
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Env.Step
import ConLecheX86.FlushCone.Cap16.PromoteLeafHelp

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F5c (StackCells StackFit)

namespace ConLecheX86.Prove.Cap16.Run

open ConLecheX86.Prove.Cap16

/-- `xnormt` and the hypothesis, or the hypothesis as it is. -/
macro "w128xn " h:term : tactic => `(tactic| first | (xnormt; exact $h) | exact $h)

/-! ## The model side of a run -/

/-! ## Memory -/

variable [XHost]

end ConLecheX86.Prove.Cap16.Run
