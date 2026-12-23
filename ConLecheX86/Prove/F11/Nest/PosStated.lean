import ConLecheX86.Prove.F11.NestC
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F11.NestOccForms
import ConLecheX86.Prove.F11.NestN.Forms
import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.Nest.PosFileCode
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F0.Exits

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Nest.Pos

open ConLecheX86.Prove.F11.Nest

variable [XHost] (T : TierI)

/-- **A contract of an F11 function with the ghost's model fuel bounded by `f`**: the same contract, one
conjunct more in `args`; `fu` reads the fuel out of the function's own ghost. -/
def atFuel {α : Type} (C : Contract (IArgs T α)) (fu : α → Nat) (f : Nat) : Contract (IArgs T α) :=
  { C with args := fun a t => C.args a t ∧ fu a.a ≤ f }

/-- **`npC T nd` at fuel at most `f`** (`ib_nest_pos`). -/
abbrev npCf (nd f : Nat) : Contract (IArgs T NPA) := atFuel T (npC T nd) NPA.fuel f

end ConLecheX86.Prove.F11.Nest.Pos
