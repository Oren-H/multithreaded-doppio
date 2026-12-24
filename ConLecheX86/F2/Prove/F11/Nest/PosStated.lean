import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.NestOccC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.Prove.F0.Exits
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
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
import Kraken.X64.Parser
import X86WP.Core
import AsmRead
import ConLecheX86.Prove.F11.LeafForm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Nest.Pos
open_if_ns ConLecheX86.Prove.F11.Nest.Pos
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Pos

open_if_ns ConLecheX86.F2.Prove.F11.Nest

variable [XHost] (T : TierI)

/-- **A contract of an F11 function with the ghost's model fuel bounded by `f`**: the same contract, one
conjunct more in `args`; `fu` reads the fuel out of the function's own ghost. -/
def atFuel {α : Type} (C : Contract (IArgs T α)) (fu : α → Nat) (f : Nat) : Contract (IArgs T α) :=
  { C with args := fun a t => C.args a t ∧ fu a.a ≤ f }

/-- **`npC T nd` at fuel at most `f`** (`ib_nest_pos`). -/
abbrev npCf (nd f : Nat) : Contract (IArgs T NPA) := atFuel T (npC T nd) NPA.fuel f

/-- **`ncC T nd` at fuel at most `f`** (`ib_nest_cont`). -/
abbrev ncCf (nd f : Nat) : Contract (IArgs T NCA) := atFuel T (ncC T nd) NCA.fuel f

def abs1IK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F7.HD) :=
  rmC T.V { regs := ConLecheX86.Prove.F7.HD.regs0, res := ConLecheX86.Prove.F7.resH, need := nd }
    (fun x _ _ => @abstract1FastF2 RState T.I coreWalkFuel x.i x.d 0) fuelTop

end ConLecheX86.F2.Prove.F11.Nest.Pos
