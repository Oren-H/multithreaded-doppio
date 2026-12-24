import ConLecheX86.F2.Prove.F11.G4.P4BlockSpec
import ConLecheX86.F2.Prove.F11.Nest.EFormX
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P4BlockSpecX

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P4
open_if_ns ConLecheX86.Prove.F11.G4.P4
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P4

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Dread (readOut)

variable [XHost] (T : TierI)

/-- **The room's new bytes at the return, with the image tied to the exit**: `cbcOutE` at the exit image's
`L.img x'.env`, i.e. `cbcOut x v s rt rt'` whose bound image is the exit image's. -/
def cbcXOut (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (x : CbA) (v : ClassRead × List TargetMajor) (s : MachineData)
    (rt rt' : BitVec 64) (x' : KImg T.V) : SepProp :=
  ConLecheX86.Prove.F11.G4.P4.cbcOutE (L.img x'.env) x v s rt rt'

def cbcXC (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) : Contract (IArgs T CbA) :=
  ibXEC T (cbcSig nd) (cbcXOut T L) (fun x fe => @checkBlockClassesF2 RState T.I x.mode fe x.p x.params)
    (fun a => L.img a.x.env = a.a.E ∧ RbPos T a ∧ NoneOpen T a) (fun _ _ _ _ => True)

end ConLecheX86.F2.Prove.F11.G4.P4
