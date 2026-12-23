import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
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
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P4Expect

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P4
open_if_ns ConLecheX86.Prove.F11.G4.P4
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P4

open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

/-- **`ib_target_major_of`, as P4 expects it**: `majorOfC T L nd` with the exit fact that the environment is
kept and the room bound of `outE`. -/
noncomputable def majorOfCE (nd : Nat) : Contract (IArgs T G4T.IbTargetMajorOf.Args) :=
  ibEC T (ConLecheX86.Prove.F11.G4.P4.sigE nd) (ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.model T) (fun a => L.img a.x.env = a.a.E)
    (fun a _ _ x2 => x2.env = a.x.env)

end ConLecheX86.F2.Prove.F11.G4.P4
