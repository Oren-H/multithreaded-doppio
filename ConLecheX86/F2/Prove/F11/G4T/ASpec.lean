import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.Prove.F11.G4T.LocOf
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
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
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.ASpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsAgree

open_if_ns ConLecheX86.F2.Prove.F11

variable (T : TierI)

/-! ## The CX context -/

/-! ## `ib_class_fields_agree` -/

/-- **THE CONTRACT OF `ib_class_fields_agree`** (stack `nd`): `classFieldsAgree mode fe p formerTys ms fvs es 0
kinds` at the tier's context and the call's view `fe`. -/
def fieldsAgreeC [XHost] (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4T.FieldsAgree.Cx) :=
  ibC T (ConLecheX86.Prove.F11.G4T.FieldsAgree.faSig nd) (fun x fe => @classFieldsAgreeF2 RState T.I x.mode fe x.p x.formerTys x.ms x.fvs x.es 0 x.kinds)

/-! ## `ib_class_nodes_agree` -/

end ConLecheX86.F2.Prove.F11.G4T.FieldsAgree

namespace ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.ClassesCtors

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits payloadCellsRO)

variable (T : TierI)

/-! ## The room's new bytes: owned records and any bytes between -/

/-! ## The arguments -/

def classesCtorsC [XHost] (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4T.ClassesCtors.Cc) :=
  ibEC T (ConLecheX86.Prove.F11.G4T.ClassesCtors.ccSig nd) (fun x fe => @classesCtorsF2 RState T.I x.mode fe x.p x.formerTys x.rd x.ms 0 x.ms)
    (fun a => L.img a.x.env = a.a.E) (fun a _ _ x' => x'.env = a.x.env)

end ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
