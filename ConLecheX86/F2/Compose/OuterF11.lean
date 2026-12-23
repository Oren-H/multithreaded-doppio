import ConLecheX86.Compose.OuterKeep
import ConLecheX86.F2.Compose.OuterFront
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.OuterF11

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer CW)
open ConLecheX86.Prove.F11 (IbRoom IbRoomOK)
open ConLecheX86.F2.Compose.OuterAll (Laws theOuter)

namespace ConLecheX86.F2.Compose.OuterF11
open_if_ns ConLecheX86.Compose.OuterF11
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.OuterF11

variable [XHost]
variable {L2 : ConLecheX86.Model.Lim2}

/-- **What a step keeps of the part**: the base and the limit. -/
def grows (_σ : St L2) (o : ConLecheX86.Compose.OuterF11.IbG) (_σ' : St L2) (o' : ConLecheX86.Compose.OuterF11.IbG) : Prop :=
  o'.rb = o.rb ∧ o'.rl = o.rl

omit [XHost] in
theorem grows_refl (σ : St L2) (o : ConLecheX86.Compose.OuterF11.IbG) : grows σ o σ o := ⟨rfl, rfl⟩

omit [XHost] in
theorem grows_trans {a b c : St L2} {oa ob oc : ConLecheX86.Compose.OuterF11.IbG} (h1 : grows a oa b ob) (h2 : grows b ob c oc) :
    grows a oa c oc :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

end ConLecheX86.F2.Compose.OuterF11
