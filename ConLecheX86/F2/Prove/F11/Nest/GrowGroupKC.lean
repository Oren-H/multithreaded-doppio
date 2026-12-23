import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.Nest.EForm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest
open_if_ns ConLecheX86.Prove.F11.Nest
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

section KC

variable (T : TierI) [XHost]

/-- **`ib_nest_inst_type` keeping the env image**: `instTypeC` whose post also gives `x'.env = a.x.env`. -/
def instTypeKC (mode : ConLeche.CheckMode) (nd : Nat) : Contract (IArgs T IT) :=
  ibEC T (itSig nd) (fun x fe => @nestInstTypeF2 RState T.I mode fe x.ctx x.hi x.key) (fun _ => True)
    (fun a _ _ x' => x'.env = a.x.env)

/-- **`ib_nest_grow_group` keeping the env image**: `growGroupC` whose post also gives `x'.env = a.x.env`. -/
def growGroupKC (mode : ConLeche.CheckMode) (nd : Nat) : Contract (IArgs T GG) :=
  ibEC T (ggSig nd) (fun x fe =>
    @nestGrowGroupF2 RState T.I mode fe x.ctx x.hi x.key.lvls x.key.ds x.mates [(x.key.cname, x.cty0)])
    (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

end KC

end ConLecheX86.F2.Prove.F11.Nest
