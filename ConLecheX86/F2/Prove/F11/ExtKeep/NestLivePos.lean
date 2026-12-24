import ConLecheX86.Prove.F11.ExtKeep.NestLiveC
import ConLecheX86.F2.Prove.F11.ExtKeep.NestAnch
import ConLecheX86.F2.Prove.F11.NestState.CtorNfC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Keeps158
import ConLecheX86.F2.Prove.F11.ExtKeep.EnvDecOK
import ConLecheX86.Prove.F11.ExtKeep.PosWalk
import ConLecheX86.F2.Prove.F11.ExtKeep.PosWalk
import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.FSpec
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
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

open scoped ConLecheX86.Prove.F11.ExtKeep.DKA
open scoped ConLecheX86.Prove.F11.ExtKeep.Shared
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Shared
open scoped ConLecheX86.Prove.F11.ExtKeep.Replace
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Replace
open scoped ConLecheX86.Prove.F11.ExtKeep.NestWalk
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.NestWalk
open scoped ConLecheX86.Prove.F11.ExtKeep.PosWalk
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.PosWalk
open scoped ConLecheX86.Prove.F11.ExtKeep.NestAnch
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.NestAnch
namespace ConLecheX86.F2.Prove.F11.ExtKeep.NestLiveC
open_if_ns ConLecheX86.Prove.F11.ExtKeep.NestLiveC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.NestLiveC

open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep
open ConLecheX86.Prove.F11.ExtKeep.NestAnch
open ConLecheX86.F2.Prove.F11.ExtKeep.TierLaw (KeepsExtTop EnvDecOK)
open ConLecheX86.Prove.F11.ExtKeep.DKA
open ConLecheX86.Prove.F11.ExtKeep.Shared
open ConLecheX86.Prove.F11.ExtKeep.Replace
open ConLecheX86.Prove.F11.ExtKeep.NestWalk
open ConLecheX86.Prove.F11.ExtKeep.PosWalk

variable (T : TierI)

section Pos

variable (hRF : ∀ (ctx : NestCtx) (prog : List NestHole) (n : Nat) (e : Handle) (σ : RState) (r : Handle)
    (σ' : RState), (@replaceFVarsF2 RState T.I (.holeImg ctx prog n) e) σ = .ok (r, σ') → StOK σ.store →
    LiveE σ'.store r)

variable (hGC : ∀ (fe : EnvV) (nPc : Nat) (cs : List Handle) (out : List (CValH × Nat)) (σ : RState)
    (r : List (CValH × Nat)) (σ' : RState), (@nestGroupCtors RState T.I fe nPc cs out) σ = .ok (r, σ') →
    StOK σ.store → OvlDec σ.store fe → EnvDec σ.store fe → (∀ c ∈ out, Leaf.LiveNm σ.store c.1.name) →
    ∀ c ∈ r, Leaf.LiveNm σ'.store c.1.name)

variable (hT : KeepsExtTop T)

variable (hE : EnvDecOK T)

include hRF hGC hT in
/-- **`posTail` leaves the table anchored**: the root frame from the empty state, the uniformity check and the
constructors' sort check around it. -/
theorem ht_posTail (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (holes : List Handle)
    (p : BlockShape) :
    HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ AnchLs st ctx.lvls ∧
        ∀ cs ∈ p.memberCtors, ∀ c ∈ cs, Leaf.LiveNm st c.1.name)
      (@NestN.Nctx.posTail RState T.I mode fe ctx holes p) (fun v st => TblAnch st v.2) := by
  have hRt := NestAnch.ht_nestRoot T hRF hT mode fe ctx hGC holes p.memberCtors {} []
  have dU := PosWalk.dkx_nestUniform T (NestWalk.dkx_nestCanonCrest T) ctx
  have dR := PosWalk.dkx_nestRoot T (fun mode fe ctx root fuel prog hi us ds names holes cs ns outs =>
    NestWalk.dkx_nestCtors T hT mode fe ctx root fuel cs prog hi us ds names holes ns outs) mode fe ctx holes
  have dA := PosWalk.dkx_checkAbsCtorSortsAll T hT mode fe ctx
  unfold NestN.Nctx.posTail
  htY

end Pos

end ConLecheX86.F2.Prove.F11.ExtKeep.NestLiveC
