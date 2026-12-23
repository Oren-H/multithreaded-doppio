import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared
import ConLecheX86.Prove.F11.BelowKeep.Arms
import ConLecheX86.Prove.F11.BelowKeep.ArmsAxioms
import ConLecheX86.Prove.F11.BelowKeep.Base
import ConLecheX86.Prove.F11.BelowKeep.Blk.InstallDeclKeep
import ConLecheX86.Prove.F11.BelowKeep.BlockDelta
import ConLecheX86.Prove.F11.BelowKeep.Bodies
import ConLecheX86.Prove.F11.BelowKeep.ClassLiveRun
import ConLecheX86.Prove.F11.BelowKeep.ClassWalk
import ConLecheX86.Prove.F11.BelowKeep.DK
import ConLecheX86.Prove.F11.BelowKeep.Defeq
import ConLecheX86.Prove.F11.BelowKeep.Drv.CheckBlockDeclKeep
import ConLecheX86.Prove.F11.BelowKeep.EnvDecOK
import ConLecheX86.Prove.F11.BelowKeep.IndRoute
import ConLecheX86.Prove.F11.BelowKeep.IndRoute2
import ConLecheX86.Prove.F11.BelowKeep.Infer
import ConLecheX86.Prove.F11.BelowKeep.Iota
import ConLecheX86.Prove.F11.BelowKeep.IotaRead
import ConLecheX86.Prove.F11.BelowKeep.Levels
import ConLecheX86.Prove.F11.BelowKeep.M3a
import ConLecheX86.Prove.F11.BelowKeep.M3aShared
import ConLecheX86.Prove.F11.BelowKeep.M3c
import ConLecheX86.Prove.F11.BelowKeep.NatPins.Tier
import ConLecheX86.Prove.F11.BelowKeep.NatPins.Walk
import ConLecheX86.Prove.F11.BelowKeep.NestAnch
import ConLecheX86.Prove.F11.BelowKeep.NestAnchRead
import ConLecheX86.Prove.F11.BelowKeep.NestLiveC
import ConLecheX86.Prove.F11.BelowKeep.NestLiveClosed
import ConLecheX86.Prove.F11.BelowKeep.NestLivePos
import ConLecheX86.Prove.F11.BelowKeep.NestWalk
import ConLecheX86.Prove.F11.BelowKeep.PosWalk
import ConLecheX86.Prove.F11.BelowKeep.PropPW
import ConLecheX86.Prove.F11.BelowKeep.QuotAt
import ConLecheX86.Prove.F11.BelowKeep.QuotAtJoin
import ConLecheX86.Prove.F11.BelowKeep.QuotAtWalk
import ConLecheX86.Prove.F11.BelowKeep.Replace
import ConLecheX86.Prove.F11.BelowKeep.Shared
import ConLecheX86.Prove.F11.BelowKeep.Tier
import ConLecheX86.Prove.F11.BelowKeep.WhnfCore

open Kraken.X64

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepNC
open ConLecheX86.Prove.F11.BelowKeep.ArmsKeep
open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.Blk.InstKeep
open ConLecheX86.Prove.F11.BelowKeep.IndRoute
open ConLecheX86.Prove.F11.BelowKeep.Bodies
open ConLecheX86.Prove.F11.BelowKeep.ClassLiveRun
open ConLecheX86.Prove.F11.BelowKeep.ClassWalk
open ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.Defeq
open ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeep
open ConLecheX86.Prove.F11.BelowKeep.TierLaw
open ConLecheX86.Prove.F11.BelowKeep.Infer
open ConLecheX86.Prove.F11.BelowKeep.Iota
open ConLecheX86.Prove.F11.BelowKeep.IotaRead
open ConLecheX86.Prove.F11.BelowKeep.Levels
open ConLecheX86.Prove.F11.BelowKeep.M3a
open ConLecheX86.Prove.F11.BelowKeep.M3aShared
open ConLecheX86.Prove.F11.BelowKeep.M3c
open ConLecheX86.Prove.F11.BelowKeep.NatPinsX
open ConLecheX86.Prove.F11.BelowKeep.NestAnch
open ConLecheX86.Prove.F11.BelowKeep.NestAnchRead
open ConLecheX86.Prove.F11.BelowKeep.NestLiveC
open ConLecheX86.Prove.F11.BelowKeep.NestWalk
open ConLecheX86.Prove.F11.BelowKeep.PosWalk
open ConLecheX86.Prove.F11.BelowKeep.PropPW
open ConLecheX86.Prove.F11.BelowKeep.QuotAtX
open ConLecheX86.Prove.F11.BelowKeep.PinnedX
open ConLecheX86.Prove.F11.BelowKeep.Replace
open ConLecheX86.Prove.F11.BelowKeep.Shared
open ConLecheX86.Prove.F11.BelowKeep.WhnfCore

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.Drv.DeclKeepShared

variable (T : TierI)

/-! ## The two leaves that had no `DKX` form -/

scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.IotaRead.dkr_paramLevels)

/-- **The block's walk context keeps them**: one `paramLevels` and a pure record. -/
theorem dkx_nestCtx (p : BlockShape) (fvsP : List Handle) :
    DKX (@BlockShape.nestCtx RState T.I p fvsP) := by
  letI : IndCtx RState := T.I
  unfold BlockShape.nestCtx
  dkY

scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestCtx)

/-- **The member-hole accumulator keeps them**, at every index and every accumulator. Induction on the name
list; the two `none` arms are `pure`, and the step is `instPisWith` then one `fvar` intern. -/
theorem dkx_nestHoles_go (ctx : NestCtx) :
    ∀ (ns : List Handle) (mm : Nat) (out : List Handle),
      DKX (@nestHoles.go RState T.I ctx mm ns out) := by
  letI : IndCtx RState := T.I
  intro ns
  induction ns with
  | nil =>
    intro mm out
    simp only [nestHoles.go]
    dkY
  | cons n ns ih =>
    intro mm out
    simp only [nestHoles.go]
    dkY

/-- **`nestHoles` keeps them**, with no hypothesis. -/
theorem dkx_nestHoles (ctx : NestCtx) : DKX (@nestHoles RState T.I ctx) := by
  letI : IndCtx RState := T.I
  unfold nestHoles
  exact dkx_nestHoles_go T ctx ctx.names 0 []

scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestHoles)

/-! ## The stage -/

/-- **`blockNestCtx` declares nothing**, with no hypothesis at all. This is `h_nctx` of
`Drv.DeclKeep.dkx_checkBlockPass`, in the shape it takes it. -/
theorem dkx_blockNestCtx (p : BlockShape) : DKX (@blockNestCtx RState T.I p) := by
  letI : IndCtx RState := T.I
  unfold blockNestCtx
  dkY

scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_blockNestCtx)

theorem block_nest_ctx_decl {p : BlockShape} {σ σ' : RState} {v : NestCtx × List Handle}
    (h : @blockNestCtx RState T.I p σ = .ok (v, σ')) : ExtTop σ.store σ'.store :=
  dkx_blockNestCtx T p σ v σ' h

end ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepNC
