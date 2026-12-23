import ConLecheX86.Prove.F11.BelowKeep.Drv.BlockNestCtxDeclKeep
import ConLecheX86.F2.Flush.Below.IndRouteMk
import ConLecheX86.F2.Models.AliasBlk

open Kraken.X64

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepNCMk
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
open ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepNC

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.Drv.DeclKeepShared

variable (T : TierI)

local macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.IndRouteMk.dkr_paramLevelsMk)

theorem dkx_nestCtxMk (p : BlockShape) (fvsP : List Handle) :
    DKX (@BlockShape.nestCtxMk RState T.I p fvsP) := by
  letI : IndCtx RState := T.I
  unfold BlockShape.nestCtxMk
  dkY

local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestCtxMk)

theorem dkx_blockNestCtxMk (p : BlockShape) : DKX (@blockNestCtxMk RState T.I p) := by
  letI : IndCtx RState := T.I
  unfold blockNestCtxMk
  dkY

local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_blockNestCtxMk)

theorem block_nest_ctx_declMk {p : BlockShape} {σ σ' : RState} {v : NestCtx × List Handle}
    (h : @blockNestCtxMk RState T.I p σ = .ok (v, σ')) : ExtTop σ.store σ'.store :=
  dkx_blockNestCtxMk T p σ v σ' h

end ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepNCMk
