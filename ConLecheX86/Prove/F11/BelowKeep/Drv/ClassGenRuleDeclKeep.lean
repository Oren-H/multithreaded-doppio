import ConLecheX86.Prove.F11.Drv.ClassRecsRulesDeclKeep
import ConLecheX86.Prove.F11.Blk.ReadBlockDecl
import ConLecheX86.Prove.F11.Drv.OpenPisDeclKeep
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
import ConLecheX86.Prove.F11.BelowKeep.Drv.ClassRecsRulesDeclKeep

open Kraken.X64

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepPB

namespace ConLecheX86.Prove.F11.BelowKeep.Drv.ClassGenRuleDeclKeep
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

variable (T : TierI)

/-! ## `closeLams`: the λ-telescope, closed -/

/-- **`closeLamsGo` keeps the words**: one `abstractRangeFast` and one `.lam` intern per binder. -/
theorem dkx_closeLamsGo (i : Nat) : ∀ (bs : List Handle) (k : Nat) (body : Handle),
    DKX (@closeLamsGo RState T.I i k bs body) := by
  intro bs
  induction bs with
  | nil => intro k body; unfold closeLamsGo; dkY
  | cons dom bs ih => intro k body; unfold closeLamsGo; dkY

/-- **`closeLams` keeps the words**. -/
theorem dkx_closeLams (bs : List Handle) (i : Nat) (body : Handle) :
    DKX (@closeLams RState T.I bs i body) := by
  unfold closeLams
  exact dkx_closeLamsGo T i bs 0 body
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_closeLams)

/-! ## `classGenRule` -/

/-- **The field walk of `classGenRule` keeps the words**: its recursive calls, `exprGetD`, `ihParts`,
`mkAppN`, the `.const` intern, `ClassGen.binder` and `closeLams`. -/
theorem dkx_callsGo (g : ClassGen) (recCls : List Nat) (cvGs : List CValH) (rlvls : Handle) (x : ClassCtor)
    (rP : Nat) (fvs ws pvars : List Handle) :
    ∀ (n i : Nat), DKX (@classGenRule.callsGo RState T.I g recCls cvGs rlvls x rP fvs ws pvars n i) := by
  have hGAA : ∀ (fuel : Nat) (e : Handle), DKX (@getAppArgs RState T.I fuel e) :=
    ConLecheX86.Prove.F11.BelowKeep.IotaRead.dkr_getAppArgs T
  have hOpenPis := ConLecheX86.Prove.F11.BelowKeep.Shared.dkx_openPisAtFvarsF T
  intro n
  induction n with
  | zero => intro i; unfold classGenRule.callsGo; dkY
  | succ n ih => intro i; unfold classGenRule.callsGo; dkY

/-- **`classGenRule` keeps the words**, given the Pi opener's. -/
theorem dkx_classGenRule (g : ClassGen) (recCls : List Nat) (cvGs : List CValH) (rlvls : Handle) (c : Nat) (x : ClassCtor) :
    DKX (@classGenRule RState T.I g recCls cvGs rlvls c x) := by
  have hGAA : ∀ (fuel : Nat) (e : Handle), DKX (@getAppArgs RState T.I fuel e) :=
    ConLecheX86.Prove.F11.BelowKeep.IotaRead.dkr_getAppArgs T
  have hOpenPis := ConLecheX86.Prove.F11.BelowKeep.Shared.dkx_openPisAtFvarsF T
  unfold classGenRule
  dsimp only
  dkY
  all_goals first
    | apply dkx_callsGo T
    | dkY

/-! ## The row's fact, with `classGenRule` discharged -/

theorem class_recs_rules_decl_of_walks (hT : KeepsExtTop T)
    (hALPD : ∀ (ps : List Handle) (e : Handle), DKX (@allLevelParamsDefined RState T.I ps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DKX (@constsResolveFFast RState T.I fe e))
    {mode : ConLeche.CheckMode} {feR : EnvV} {pushed : List Handle} {g : ClassGen} {recCls : List Nat}
    {cvGs cvs : List CValH} {cs : List Nat} {σ σ' : RState}
    {v : List (CValH × TargetMajor × List Handle)}
    (h : @classRecsRulesOk RState T.I mode feR pushed g recCls cvGs cvs cs σ = .ok (v, σ')) :
    ExtTop σ.store σ'.store :=
  ClassRecsRulesDeclKeep.class_recs_rules_decl T hT hALPD hCRF
    (fun g recCls cvGs rlvls c x => dkx_classGenRule T g recCls cvGs rlvls c x) h

theorem class_recs_rules_decl_final (hT : KeepsExtTop T)
    {mode : ConLeche.CheckMode} {feR : EnvV} {pushed : List Handle} {g : ClassGen} {recCls : List Nat}
    {cvGs cvs : List CValH} {cs : List Nat} {σ σ' : RState}
    {v : List (CValH × TargetMajor × List Handle)}
    (h : @classRecsRulesOk RState T.I mode feR pushed g recCls cvGs cvs cs σ = .ok (v, σ')) :
    ExtTop σ.store σ'.store :=
  class_recs_rules_decl_of_walks T hT
    (ConLecheX86.Prove.F11.BelowKeep.Shared.dkx_allLevelParamsDefined T)
    (ConLecheX86.Prove.F11.BelowKeep.Shared.dkx_constsResolveFFast T) h

end ConLecheX86.Prove.F11.BelowKeep.Drv.ClassGenRuleDeclKeep
