import ConLecheX86.Prove.F11.Drv.ClassRecsRulesDeclKeep
import ConLecheX86.Prove.F11.Drv.OpenPisDeclKeep
import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared
import ConLecheX86.M4b.StreamRecs
import ConLecheX86.Prove.F11.BelowKeep.Arms
import ConLecheX86.Prove.F11.BelowKeep.ArmsAxioms
import ConLecheX86.Prove.F11.BelowKeep.Base
import ConLecheX86.Prove.F11.BelowKeep.Bodies
import ConLecheX86.Prove.F11.BelowKeep.ClassLiveRun
import ConLecheX86.Prove.F11.BelowKeep.ClassWalk
import ConLecheX86.Prove.F11.BelowKeep.DK
import ConLecheX86.Prove.F11.BelowKeep.Defeq
import ConLecheX86.Prove.F11.BelowKeep.EnvDecOK
import ConLecheX86.Prove.F11.BelowKeep.IndRoute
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

namespace ConLecheX86.Prove.F11.BelowKeep.Drv.StreamRecKeep
open ConLecheX86.Prove.F11.BelowKeep.ArmsKeep
open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.Bodies
open ConLecheX86.Prove.F11.BelowKeep.ClassLiveRun
open ConLecheX86.Prove.F11.BelowKeep.ClassWalk
open ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.Defeq
open ConLecheX86.Prove.F11.BelowKeep.TierLaw
open ConLecheX86.Prove.F11.BelowKeep.IndRoute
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
open ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepPB

variable (T : TierI)

/-! ## The cited leaves, in this file's `dkY` search -/

scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.IotaRead.dkr_stripPis)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.IotaRead.dkr_getAppFn)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.IotaRead.dkr_getAppArgs)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.IotaRead.dkr_viewConst)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.IotaRead.dkr_liftLooseBVarsFast)

scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.Shared.dkx_isDefEqCore)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.Shared.dkx_ensureSortCore)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.Shared.dkx_allLevelParamsDefined)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.Shared.dkx_constsResolveFFast)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.Shared.dkx_openPisAtFvarsF)

/-! ## The shape and firing-data checks (no tier law) -/

theorem dkx_streamRulesShape : ∀ (rs : List RecRuleH) (cs : List (CValH × Nat)),
    DKX (@streamRulesShape RState rs cs) := by
  intro rs
  induction rs with
  | nil => intro cs; cases cs <;> (unfold streamRulesShape; dkY)
  | cons r rs ih => intro cs; cases cs <;> (unfold streamRulesShape; dkY)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_streamRulesShape)

theorem dkx_abstractPrefix (k c : Nat) (e : Handle) : DKX (@abstractPrefix RState T.I k c e) := by
  unfold abstractPrefix; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_abstractPrefix)

theorem dkx_abstractPrefixList (rP : Nat) : ∀ ds : List Handle, DKX (@abstractPrefixList RState T.I rP ds) := by
  intro ds
  induction ds with
  | nil => unfold abstractPrefixList; dkY
  | cons d ds ih => unfold abstractPrefixList; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_abstractPrefixList)

theorem dkx_auxRuleFire (M : TargetMajor) (rP : Nat) : DKX (@auxRuleFire RState T.I M rP) := by
  unfold auxRuleFire; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_auxRuleFire)

theorem dkx_generatedFire (M : TargetMajor) (rP : Nat) : DKX (@generatedFire RState T.I M rP) := by
  unfold generatedFire; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_generatedFire)

theorem dkx_streamNestedDom (dom : Handle) (n : Nat) (lvls pins : List Handle) :
    DKX (@streamNestedDom RState T.I dom n lvls pins) := by
  unfold streamNestedDom; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_streamNestedDom)

theorem dkx_streamNestedOk (ty : Handle) (mI rP : Nat) (f : RecRuleFireH) :
    DKX (@streamNestedOk RState T.I ty mI rP f) := by
  cases f <;> (unfold streamNestedOk; dkY)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_streamNestedOk)

theorem dkx_streamClosed (s g : Handle) : DKX (@streamClosed RState T.I s g) := by
  unfold streamClosed; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_streamClosed)

theorem dkx_ruleBinds (rP : Nat) (r : RecRuleH) : DKX (@ruleBinds RState T.I rP r) := by
  unfold ruleBinds; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_ruleBinds)

/-! ## The comparisons (the tier law) -/

section Law

variable (hT : KeepsExtTop T)
include hT

theorem dkx_recDomsAt (mode : ConLeche.CheckMode) (fe : EnvV) (sfvs gfvs : List Handle) :
    ∀ (k j : Nat), DKX (@recDomsAt RState T.I mode fe sfvs gfvs j k) := by
  intro k
  induction k with
  | zero => intro j; unfold recDomsAt; dkY
  | succ k ih => intro j; unfold recDomsAt; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_recDomsAt)

theorem dkx_recTyOpened (mode : ConLeche.CheckMode) (fe : EnvV) (n : Nat)
    (so go : Option (List Handle × Handle)) : DKX (@recTyOpened RState T.I mode fe n so go) := by
  unfold recTyOpened; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_recTyOpened)

theorem dkx_recTyCheck (mode : ConLeche.CheckMode) (fe : EnvV) (lps : List Handle) (n : Nat) (s g : Handle) :
    DKX (@recTyCheck RState T.I mode fe lps n s g) := by
  unfold recTyCheck; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_recTyCheck)

theorem dkx_ruleAgree (mode : ConLeche.CheckMode) (fe : EnvV) (lps : List Handle) (s g : Handle) :
    DKX (@ruleAgree RState T.I mode fe lps s g) := by
  unfold ruleAgree; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_ruleAgree)

theorem dkx_streamRulesCheck (mode : ConLeche.CheckMode) (fe : EnvV) (lps : List Handle) (rP : Nat) :
    ∀ (rs : List RecRuleH) (gs : List Handle), DKX (@streamRulesCheck RState T.I mode fe lps rP rs gs) := by
  intro rs
  induction rs with
  | nil => intro gs; cases gs <;> (unfold streamRulesCheck; dkY)
  | cons r rs ih => intro gs; cases gs <;> (unfold streamRulesCheck; dkY)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_streamRulesCheck)

theorem dkx_streamRecCompare (mode : ConLeche.CheckMode) (fe : EnvV) (rc : RecShape)
    (g : CValH × TargetMajor × List Handle) : DKX (@streamRecCompare RState T.I mode fe rc g) := by
  unfold streamRecCompare; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_streamRecCompare)

theorem dkx_streamRecCheck (mode : ConLeche.CheckMode) (fe : EnvV) (rc : RecShape)
    (g : CValH × TargetMajor × List Handle) : DKX (@streamRecCheck RState T.I mode fe rc g) := by
  unfold streamRecCheck; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_streamRecCheck)

end Law

end ConLecheX86.Prove.F11.BelowKeep.Drv.StreamRecKeep
