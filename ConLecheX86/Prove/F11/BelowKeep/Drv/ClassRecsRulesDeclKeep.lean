import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.Drv.PrefixBindersDeclKeep
import ConLecheX86.Prove.F11.Iota.BlockReadsDecl113
import ConLecheX86.Prove.F11.Blk.InstallDeclKeep
import ConLecheX86.M4b.GenRec
import ConLecheX86.M4b.RecCheck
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
import ConLecheX86.Prove.F11.BelowKeep.Drv.PrefixBindersDeclKeep

open Kraken.X64

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepPB

namespace ConLecheX86.Prove.F11.BelowKeep.Drv.ClassRecsRulesDeclKeep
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

macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.IotaRead.dkr_paramLevels)

/-! ## The leaves this file owes nothing for -/

/-- **`looseBVarsBoundedFast` keeps the words**: `bvarB` and a comparison. -/
theorem dkx_looseBVarsBoundedFast (fuel k : Nat) (e : Handle) :
    DKX (@looseBVarsBoundedFast RState T.I fuel k e) := by
  unfold looseBVarsBoundedFast
  exact DKX.bind (ConLecheX86.Prove.F11.BelowKeep.Shared.dkx_bvarB T fuel e) fun _ => DKX.pure _

/-- **`hasFvarFast` keeps the words**: a `getStore` and a header-bit read. -/
theorem dkx_hasFvarFast (fuel : Nat) (e : Handle) : DKX (@hasFvarFast RState T.I fuel e) := by
  unfold hasFvarFast; dkY

macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_looseBVarsBoundedFast)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_hasFvarFast)
macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.IndRoute.dkx_flushCaches)

/-- **`stripLams` keeps the words**: structural on the count, over `tagOf` and `viewBind`. -/
theorem dkx_stripLams : ∀ (k : Nat) (h : Handle), DKX (@stripLams RState T.I k h) := by
  intro k
  induction k with
  | zero => intro h; unfold stripLams; dkY
  | succ n ih => intro h; unfold stripLams; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_stripLams)

/-- **The single-constant mention walk keeps the words**: a memoized read with `view`. -/
theorem dkx_mentionsConstGoSh (c : Handle) : ∀ (fuel : Nat) (memo : Std.HashMap Handle Bool) (h : Handle),
    DKX (@mentionsConstGoSh RState T.I c memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold mentionsConstGoSh; dkY
  | succ n ih => intro memo h; unfold mentionsConstGoSh; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_mentionsConstGoSh)

/-- **The error builder keeps the words**: one name intern and the mention walk. It is on a failing path, but
the bind still asks for it. -/
theorem dkx_unresolvedConstsError (where_ : String) (e : Handle) :
    DKX (@unresolvedConstsError RState T.I where_ e) := by
  unfold unresolvedConstsError; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_unresolvedConstsError)

/-! ## The rule check and the two recursions over it -/

/-- **`classRuleCheck` keeps the words**: the closedness reads, the level-parameter walk,
the constant resolution, the inference, the cache flush and the λ-telescope strip, with the two memoized walks
and the tier's law given. Its failing paths are free: `DKX` constrains accepting runs only. -/
theorem dkx_classRuleCheck (hT : KeepsExtTop T)
    (hALPD : ∀ (ps : List Handle) (e : Handle), DKX (@allLevelParamsDefined RState T.I ps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DKX (@constsResolveFFast RState T.I fe e))
    (mode : ConLeche.CheckMode) (feR : EnvV) (pushed : List Handle) (cvR : CValH) (n : Nat) (gen : Handle) :
    DKX (@classRuleCheck RState T.I mode feR pushed cvR n gen) := by
  unfold classRuleCheck
  dkY
  all_goals first
    | exact ConLecheX86.Prove.F11.BelowKeep.NestWalk.dkx_allM (fun b => by dkY) _
    | dkY

/-- **`classRuleOk` keeps the words**: the check, then a `pure`. -/
theorem dkx_classRuleOk (hT : KeepsExtTop T)
    (hALPD : ∀ (ps : List Handle) (e : Handle), DKX (@allLevelParamsDefined RState T.I ps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DKX (@constsResolveFFast RState T.I fe e))
    (mode : ConLeche.CheckMode) (feR : EnvV) (pushed : List Handle) (cvR : CValH) (n : Nat) (gen : Handle) :
    DKX (@classRuleOk RState T.I mode feR pushed cvR n gen) := by
  unfold classRuleOk
  exact DKX.bind (dkx_classRuleCheck T hT hALPD hCRF mode feR pushed cvR n gen) fun _ => DKX.pure _

/-- **`classRulesOk` keeps the words**: one generated rule per constructor of the class. -/
theorem dkx_classRulesOk (hT : KeepsExtTop T)
    (hALPD : ∀ (ps : List Handle) (e : Handle), DKX (@allLevelParamsDefined RState T.I ps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DKX (@constsResolveFFast RState T.I fe e))
    (hGenRule : ∀ (g : ClassGen) (recCls : List Nat) (cvGs : List CValH) (rlvls : Handle) (c : Nat)
      (x : ClassCtor), DKX (@classGenRule RState T.I g recCls cvGs rlvls c x))
    (mode : ConLeche.CheckMode) (feR : EnvV) (pushed : List Handle) (g : ClassGen) (recCls : List Nat)
    (cvGs : List CValH) (cvR : CValH) (c : Nat) :
    ∀ xs : List ClassCtor, DKX (@classRulesOk RState T.I mode feR pushed g recCls cvGs cvR c xs) := by
  intro xs
  induction xs with
  | nil => unfold classRulesOk; dkY
  | cons x xs ih =>
    unfold classRulesOk
    dkY
    all_goals first
      | exact ConLecheX86.Prove.F11.BelowKeep.IotaRead.dkr_paramLevels T _
      | exact dkx_classRuleOk T hT hALPD hCRF _ _ _ _ _ _
      | dkY

/-- **THE ROW: `classRecsRulesOk` keeps the words**, the two-list recursion over the
classes, given the tier's law and the four named callee facts. -/
theorem dkx_classRecsRulesOk (hT : KeepsExtTop T)
    (hALPD : ∀ (ps : List Handle) (e : Handle), DKX (@allLevelParamsDefined RState T.I ps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DKX (@constsResolveFFast RState T.I fe e))
    (hGenRule : ∀ (g : ClassGen) (recCls : List Nat) (cvGs : List CValH) (rlvls : Handle) (c : Nat)
      (x : ClassCtor), DKX (@classGenRule RState T.I g recCls cvGs rlvls c x))
    (mode : ConLeche.CheckMode) (feR : EnvV) (pushed : List Handle) (g : ClassGen) (recCls : List Nat)
    (cvGs : List CValH) :
    ∀ (cvs : List CValH) (cs : List Nat),
      DKX (@classRecsRulesOk RState T.I mode feR pushed g recCls cvGs cvs cs) := by
  intro cvs
  induction cvs with
  | nil => intro cs; unfold classRecsRulesOk; dkY
  | cons cvG cvs ih =>
    intro cs
    cases cs with
    | nil => unfold classRecsRulesOk; dkY
    | cons c cs =>
      unfold classRecsRulesOk
      dkY
      all_goals first
        | exact dkx_classRulesOk T hT hALPD hCRF hGenRule _ _ _ _ _ _ _ _ _
        | exact dkx_targetMajorAt T _ _
        | dkY

/-- **The row's fact in the shape a caller reads**: an accepting run of `classRecsRulesOk`'s model leaves the
three declaration words as it found them, so a caller holding `Fresh` before the call holds it after. -/
theorem class_recs_rules_decl (hT : KeepsExtTop T)
    (hALPD : ∀ (ps : List Handle) (e : Handle), DKX (@allLevelParamsDefined RState T.I ps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DKX (@constsResolveFFast RState T.I fe e))
    (hGenRule : ∀ (g : ClassGen) (recCls : List Nat) (cvGs : List CValH) (rlvls : Handle) (c : Nat)
      (x : ClassCtor), DKX (@classGenRule RState T.I g recCls cvGs rlvls c x))
    {mode : ConLeche.CheckMode} {feR : EnvV} {pushed : List Handle} {g : ClassGen} {recCls : List Nat}
    {cvGs cvs : List CValH} {cs : List Nat} {σ σ' : RState}
    {v : List (CValH × TargetMajor × List Handle)}
    (h : @classRecsRulesOk RState T.I mode feR pushed g recCls cvGs cvs cs σ = .ok (v, σ')) :
    ExtTop σ.store σ'.store :=
  dkx_classRecsRulesOk T hT hALPD hCRF hGenRule mode feR pushed g recCls cvGs cvs cs σ v σ' h

end ConLecheX86.Prove.F11.BelowKeep.Drv.ClassRecsRulesDeclKeep
