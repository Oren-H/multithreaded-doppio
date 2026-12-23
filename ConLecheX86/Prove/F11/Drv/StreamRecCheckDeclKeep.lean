import ConLecheX86.Prove.F11.Drv.ClassRecsRulesDeclKeep
import ConLecheX86.Prove.F11.Drv.OpenPisDeclKeep
import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared
import ConLecheX86.M4b.StreamRecs

open Kraken.X64

namespace ConLecheX86.Prove.F11.Drv.StreamRecKeep

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA
open ConLecheX86.Prove.F11.Drv.DeclKeepPB

variable (T : TierI)

/-! ## The cited leaves, in this file's `dkA` search -/

scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.BlockReadsDecl.dk_stripPis)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.BlockReadsDecl.dk_getAppFn)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.BlockReadsDecl.dk_getAppArgs)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.BlockReadsDecl.dk_viewConst)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.BlockReadsDecl.dk_liftLooseBVarsFast)

scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepRM.dk_isDefEqCore)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_ensureSortCore)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_allLevelParamsDefined)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_constsResolveFFast)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.Drv.OpenPisDeclKeep.dk_openPisAtFvarsF)

/-! ## The shape and firing-data checks (no tier law) -/

theorem dk_streamRulesShape : ∀ (rs : List RecRuleH) (cs : List (CValH × Nat)),
    DK (@streamRulesShape RState rs cs) := by
  intro rs
  induction rs with
  | nil => intro cs; cases cs <;> (unfold streamRulesShape; dkA)
  | cons r rs ih => intro cs; cases cs <;> (unfold streamRulesShape; dkA)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_streamRulesShape)

theorem dk_abstractPrefix (k c : Nat) (e : Handle) : DK (@abstractPrefix RState T.I k c e) := by
  unfold abstractPrefix; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_abstractPrefix)

theorem dk_abstractPrefixList (rP : Nat) : ∀ ds : List Handle, DK (@abstractPrefixList RState T.I rP ds) := by
  intro ds
  induction ds with
  | nil => unfold abstractPrefixList; dkA
  | cons d ds ih => unfold abstractPrefixList; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_abstractPrefixList)

theorem dk_auxRuleFire (M : TargetMajor) (rP : Nat) : DK (@auxRuleFire RState T.I M rP) := by
  unfold auxRuleFire; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_auxRuleFire)

theorem dk_generatedFire (M : TargetMajor) (rP : Nat) : DK (@generatedFire RState T.I M rP) := by
  unfold generatedFire; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_generatedFire)

theorem dk_streamNestedDom (dom : Handle) (n : Nat) (lvls pins : List Handle) :
    DK (@streamNestedDom RState T.I dom n lvls pins) := by
  unfold streamNestedDom; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_streamNestedDom)

theorem dk_streamNestedOk (ty : Handle) (mI rP : Nat) (f : RecRuleFireH) :
    DK (@streamNestedOk RState T.I ty mI rP f) := by
  cases f <;> (unfold streamNestedOk; dkA)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_streamNestedOk)

theorem dk_streamClosed (s g : Handle) : DK (@streamClosed RState T.I s g) := by
  unfold streamClosed; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_streamClosed)

theorem dk_ruleBinds (rP : Nat) (r : RecRuleH) : DK (@ruleBinds RState T.I rP r) := by
  unfold ruleBinds; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_ruleBinds)

/-! ## The comparisons (the tier law) -/

section Law

variable (hT : KeepsFlags T)
include hT

theorem dk_recDomsAt (mode : ConLeche.CheckMode) (fe : EnvV) (sfvs gfvs : List Handle) :
    ∀ (k j : Nat), DK (@recDomsAt RState T.I mode fe sfvs gfvs j k) := by
  intro k
  induction k with
  | zero => intro j; unfold recDomsAt; dkA
  | succ k ih => intro j; unfold recDomsAt; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_recDomsAt)

theorem dk_recTyOpened (mode : ConLeche.CheckMode) (fe : EnvV) (n : Nat)
    (so go : Option (List Handle × Handle)) : DK (@recTyOpened RState T.I mode fe n so go) := by
  unfold recTyOpened; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_recTyOpened)

theorem dk_recTyCheck (mode : ConLeche.CheckMode) (fe : EnvV) (lps : List Handle) (n : Nat) (s g : Handle) :
    DK (@recTyCheck RState T.I mode fe lps n s g) := by
  unfold recTyCheck; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_recTyCheck)

theorem dk_ruleAgree (mode : ConLeche.CheckMode) (fe : EnvV) (lps : List Handle) (s g : Handle) :
    DK (@ruleAgree RState T.I mode fe lps s g) := by
  unfold ruleAgree; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_ruleAgree)

theorem dk_streamRulesCheck (mode : ConLeche.CheckMode) (fe : EnvV) (lps : List Handle) (rP : Nat) :
    ∀ (rs : List RecRuleH) (gs : List Handle), DK (@streamRulesCheck RState T.I mode fe lps rP rs gs) := by
  intro rs
  induction rs with
  | nil => intro gs; cases gs <;> (unfold streamRulesCheck; dkA)
  | cons r rs ih => intro gs; cases gs <;> (unfold streamRulesCheck; dkA)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_streamRulesCheck)

theorem dk_streamRecCompare (mode : ConLeche.CheckMode) (fe : EnvV) (rc : RecShape)
    (g : CValH × TargetMajor × List Handle) : DK (@streamRecCompare RState T.I mode fe rc g) := by
  unfold streamRecCompare; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_streamRecCompare)

theorem dk_streamRecCheck (mode : ConLeche.CheckMode) (fe : EnvV) (rc : RecShape)
    (g : CValH × TargetMajor × List Handle) : DK (@streamRecCheck RState T.I mode fe rc g) := by
  unfold streamRecCheck; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_streamRecCheck)

end Law

end ConLecheX86.Prove.F11.Drv.StreamRecKeep
