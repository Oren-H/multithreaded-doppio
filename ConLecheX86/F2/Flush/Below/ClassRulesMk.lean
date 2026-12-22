import ConLecheX86.Prove.F11.BelowKeep.Drv.ClassRecsRulesDeclKeep
import ConLecheX86.F2.Flush.Below.IndRouteMk
import ConLecheX86.F2.Models.AliasCtor

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.TierLaw

namespace ConLecheX86.Prove.F11.BelowKeep.ClassRulesMk

variable (T : TierI)

local macro_rules | `(tactic| dkY_known) => `(tactic| apply IndRouteMk.dkr_paramLevelsMk)

/-- **`classRulesOkMk` keeps the words** (record
`BelowKeep.Drv.ClassRecsRulesDeclKeep.dkx_classRulesOk` at the site form): one generated rule per constructor of
the class. -/
theorem dkx_classRulesOkMk (hT : KeepsExtTop T)
    (hALPD : ∀ (ps : List Handle) (e : Handle), DKX (@allLevelParamsDefined RState T.I ps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DKX (@constsResolveFFast RState T.I fe e))
    (hGenRule : ∀ (g : ClassGen) (recCls : List Nat) (cvGs : List CValH) (rlvls : Handle) (c : Nat)
      (x : ClassCtor), DKX (@classGenRule RState T.I g recCls cvGs rlvls c x))
    (mode : ConLeche.CheckMode) (feR : EnvV) (pushed : List Handle) (g : ClassGen) (recCls : List Nat)
    (cvGs : List CValH) (cvR : CValH) (c : Nat) :
    ∀ xs : List ClassCtor, DKX (@Ind.classRulesOkMk RState T.I mode feR pushed g recCls cvGs cvR c xs) := by
  intro xs
  induction xs with
  | nil => unfold Ind.classRulesOkMk; dkY
  | cons x xs ih =>
    unfold Ind.classRulesOkMk
    dkY
    all_goals first
      | exact IndRouteMk.dkr_paramLevelsMk T _
      | exact Drv.ClassRecsRulesDeclKeep.dkx_classRuleOk T hT hALPD hCRF _ _ _ _ _ _
      | dkY

end ConLecheX86.Prove.F11.BelowKeep.ClassRulesMk
