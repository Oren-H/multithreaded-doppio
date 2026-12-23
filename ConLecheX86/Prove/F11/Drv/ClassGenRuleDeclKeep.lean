import ConLecheX86.Prove.F11.Drv.ClassRecsRulesDeclKeep
import ConLecheX86.Prove.F11.Blk.ReadBlockDecl
import ConLecheX86.Prove.F11.Drv.OpenPisDeclKeep
import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA
open ConLecheX86.Prove.F11.Drv.DeclKeepPB

namespace ConLecheX86.Prove.F11.Drv.ClassGenRuleDeclKeep

variable (T : TierI)

/-! ## `closeLams`: the λ-telescope, closed -/

/-- **`closeLamsGo` keeps the words**: one `abstractRangeFast` and one `.lam` intern per binder. -/
theorem dk_closeLamsGo (i : Nat) : ∀ (bs : List Handle) (k : Nat) (body : Handle),
    DK (@closeLamsGo RState T.I i k bs body) := by
  intro bs
  induction bs with
  | nil => intro k body; unfold closeLamsGo; dkA
  | cons dom bs ih => intro k body; unfold closeLamsGo; dkA

/-- **`closeLams` keeps the words**. -/
theorem dk_closeLams (bs : List Handle) (i : Nat) (body : Handle) :
    DK (@closeLams RState T.I bs i body) := by
  unfold closeLams
  exact dk_closeLamsGo T i bs 0 body
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_closeLams)

theorem dk_openPisAtFvarsF (n : Nat) (e : Handle) (i : Nat) :
    DK (@openPisAtFvarsF RState T.I n e i) :=
  ConLecheX86.Prove.F11.Drv.OpenPisDeclKeep.dk_openPisAtFvarsF T n e i
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_openPisAtFvarsF)

/-! ## `classGenRule` -/

/-- **The field walk of `classGenRule` keeps the words**: its recursive calls, `exprGetD`, `ihParts`,
`mkAppN`, the `.const` intern, `ClassGen.binder` and `closeLams`. -/
theorem dk_callsGo (g : ClassGen) (recCls : List Nat) (cvGs : List CValH) (rlvls : Handle) (x : ClassCtor)
    (rP : Nat) (fvs ws pvars : List Handle) :
    ∀ (n i : Nat), DK (@classGenRule.callsGo RState T.I g recCls cvGs rlvls x rP fvs ws pvars n i) := by
  have hGAA : ∀ (fuel : Nat) (e : Handle), DK (@getAppArgs RState T.I fuel e) :=
    ConLecheX86.Prove.F11.BlockReadsDecl.dk_getAppArgs T
  have hOpenPis := dk_openPisAtFvarsF T
  intro n
  induction n with
  | zero => intro i; unfold classGenRule.callsGo; dkA
  | succ n ih => intro i; unfold classGenRule.callsGo; dkA

/-- **`classGenRule` keeps the words**, given the Pi opener's. -/
theorem dk_classGenRule (g : ClassGen) (recCls : List Nat) (cvGs : List CValH) (rlvls : Handle) (c : Nat) (x : ClassCtor) :
    DK (@classGenRule RState T.I g recCls cvGs rlvls c x) := by
  have hGAA : ∀ (fuel : Nat) (e : Handle), DK (@getAppArgs RState T.I fuel e) :=
    ConLecheX86.Prove.F11.BlockReadsDecl.dk_getAppArgs T
  have hOpenPis := dk_openPisAtFvarsF T
  unfold classGenRule
  dsimp only
  dkA
  all_goals first
    | apply dk_callsGo T
    | dkA

/-! ## The row's fact, with `classGenRule` discharged -/

theorem class_recs_rules_decl_of_walks (hT : KeepsFlags T)
    (hALPD : ∀ (ps : List Handle) (e : Handle), DK (@allLevelParamsDefined RState T.I ps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DK (@constsResolveFFast RState T.I fe e))
    {mode : ConLeche.CheckMode} {feR : EnvV} {pushed : List Handle} {g : ClassGen} {recCls : List Nat}
    {cvGs cvs : List CValH} {cs : List Nat} {σ σ' : RState}
    {v : List (CValH × TargetMajor × List Handle)}
    (h : @classRecsRulesOk RState T.I mode feR pushed g recCls cvGs cvs cs σ = .ok (v, σ')) :
    DeclFlags σ.store σ'.store :=
  ClassRecsRulesDeclKeep.class_recs_rules_decl T hT hALPD hCRF
    (fun g recCls cvGs rlvls c x => dk_classGenRule T g recCls cvGs rlvls c x) h

theorem class_recs_rules_decl_final (hT : KeepsFlags T)
    {mode : ConLeche.CheckMode} {feR : EnvV} {pushed : List Handle} {g : ClassGen} {recCls : List Nat}
    {cvGs cvs : List CValH} {cs : List Nat} {σ σ' : RState}
    {v : List (CValH × TargetMajor × List Handle)}
    (h : @classRecsRulesOk RState T.I mode feR pushed g recCls cvGs cvs cs σ = .ok (v, σ')) :
    DeclFlags σ.store σ'.store :=
  class_recs_rules_decl_of_walks T hT
    (ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_allLevelParamsDefined T)
    (ConLecheX86.Prove.F11.Drv.DeclKeepShared.dk_constsResolveFFast T) h

end ConLecheX86.Prove.F11.Drv.ClassGenRuleDeclKeep
