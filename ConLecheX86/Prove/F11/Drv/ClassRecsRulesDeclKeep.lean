import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.Drv.PrefixBindersDeclKeep
import ConLecheX86.Prove.F11.Iota.BlockReadsDecl113
import ConLecheX86.Prove.F11.Blk.InstallDeclKeep
import ConLecheX86.M4b.GenRec
import ConLecheX86.M4b.RecCheck

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA
open ConLecheX86.Prove.F11.Drv.DeclKeepPB

namespace ConLecheX86.Prove.F11.Drv.ClassRecsRulesDeclKeep

variable (T : TierI)

theorem dk_of_declKeep {α : Type} {m : AM RState α} (h : @DeclKeep RState T.I α m) : DK m := by
  intro σ v σ' hm
  have := h σ σ' v hm
  rwa [T.store_eq, T.store_eq] at this

theorem dk_mentionsAnyConst (names : List Handle) (e : Handle) :
    DK (@Ind.mentionsAnyConst RState T.I names e) :=
  dk_of_declKeep T (@ConLecheX86.Prove.F11.Blk.InstKeep.dk_mentionsAnyConst RState T.I names e)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_mentionsAnyConst)

open ConLecheX86.Prove.F11.BlockReadsDecl (dk_paramLevels)

macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_paramLevels)

/-! ## The leaves this file owes nothing for -/

/-- **`flushCaches` keeps the words**: it is `pure ()` in the working model. -/
theorem dk_flushCaches : DK (@flushCaches RState) := by
  unfold flushCaches; exact DK.pure _

/-- **`inferTypeCore` keeps the words, given the tier's law**: it is `IndCtx.infer`, and the knot's `infer` conjunct of `KeepsFlags` is the fact. -/
theorem dk_inferTypeCore (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (fuel d : Nat)
    (e : Handle) : DK (@inferTypeCore RState T.I mode fe fuel d e) := by
  intro σ v σ' h
  have h' : (T.K fe fuelTop false).infer d e σ = .ok (v, σ') := by
    rw [← T.infer_eq]; exact h
  exact (hT.1 fe fuelTop false).1 d e σ v σ' h'
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_inferTypeCore)

/-- **The memoized loose-bvar bound walk keeps the words**: it reads with `view` and computes. -/
theorem dk_bvarBoundGoSh : ∀ (fuel : Nat) (memo : Std.HashMap Handle Nat) (h : Handle),
    DK (@bvarBoundGoSh RState T.I memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold bvarBoundGoSh; dkA
  | succ n ih => intro memo h; unfold bvarBoundGoSh; dkA

/-- **`bvarB` keeps the words.** -/
theorem dk_bvarB (fuel : Nat) (e : Handle) : DK (@bvarB RState T.I fuel e) := by
  unfold bvarB; dkA
  exact dk_bvarBoundGoSh T _ _ _

/-- **`looseBVarsBoundedFast` keeps the words**: `bvarB` and a comparison. -/
theorem dk_looseBVarsBoundedFast (fuel k : Nat) (e : Handle) :
    DK (@looseBVarsBoundedFast RState T.I fuel k e) := by
  unfold looseBVarsBoundedFast
  exact DK.bind (dk_bvarB T fuel e) fun _ => DK.pure _

/-- **`hasFvarFast` keeps the words**: a `getStore` and a header-bit read. -/
theorem dk_hasFvarFast (fuel : Nat) (e : Handle) : DK (@hasFvarFast RState T.I fuel e) := by
  unfold hasFvarFast; dkA

macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_looseBVarsBoundedFast)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_hasFvarFast)
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_flushCaches)

/-- **`stripLams` keeps the words**: structural on the count, over `tagOf` and `viewBind`. -/
theorem dk_stripLams : ∀ (k : Nat) (h : Handle), DK (@stripLams RState T.I k h) := by
  intro k
  induction k with
  | zero => intro h; unfold stripLams; dkA
  | succ n ih => intro h; unfold stripLams; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_stripLams)

/-- **The single-constant mention walk keeps the words**: a memoized read with `view`. -/
theorem dk_mentionsConstGoSh (c : Handle) : ∀ (fuel : Nat) (memo : Std.HashMap Handle Bool) (h : Handle),
    DK (@mentionsConstGoSh RState T.I c memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold mentionsConstGoSh; dkA
  | succ n ih => intro memo h; unfold mentionsConstGoSh; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_mentionsConstGoSh)

/-- **The error builder keeps the words**: one name intern and the mention walk. It is on a failing path, but
the bind still asks for it. -/
theorem dk_unresolvedConstsError (where_ : String) (e : Handle) :
    DK (@unresolvedConstsError RState T.I where_ e) := by
  unfold unresolvedConstsError; dkA
macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_unresolvedConstsError)

/-- **`List.allM` of a body that keeps the words keeps them.** -/
theorem dk_allM {α : Type} {p : α → AM RState Bool} (hp : ∀ a, DK (p a)) :
    ∀ l : List α, DK (l.allM p) := by
  intro l
  induction l with
  | nil => unfold List.allM; exact DK.pure _
  | cons a as ih =>
    unfold List.allM
    refine DK.bind (hp a) fun b => ?_
    split
    · exact ih
    · exact DK.pure _

/-! ## The rule check and the two recursions over it -/

/-- **`classRuleCheck` keeps the words**: the closedness reads, the level-parameter walk,
the constant resolution, the inference, the cache flush and the λ-telescope strip, with the two memoized walks
and the tier's law given. Its failing paths are free: `DK` constrains accepting runs only. -/
theorem dk_classRuleCheck (hT : KeepsFlags T)
    (hALPD : ∀ (ps : List Handle) (e : Handle), DK (@allLevelParamsDefined RState T.I ps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DK (@constsResolveFFast RState T.I fe e))
    (mode : ConLeche.CheckMode) (feR : EnvV) (pushed : List Handle) (cvR : CValH) (n : Nat) (gen : Handle) :
    DK (@classRuleCheck RState T.I mode feR pushed cvR n gen) := by
  unfold classRuleCheck
  dkA
  all_goals first
    | exact dk_allM (fun b => by dkA) _
    | dkA

/-- **`classRuleOk` keeps the words**: the check, then a `pure`. -/
theorem dk_classRuleOk (hT : KeepsFlags T)
    (hALPD : ∀ (ps : List Handle) (e : Handle), DK (@allLevelParamsDefined RState T.I ps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DK (@constsResolveFFast RState T.I fe e))
    (mode : ConLeche.CheckMode) (feR : EnvV) (pushed : List Handle) (cvR : CValH) (n : Nat) (gen : Handle) :
    DK (@classRuleOk RState T.I mode feR pushed cvR n gen) := by
  unfold classRuleOk
  exact DK.bind (dk_classRuleCheck T hT hALPD hCRF mode feR pushed cvR n gen) fun _ => DK.pure _

/-- **`classRulesOk` keeps the words**: one generated rule per constructor of the class. -/
theorem dk_classRulesOk (hT : KeepsFlags T)
    (hALPD : ∀ (ps : List Handle) (e : Handle), DK (@allLevelParamsDefined RState T.I ps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DK (@constsResolveFFast RState T.I fe e))
    (hGenRule : ∀ (g : ClassGen) (recCls : List Nat) (cvGs : List CValH) (rlvls : Handle) (c : Nat)
      (x : ClassCtor), DK (@classGenRule RState T.I g recCls cvGs rlvls c x))
    (mode : ConLeche.CheckMode) (feR : EnvV) (pushed : List Handle) (g : ClassGen) (recCls : List Nat)
    (cvGs : List CValH) (cvR : CValH) (c : Nat) :
    ∀ xs : List ClassCtor, DK (@classRulesOk RState T.I mode feR pushed g recCls cvGs cvR c xs) := by
  intro xs
  induction xs with
  | nil => unfold classRulesOk; dkA
  | cons x xs ih =>
    unfold classRulesOk
    dkA
    all_goals first
      | exact ConLecheX86.Prove.F11.BlockReadsDecl.dk_paramLevels T _
      | exact dk_classRuleOk T hT hALPD hCRF _ _ _ _ _ _
      | dkA

/-- **THE ROW: `classRecsRulesOk` keeps the words**, the two-list recursion over the
classes, given the tier's law and the four named callee facts. -/
theorem dk_classRecsRulesOk (hT : KeepsFlags T)
    (hALPD : ∀ (ps : List Handle) (e : Handle), DK (@allLevelParamsDefined RState T.I ps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DK (@constsResolveFFast RState T.I fe e))
    (hGenRule : ∀ (g : ClassGen) (recCls : List Nat) (cvGs : List CValH) (rlvls : Handle) (c : Nat)
      (x : ClassCtor), DK (@classGenRule RState T.I g recCls cvGs rlvls c x))
    (mode : ConLeche.CheckMode) (feR : EnvV) (pushed : List Handle) (g : ClassGen) (recCls : List Nat)
    (cvGs : List CValH) :
    ∀ (cvs : List CValH) (cs : List Nat),
      DK (@classRecsRulesOk RState T.I mode feR pushed g recCls cvGs cvs cs) := by
  intro cvs
  induction cvs with
  | nil => intro cs; unfold classRecsRulesOk; dkA
  | cons cvG cvs ih =>
    intro cs
    cases cs with
    | nil => unfold classRecsRulesOk; dkA
    | cons c cs =>
      unfold classRecsRulesOk
      dkA
      all_goals first
        | exact dk_classRulesOk T hT hALPD hCRF hGenRule _ _ _ _ _ _ _ _ _
        | exact dk_targetMajorAt T _ _
        | dkA

/-- **The row's fact in the shape a caller reads**: an accepting run of `classRecsRulesOk`'s model leaves the
three declaration words as it found them, so a caller holding `Fresh` before the call holds it after. -/
theorem class_recs_rules_decl (hT : KeepsFlags T)
    (hALPD : ∀ (ps : List Handle) (e : Handle), DK (@allLevelParamsDefined RState T.I ps e))
    (hCRF : ∀ (fe : EnvV) (e : Handle), DK (@constsResolveFFast RState T.I fe e))
    (hGenRule : ∀ (g : ClassGen) (recCls : List Nat) (cvGs : List CValH) (rlvls : Handle) (c : Nat)
      (x : ClassCtor), DK (@classGenRule RState T.I g recCls cvGs rlvls c x))
    {mode : ConLeche.CheckMode} {feR : EnvV} {pushed : List Handle} {g : ClassGen} {recCls : List Nat}
    {cvGs cvs : List CValH} {cs : List Nat} {σ σ' : RState}
    {v : List (CValH × TargetMajor × List Handle)}
    (h : @classRecsRulesOk RState T.I mode feR pushed g recCls cvGs cvs cs σ = .ok (v, σ')) :
    DeclFlags σ.store σ'.store :=
  dk_classRecsRulesOk T hT hALPD hCRF hGenRule mode feR pushed g recCls cvGs cvs cs σ v σ' h

end ConLecheX86.Prove.F11.Drv.ClassRecsRulesDeclKeep
