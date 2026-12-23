import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared
import ConLecheX86.Prove.F11.Drv.PrefixBindersDeclKeep

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.Drv.DeclKeepCC

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA
open ConLecheX86.Prove.F11.Drv.DeclKeepShared ConLecheX86.Prove.F11.Drv.DeclKeepPB

variable (T : TierI)

/-! ## New walks: the erasure -/

theorem dk_internLetEE (ty v b : Handle) : DK (@internLetEE RState T.I ty v b) := dk_intern T _
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_internLetEE)
theorem dk_internProjE (n : Handle) (i : Nat) (e : Handle) : DK (@internProjE RState T.I n i e) := dk_intern T _
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_internProjE)

/-- `eraseFVarTys`' map: a variable `i` becomes `fvar i (Sort 0)`, three interns. -/
theorem dk_fvMapAt_erase (i : Nat) : DK (@fvMapAt RState T.I .erase i) := by
  unfold fvMapAt; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_fvMapAt_erase)

theorem dk_replaceFVarsGo_erase : ∀ (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle),
    DK (@replaceFVarsGo RState T.I .erase memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold replaceFVarsGo; dkA
  | succ n ih => intro memo h; unfold replaceFVarsGo; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_replaceFVarsGo_erase)

theorem dk_eraseFVarTys (e : Handle) : DK (@eraseFVarTys RState T.I e) := by
  unfold eraseFVarTys replaceFVars; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_eraseFVarTys)

/-! ## Node agreement (K.53′) -/

theorem dk_targetClassMatch (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (formerTys pfvs : List Handle) (us : Handle) (ds : List Handle) (lvls : Handle) (eds : List Handle) :
    DK (@targetClassMatch RState T.I mode fe p formerTys pfvs us ds lvls eds) := fun _ _ _ h =>
  DgenDeclKeepB.dk_of_T T
    (@DgenDeclKeepB.targetClassMatch_dk RState T.I (DgenDeclKeepB.law_T T hT) mode fe p formerTys pfvs us ds
      lvls eds) h
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_targetClassMatch)

theorem dk_targetK53 (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (formerTys : List Handle) (Mc : TargetMajor) (tele : List Handle) (majDom f : Handle) :
    DK (@targetK53 RState T.I mode fe p formerTys Mc tele majDom f) := by
  unfold targetK53; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_targetK53)

theorem dk_classLeafAt (m : TargetMajor) (leaf : Handle) : DK (@classLeafAt RState T.I m leaf) := by
  unfold classLeafAt; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classLeafAt)

theorem dk_classNodesAgree (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (formerTys : List Handle) (mc : TargetMajor) (tele : List Handle) (leaf : Handle) (fvs : List Handle)
    (i : Nat) : ∀ es : List NestCtorNf, DK (@classNodesAgree RState T.I mode fe p formerTys mc tele leaf fvs i es) := by
  intro es
  induction es with
  | nil => unfold classNodesAgree; dkA
  | cons e es ih => unfold classNodesAgree; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classNodesAgree)

theorem dk_classFieldsAgree (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (formerTys : List Handle) (ms : List TargetMajor) (fvs : List Handle) (es : List NestCtorNf) :
    ∀ (ks : List ClassField) (i : Nat), DK (@classFieldsAgree RState T.I mode fe p formerTys ms fvs es i ks) := by
  intro ks
  induction ks with
  | nil => intro i; unfold classFieldsAgree; dkA
  | cons k ks ih =>
    intro i
    cases k with
    | ordinary => unfold classFieldsAgree; dkA
    | recursive t tele => unfold classFieldsAgree; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classFieldsAgree)

/-! ## One constructor, a class, every class -/

/-- `classMinorSlot` reads no store (its `[IndCtx]` is not among its arguments): a pure filter, then a match. -/
theorem dk_classMinorSlot (rd : ClassRead) (c : Nat) (C : Handle) : DK (@classMinorSlot RState rd c C) := by
  unfold classMinorSlot; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classMinorSlot)

theorem dk_classFieldsOf (p : BlockShape) (ihs : List (Nat × Nat)) :
    ∀ (fs : List Handle) (i : Nat), DK (@classFieldsOf RState T.I p ihs i fs) := by
  intro fs
  induction fs with
  | nil => intro i; unfold classFieldsOf; dkA
  | cons f fs ih => intro i; unfold classFieldsOf; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classFieldsOf)

theorem dk_targetCtorAt (M : TargetMajor) (c : CValH) : DK (@targetCtorAt RState T.I M c) := by
  unfold targetCtorAt; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_targetCtorAt)

theorem dk_classCtorOf (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (formerTys : List Handle) (rd : ClassRead) (ms : List TargetMajor) (c : Nat) (ctor : CValH × Nat) :
    DK (@classCtorOf RState T.I mode fe p formerTys rd ms c ctor) := by
  unfold classCtorOf; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classCtorOf)

theorem dk_classCtorsOf (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (formerTys : List Handle) (rd : ClassRead) (ms : List TargetMajor) (c : Nat) :
    ∀ cs : List (CValH × Nat), DK (@classCtorsOf RState T.I mode fe p formerTys rd ms c cs) := by
  intro cs
  induction cs with
  | nil => unfold classCtorsOf; dkA
  | cons x cs ih => unfold classCtorsOf; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classCtorsOf)

theorem dk_classesCtors (hT : KeepsFlags T) :
    ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (formerTys : List Handle)
      (rd : ClassRead) (ms : List TargetMajor) (c : Nat) (rest : List TargetMajor),
      DK (@classesCtors RState T.I mode fe p formerTys rd ms c rest) := by
  intro mode fe p formerTys rd ms c rest
  induction rest generalizing c with
  | nil => unfold classesCtors; dkA
  | cons m rest ih => unfold classesCtors; dkA

/-- **The row's clause in the shape a caller reads it**: an accepting run of `classesCtors` leaves the
declaration words and the literal flags as it found them. -/
theorem classes_ctors_decl (hT : KeepsFlags T) {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape}
    {formerTys : List Handle} {rd : ClassRead} {ms : List TargetMajor} {c : Nat} {rest : List TargetMajor}
    {σ σ' : RState} {v : List (List ClassCtor)}
    (h : @classesCtors RState T.I mode fe p formerTys rd ms c rest σ = .ok (v, σ')) :
    DeclFlags σ.store σ'.store :=
  dk_classesCtors T hT mode fe p formerTys rd ms c rest σ v σ' h

end ConLecheX86.Prove.F11.Drv.DeclKeepCC
