import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.M4b.GenRec

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.Drv.DeclKeepPB

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA

variable (T : TierI)

theorem dk_viewFVarTy (h : Handle) : DK (@viewFVarTy RState T.I h) := by
  unfold viewFVarTy; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_viewFVarTy)

/-- `zeroLevel` is one level intern. -/
theorem dk_zeroLevel : DK (@zeroLevel RState T.I) := by
  unfold zeroLevel; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_zeroLevel)

/-- `fvarTypeD`: a tag read, the annotation, or the dangling failure. -/
theorem dk_fvarTypeD (h : Handle) : DK (@fvarTypeD RState T.I h) := by
  unfold fvarTypeD; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_fvarTypeD)

/-- `exprGetD`: the element, or one interned `.bvar 0`. -/
theorem dk_exprGetD (xs : List Handle) (i : Nat) : DK (@exprGetD RState T.I xs i) := by
  unfold exprGetD; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_exprGetD)

/-- `targetMajorDefault` is one empty level-list intern. -/
theorem dk_targetMajorDefault : DK (@targetMajorDefault RState T.I) := by
  unfold targetMajorDefault pinEmptyLevels; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_targetMajorDefault)

/-- `targetMajorAt`: the class at `c`, else the default. -/
theorem dk_targetMajorAt (ms : List TargetMajor) (c : Nat) : DK (@targetMajorAt RState T.I ms c) := by
  unfold targetMajorAt; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_targetMajorAt)

/-! ## The two list walks -/

/-- `mkAppN` is structural on the argument list; each step is one `.app` intern. -/
theorem dk_mkAppN : ∀ (as : List Handle) (f : Handle), DK (@mkAppN RState T.I f as) := by
  intro as
  induction as with
  | nil => intro f; unfold mkAppN; dkA
  | cons a as ih => intro f; unfold mkAppN; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_mkAppN)

/-- `targetPiDomsWith` is structural on the variable list; each step reads a binder
and instantiates it. -/
theorem dk_targetPiDomsWith :
    ∀ (xs : List Handle) (e : Handle), DK (@targetPiDomsWith RState T.I xs e) := by
  intro xs
  induction xs with
  | nil => intro e; unfold targetPiDomsWith; dkA
  | cons x xs ih => intro e; unfold targetPiDomsWith; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_targetPiDomsWith)

/-! ## The generated binders -/

/-- `classBinder` is `fvarTypeD`. -/
theorem dk_classBinder (x : Handle) : DK (@classBinder RState T.I x) := by
  unfold classBinder; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_classBinder)

/-- `ClassGen.binder` is `fvarTypeD`. -/
theorem dk_binder (g : ClassGen) (x : Handle) : DK (@ClassGen.binder RState T.I g x) := by
  unfold ClassGen.binder; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_binder)

/-- `ClassGen.slotVar`: two interns. -/
theorem dk_slotVar (g : ClassGen) (s : Nat) : DK (@ClassGen.slotVar RState T.I g s) := by
  unfold ClassGen.slotVar; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_slotVar)

/-- `ClassGen.motVar` is the slot variable of the class's motive slot. -/
theorem dk_motVar (g : ClassGen) (c : Nat) : DK (@ClassGen.motVar RState T.I g c) := by
  unfold ClassGen.motVar; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_motVar)

/-- `ClassGen.major`: the class's index telescope and major domain. -/
theorem dk_major
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DK (@instPisWith RState T.I ds ty))
    (h_opf : ∀ (n : Nat) (e : Handle) (i : Nat), DK (@openPisAtFvarsF RState T.I n e i))
    (g : ClassGen) (c d : Nat) : DK (@ClassGen.major RState T.I g c d) := by
  unfold ClassGen.major; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_major)

/-- `ClassGen.motiveTy`: the major's telescope closed over a sort. -/
theorem dk_motiveTy
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DK (@instPisWith RState T.I ds ty))
    (h_opf : ∀ (n : Nat) (e : Handle) (i : Nat), DK (@openPisAtFvarsF RState T.I n e i))
    (g : ClassGen) (c d : Nat) : DK (@ClassGen.motiveTy RState T.I g c d) := by
  unfold ClassGen.motiveTy; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_motiveTy)

/-- `ClassGen.ihParts`: a recursive field's hypothesis telescope and index arguments. -/
theorem dk_ihParts
    (h_opf : ∀ (n : Nat) (e : Handle) (i : Nat), DK (@openPisAtFvarsF RState T.I n e i))
    (h_gaa : ∀ (fuel : Nat) (e : Handle), DK (@getAppArgs RState T.I fuel e))
    (g : ClassGen) (t tele : Nat) (w : Handle) (d : Nat) :
    DK (@ClassGen.ihParts RState T.I g t tele w d) := by
  unfold ClassGen.ihParts; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_ihParts)

/-- The inductive hypotheses of a minor premise, one per recursive field, by induction
on the list of recursive fields. -/
theorem dk_ihsGo
    (h_opf : ∀ (n : Nat) (e : Handle) (i : Nat), DK (@openPisAtFvarsF RState T.I n e i))
    (h_gaa : ∀ (fuel : Nat) (e : Handle), DK (@getAppArgs RState T.I fuel e))
    (g : ClassGen) (x : ClassCtor) (d : Nat) (ws fvs : List Handle) :
    ∀ (recs : List (Nat × Nat × Nat)) (l : Nat),
      DK (@ClassGen.minorTy.ihsGo RState T.I g x d ws fvs l recs) := by
  intro recs
  induction recs with
  | nil => intro l; unfold ClassGen.minorTy.ihsGo; dkA
  | cons r rest ih =>
    intro l
    obtain ⟨i, t, tele⟩ := r
    unfold ClassGen.minorTy.ihsGo
    dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_ihsGo)

/-- `ClassGen.minorTy`: a constructor's minor premise. -/
theorem dk_minorTy
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DK (@instPisWith RState T.I ds ty))
    (h_opf : ∀ (n : Nat) (e : Handle) (i : Nat), DK (@openPisAtFvarsF RState T.I n e i))
    (h_gaa : ∀ (fuel : Nat) (e : Handle), DK (@getAppArgs RState T.I fuel e))
    (g : ClassGen) (c : Nat) (x : ClassCtor) (d : Nat) :
    DK (@ClassGen.minorTy RState T.I g c x d) := by
  unfold ClassGen.minorTy; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_minorTy)

/-! ## The row -/

/-- The slots of the stream, by induction on the slot list. -/
theorem dk_slotsGo
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DK (@instPisWith RState T.I ds ty))
    (h_opf : ∀ (n : Nat) (e : Handle) (i : Nat), DK (@openPisAtFvarsF RState T.I n e i))
    (h_gaa : ∀ (fuel : Nat) (e : Handle), DK (@getAppArgs RState T.I fuel e))
    (g : ClassGen) :
    ∀ (sls : List ClassSlot) (s : Nat), DK (@ClassGen.prefixBinders.slotsGo RState T.I g s sls) := by
  intro sls
  induction sls with
  | nil => intro s; unfold ClassGen.prefixBinders.slotsGo; dkA
  | cons sl sls ih => intro s; unfold ClassGen.prefixBinders.slotsGo; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_slotsGo)

/-- **The row.** `ClassGen.prefixBinders` keeps the three declaration
numbers: the parameters' binders, then every slot of the stream. -/
theorem dk_prefixBinders
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DK (@instPisWith RState T.I ds ty))
    (h_opf : ∀ (n : Nat) (e : Handle) (i : Nat), DK (@openPisAtFvarsF RState T.I n e i))
    (h_gaa : ∀ (fuel : Nat) (e : Handle), DK (@getAppArgs RState T.I fuel e))
    (g : ClassGen) : DK (@ClassGen.prefixBinders RState T.I g) := by
  unfold ClassGen.prefixBinders; dkA

/-- The row in the form a caller reads it: an accepting run of `prefixBinders` leaves `decl`, `natRes` and
`strRes` as it found them. -/
theorem prefix_binders_decl
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DK (@instPisWith RState T.I ds ty))
    (h_opf : ∀ (n : Nat) (e : Handle) (i : Nat), DK (@openPisAtFvarsF RState T.I n e i))
    (h_gaa : ∀ (fuel : Nat) (e : Handle), DK (@getAppArgs RState T.I fuel e))
    {g : ClassGen} {σ σ' : RState} {v : Option (List Handle)}
    (h : @ClassGen.prefixBinders RState T.I g σ = .ok (v, σ')) : DeclFlags σ.store σ'.store :=
  dk_prefixBinders T h_ipw h_opf h_gaa g σ v σ' h

end ConLecheX86.Prove.F11.Drv.DeclKeepPB
