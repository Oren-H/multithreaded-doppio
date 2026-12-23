import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.M4b.GenRec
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

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepPB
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

variable (T : TierI)

theorem dkx_viewFVarTy (h : Handle) : DKX (@viewFVarTy RState T.I h) := by
  unfold viewFVarTy; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.Shared.dkx_viewFVarTy)

/-- `zeroLevel` is one level intern. -/
theorem dkx_zeroLevel : DKX (@zeroLevel RState T.I) := by
  unfold zeroLevel; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.IotaRead.dkr_zeroLevel)

/-- `fvarTypeD`: a tag read, the annotation, or the dangling failure. -/
theorem dkx_fvarTypeD (h : Handle) : DKX (@fvarTypeD RState T.I h) := by
  unfold fvarTypeD; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.Shared.dkx_fvarTypeD)

/-- `exprGetD`: the element, or one interned `.bvar 0`. -/
theorem dkx_exprGetD (xs : List Handle) (i : Nat) : DKX (@exprGetD RState T.I xs i) := by
  unfold exprGetD; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.IotaRead.dkr_exprGetD)

/-- `targetMajorDefault` is one empty level-list intern. -/
theorem dkx_targetMajorDefault : DKX (@targetMajorDefault RState T.I) := by
  unfold targetMajorDefault pinEmptyLevels; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetMajorDefault)

/-- `targetMajorAt`: the class at `c`, else the default. -/
theorem dkx_targetMajorAt (ms : List TargetMajor) (c : Nat) : DKX (@targetMajorAt RState T.I ms c) := by
  unfold targetMajorAt; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetMajorAt)

/-! ## The two list walks -/

/-- `mkAppN` is structural on the argument list; each step is one `.app` intern. -/
theorem dkx_mkAppN : ∀ (as : List Handle) (f : Handle), DKX (@mkAppN RState T.I f as) := by
  intro as
  induction as with
  | nil => intro f; unfold mkAppN; dkY
  | cons a as ih => intro f; unfold mkAppN; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.Replace.dkx_mkAppN)

/-- `targetPiDomsWith` is structural on the variable list; each step reads a binder
and instantiates it. -/
theorem dkx_targetPiDomsWith :
    ∀ (xs : List Handle) (e : Handle), DKX (@targetPiDomsWith RState T.I xs e) := by
  intro xs
  induction xs with
  | nil => intro e; unfold targetPiDomsWith; dkY
  | cons x xs ih => intro e; unfold targetPiDomsWith; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetPiDomsWith)

/-! ## The generated binders -/

/-- `classBinder` is `fvarTypeD`. -/
theorem dkx_classBinder (x : Handle) : DKX (@classBinder RState T.I x) := by
  unfold classBinder; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classBinder)

/-- `ClassGen.binder` is `fvarTypeD`. -/
theorem dkx_binder (g : ClassGen) (x : Handle) : DKX (@ClassGen.binder RState T.I g x) := by
  unfold ClassGen.binder; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_binder)

/-- `ClassGen.slotVar`: two interns. -/
theorem dkx_slotVar (g : ClassGen) (s : Nat) : DKX (@ClassGen.slotVar RState T.I g s) := by
  unfold ClassGen.slotVar; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_slotVar)

/-- `ClassGen.motVar` is the slot variable of the class's motive slot. -/
theorem dkx_motVar (g : ClassGen) (c : Nat) : DKX (@ClassGen.motVar RState T.I g c) := by
  unfold ClassGen.motVar; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_motVar)

/-- `ClassGen.major`: the class's index telescope and major domain. -/
theorem dkx_major
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DKX (@instPisWith RState T.I ds ty))
    (h_opf : ∀ (n : Nat) (e : Handle) (i : Nat), DKX (@openPisAtFvarsF RState T.I n e i))
    (g : ClassGen) (c d : Nat) : DKX (@ClassGen.major RState T.I g c d) := by
  unfold ClassGen.major; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_major)

/-- `ClassGen.motiveTy`: the major's telescope closed over a sort. -/
theorem dkx_motiveTy
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DKX (@instPisWith RState T.I ds ty))
    (h_opf : ∀ (n : Nat) (e : Handle) (i : Nat), DKX (@openPisAtFvarsF RState T.I n e i))
    (g : ClassGen) (c d : Nat) : DKX (@ClassGen.motiveTy RState T.I g c d) := by
  unfold ClassGen.motiveTy; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_motiveTy)

/-- `ClassGen.ihParts`: a recursive field's hypothesis telescope and index arguments. -/
theorem dkx_ihParts
    (h_opf : ∀ (n : Nat) (e : Handle) (i : Nat), DKX (@openPisAtFvarsF RState T.I n e i))
    (h_gaa : ∀ (fuel : Nat) (e : Handle), DKX (@getAppArgs RState T.I fuel e))
    (g : ClassGen) (t tele : Nat) (w : Handle) (d : Nat) :
    DKX (@ClassGen.ihParts RState T.I g t tele w d) := by
  unfold ClassGen.ihParts; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_ihParts)

/-- The inductive hypotheses of a minor premise, one per recursive field, by induction
on the list of recursive fields. -/
theorem dkx_ihsGo
    (h_opf : ∀ (n : Nat) (e : Handle) (i : Nat), DKX (@openPisAtFvarsF RState T.I n e i))
    (h_gaa : ∀ (fuel : Nat) (e : Handle), DKX (@getAppArgs RState T.I fuel e))
    (g : ClassGen) (x : ClassCtor) (d : Nat) (ws fvs : List Handle) :
    ∀ (recs : List (Nat × Nat × Nat)) (l : Nat),
      DKX (@ClassGen.minorTy.ihsGo RState T.I g x d ws fvs l recs) := by
  intro recs
  induction recs with
  | nil => intro l; unfold ClassGen.minorTy.ihsGo; dkY
  | cons r rest ih =>
    intro l
    obtain ⟨i, t, tele⟩ := r
    unfold ClassGen.minorTy.ihsGo
    dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_ihsGo)

/-- `ClassGen.minorTy`: a constructor's minor premise. -/
theorem dkx_minorTy
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DKX (@instPisWith RState T.I ds ty))
    (h_opf : ∀ (n : Nat) (e : Handle) (i : Nat), DKX (@openPisAtFvarsF RState T.I n e i))
    (h_gaa : ∀ (fuel : Nat) (e : Handle), DKX (@getAppArgs RState T.I fuel e))
    (g : ClassGen) (c : Nat) (x : ClassCtor) (d : Nat) :
    DKX (@ClassGen.minorTy RState T.I g c x d) := by
  unfold ClassGen.minorTy; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_minorTy)

/-! ## The row -/

/-- The slots of the stream, by induction on the slot list. -/
theorem dkx_slotsGo
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DKX (@instPisWith RState T.I ds ty))
    (h_opf : ∀ (n : Nat) (e : Handle) (i : Nat), DKX (@openPisAtFvarsF RState T.I n e i))
    (h_gaa : ∀ (fuel : Nat) (e : Handle), DKX (@getAppArgs RState T.I fuel e))
    (g : ClassGen) :
    ∀ (sls : List ClassSlot) (s : Nat), DKX (@ClassGen.prefixBinders.slotsGo RState T.I g s sls) := by
  intro sls
  induction sls with
  | nil => intro s; unfold ClassGen.prefixBinders.slotsGo; dkY
  | cons sl sls ih => intro s; unfold ClassGen.prefixBinders.slotsGo; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_slotsGo)

/-- **The row.** `ClassGen.prefixBinders` keeps the three declaration
numbers: the parameters' binders, then every slot of the stream. -/
theorem dkx_prefixBinders
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DKX (@instPisWith RState T.I ds ty))
    (h_opf : ∀ (n : Nat) (e : Handle) (i : Nat), DKX (@openPisAtFvarsF RState T.I n e i))
    (h_gaa : ∀ (fuel : Nat) (e : Handle), DKX (@getAppArgs RState T.I fuel e))
    (g : ClassGen) : DKX (@ClassGen.prefixBinders RState T.I g) := by
  unfold ClassGen.prefixBinders; dkY

/-- The row in the form a caller reads it: an accepting run of `prefixBinders` only grows the store and keeps
the node of every handle below the old top. -/
theorem prefix_binders_decl
    (h_ipw : ∀ (ds : List Handle) (ty : Handle), DKX (@instPisWith RState T.I ds ty))
    (h_opf : ∀ (n : Nat) (e : Handle) (i : Nat), DKX (@openPisAtFvarsF RState T.I n e i))
    (h_gaa : ∀ (fuel : Nat) (e : Handle), DKX (@getAppArgs RState T.I fuel e))
    {g : ClassGen} {σ σ' : RState} {v : Option (List Handle)}
    (h : @ClassGen.prefixBinders RState T.I g σ = .ok (v, σ')) : ExtTop σ.store σ'.store :=
  dkx_prefixBinders T h_ipw h_opf h_gaa g σ v σ' h

end ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepPB
