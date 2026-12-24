import ConLecheX86.Hand.Prove.F11.KnotKeepProjOne
import ConLecheX86.F2.Flush.Below.KnotKeepDefeqMk
import ConLecheX86.F2.Compose.Values.UnfoldLimKeeps
import ConLecheX86.F2.Models.Head.Bodies14
import ConLecheX86.F2.Compose.Values.HeadTyRawKeeps

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.KnotKeepM3c
open ConLecheX86.Prove.F11.KnotKeepInfer
open ConLecheX86.Prove.F11.KnotKeepM3a
open ConLecheX86.Prove.F11.KnotKeepM3aShared
open ConLecheX86.Prove.F11.KnotKeepPropPW
open ConLecheX86.Prove.F11.KnotKeepIota
open ConLecheX86.Prove.F11.KnotKeepWhnfCore
open ConLecheX86.Prove.F11.KnotKeepDefeq

namespace ConLecheX86.F2.Compose.Values.KeepsU5

open ConLecheX86.Link.Head ConLecheX86.Model.WhnfCoreH ConLecheX86.Hand.Model.ProjLazy

/-! ## The routines that the machine calls -/

/-- **What the routines beside the knot's must give**: every one of them keeps the declaration numbers. -/
structure FnsKeep (C : WmFns) : Prop where
  force : ∀ A i, KDeclKeep (C.force A i)
  inst : ∀ A t e, KDeclKeep (C.inst A t e)
  lv : ∀ t L, KDeclKeep (C.lv t L)
  lr : ∀ L t args, KDeclKeep (C.lr L t args)
  iota : ∀ d c us ci x, KDeclKeep (C.iota d c us ci x)
  iotaRec : ∀ d c us ci args, KDeclKeep (C.iotaRec d c us ci args)
  seenBy : ∀ h n, KDeclKeep (C.seenBy h n)
  askRaw : ∀ h, KDeclKeep (C.askRaw h)
  enter : KDeclKeep C.enter
  leave : KDeclKeep C.leave
  head : ∀ p d k, KDeclKeep (C.head p d k)
  apps : ∀ f xs, KDeclKeep (C.apps f xs)
  keepHead : ∀ p q, KDeclKeep (C.keepHead p q)

/-! ## Reads -/

theorem kDeclKeep_linkT (fe : EnvV) (n : H) : KDeclKeep (linkT fe n) := by
  unfold linkT; exact kDeclKeep_of_stateSame (kStateSame_get_pure _)

theorem kDeclKeep_view (t : H) : KDeclKeep (Red.view t) := kDeclKeep_of_stateSame (kStateSame_Red_view t)

theorem kDeclKeep_appFn (t : H) : KDeclKeep (Red.appFn t) := kDeclKeep_of_stateSame (kStateSame_Red_appFn t)

theorem kDeclKeep_lsLen (us : H) : KDeclKeep (Red.lsLen us) := kDeclKeep_of_stateSame (kStateSame_Red_lsLen us)

/-! ## The steps, an arm each -/

section Steps

variable {P : WmP}

theorem kDeclKeep_ctorField (fe : EnvV) (S : H) (i : Nat) (c us : H) (n : Nat) : KDeclKeep (ctorField fe S i c us n) := by
  unfold ctorField
  refine kDeclKeep_bind (kDeclKeep_linkC _ _) (fun o₁ => ?_)
  refine kDeclKeep_bind (kDeclKeep_linkC _ _) (fun o₂ => ?_)
  refine kDeclKeep_bind (kDeclKeep_linkT _ _) (fun o₃ => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_lsLen _) (fun _ => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => ?_)
    exact kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_pure _)
  · exact kDeclKeep_pure _

end Steps

/-- A relation between the first and the last state of every successful run is an admissible statement. -/
theorem admissible_keeps {α : Type} (R : RState → RState → Prop) : Lean.Order.admissible (fun m : RM α => Keeps R m) := by
  have h := RM.admissible_run (α := α) (fun σ _ σ' => R σ σ')
  have he : (fun f : RM α => ∀ σ v σ', f σ = .ok (v, σ') → R σ σ') = fun m : RM α => Keeps R m :=
    funext fun _ => propext ⟨fun h σ σ' v => h σ v σ', fun h σ v σ' => h σ σ' v⟩
  rwa [he] at h

theorem admissible_keeps1 {α A : Type} (R : RState → RState → Prop) : Lean.Order.admissible (fun f : A → RM α => ∀ a, Keeps R (f a)) :=
  Lean.Order.admissible_pi_apply (P := fun _ (m : RM α) => Keeps R m) (fun _ => admissible_keeps R)

theorem admissible_keeps2 {α A B : Type} (R : RState → RState → Prop) :
    Lean.Order.admissible (fun f : A → B → RM α => ∀ a b, Keeps R (f a b)) :=
  Lean.Order.admissible_pi_apply (P := fun _ (g : B → RM α) => ∀ b, Keeps R (g b)) (fun _ => admissible_keeps1 R)

theorem admissible_keeps3 {α A B D : Type} (R : RState → RState → Prop) :
    Lean.Order.admissible (fun f : A → B → D → RM α => ∀ a b d, Keeps R (f a b d)) :=
  Lean.Order.admissible_pi_apply (P := fun _ (g : B → D → RM α) => ∀ b d, Keeps R (g b d)) (fun _ => admissible_keeps2 R)

/-! ## Projections, constructors, frames -/

section Frames

variable {P : WmP}

theorem kDeclKeep_rOpenRest (hC : FnsKeep P.C) (s : MS) (S : H) (i : Nat) (y : H) (e : Nat) : KDeclKeep (rOpenRest P s S i y e) := by
  unfold rOpenRest
  dsimp only
  have hb : KDeclKeep (P.C.inst s.A s.t s.e >>= fun p => (pure (Lab.pk, { s with A := p.2, t := p.1 }) : RM Next)) :=
    kDeclKeep_bind (hC.inst _ _ _) (fun _ => kDeclKeep_pure _)
  refine kDeclKeep_bind (kDeclKeep_appFn _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_view _) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appArgs _)) (fun args => ?_)
    refine kDeclKeep_bind (kDeclKeep_ctorField _ _ _ _ _ _) (fun o => ?_)
    split
    · refine kDeclKeep_ite (kDeclKeep_pure _) ?_
      split
      · exact kDeclKeep_pure _
      · exact kDeclKeep_throw _
    · exact hb
  · exact hb

/-! ## The ends, and one step -/

end Frames

/-! ## The runs -/

section Runs

variable {P : WmP} (hC : FnsKeep P.C) (hK : KnotKeeps P.k)
include hC hK

end Runs

/-! ## The bodies -/

section Bodies

variable (C : EnvV → Bool → KnotH → WmFns) (fe : EnvV) (eager : Bool) {K : KnotH} (hC : FnsKeep (C fe eager K)) (hK : KnotKeeps K)
include hC hK

end Bodies

/-! ## The knot -/

section Knot

variable (C : EnvV → Bool → KnotH → WmFns) (fe : EnvV) {lr : EnvV → H → H → Array H → RM H}
  (hC : ∀ eager K, KnotKeeps K → FnsKeep (C fe eager K)) (hlr : ∀ L t args, KDeclKeep (lr fe L t args))
  {F : RawFns} (hF : RawKeep F)
include hC hlr hF

end Knot

end ConLecheX86.F2.Compose.Values.KeepsU5
