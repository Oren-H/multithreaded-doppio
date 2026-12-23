import ConLecheX86.Prove.F11.BelowKeep.Defeq
import ConLecheX86.F2.Models.Bodies

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot
open ConLecheX86.Prove.F11.BelowKeep.M3c
open ConLecheX86.Prove.F11.BelowKeep.Infer
open ConLecheX86.Prove.F11.BelowKeep.M3a
open ConLecheX86.Prove.F11.BelowKeep.M3aShared
open ConLecheX86.Prove.F11.BelowKeep.PropPW
open ConLecheX86.Prove.F11.BelowKeep.Iota
open ConLecheX86.Prove.F11.BelowKeep.WhnfCore
open ConLecheX86.Prove.F11.BelowKeep.Defeq

namespace ConLecheX86.F2.Prove.F11.KeepU5

/-! ## The generic chain, for any proof-irrelevance test and lazy-delta step that extend the store -/

section Generic

variable {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
variable {PI : Nat → H → H → RM Bool} {LDS : Nat → H → H → RM DeltaStepH}
include hK

theorem kExtKeep_lazyDeltaReductionGH (hLDS : ∀ d a b, KExtKeep (LDS d a b)) (depth : Nat) : ∀ (n : Nat) (a b : H),
    KExtKeep (lazyDeltaReductionGH eager K fe LDS depth n a b) := by
  intro n
  induction n with
  | zero => intro a b; unfold lazyDeltaReductionGH; exact kExtKeep_throw _
  | succ n ih =>
    intro a b
    unfold lazyDeltaReductionGH
    refine kExtKeep_bind (kExtKeep_defeqOffsetH hK fe depth a b) (fun o => ?_)
    split
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_hasFvarH a)) (fun _ => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_hasFvarH b)) (fun _ => ?_)
      refine kExtKeep_bind ?_ (fun o₁ => ?_)
      · refine kExtKeep_ite ?_ (kExtKeep_pure _)
        exact kExtKeep_reduceNatH hK _ _ _
      · split
        · exact kExtKeep_bind (hK.defeq _ _ _) (fun _ => kExtKeep_pure _)
        · refine kExtKeep_bind ?_ (fun o₂ => ?_)
          · refine kExtKeep_ite ?_ (kExtKeep_pure _)
            exact kExtKeep_reduceNatH hK _ _ _
          · split
            · exact kExtKeep_bind (hK.defeq _ _ _) (fun _ => kExtKeep_pure _)
            · refine kExtKeep_bind (hLDS depth _ _) (fun st => ?_)
              split
              · exact ih _ _
              · exact kExtKeep_pure _
              · exact kExtKeep_pure _
              · exact kExtKeep_pure _

theorem kExtKeep_lazyDeltaProjReductionGH (hLDS : ∀ d a b, KExtKeep (LDS d a b)) (depth : Nat) (sn : H) (i : Nat) : ∀ (n : Nat) (a b : H),
    KExtKeep (lazyDeltaProjReductionGH K fe LDS depth sn i n a b) := by
  intro n
  induction n with
  | zero => intro a b; unfold lazyDeltaProjReductionGH; exact kExtKeep_throw _
  | succ n ih =>
    intro a b
    unfold lazyDeltaProjReductionGH
    refine kExtKeep_bind (hLDS depth a b) (fun st => ?_)
    split
    · exact ih _ _
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (kExtKeep_reduceProjCoreH _ _ _ _) (fun o => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_reduceProjCoreH _ _ _ _) (fun o' => ?_)
        split
        · exact hK.defeq _ _ _
        · exact hK.defeq _ _ _
      · exact hK.defeq _ _ _
    · refine kExtKeep_bind (kExtKeep_reduceProjCoreH _ _ _ _) (fun o => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_reduceProjCoreH _ _ _ _) (fun o' => ?_)
        split
        · exact hK.defeq _ _ _
        · exact hK.defeq _ _ _
      · exact hK.defeq _ _ _

theorem kExtKeep_defeqProjPairGH (hLDS : ∀ d a b, KExtKeep (LDS d a b)) (depth : Nat) (a b : H) :
    KExtKeep (defeqProjPairGH K fe LDS depth a b) := by
  unfold defeqProjPairGH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE a)) (fun va => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE b)) (fun vb => ?_)
  split
  · refine kExtKeep_ite ?_ (kExtKeep_pure _)
    exact kExtKeep_lazyDeltaProjReductionGH hK fe hLDS depth _ _ _ _ _
  · exact kExtKeep_pure _

theorem kExtKeep_defeqLazyGH (hPI : ∀ d a b, KExtKeep (PI d a b)) (hLDS : ∀ d a b, KExtKeep (LDS d a b)) (depth : Nat) (a b : H) :
    KExtKeep (defeqLazyGH eager K fe PI LDS depth a b) := by
  unfold defeqLazyGH
  refine kExtKeep_bind (kExtKeep_quickDefEqH hK depth a b) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (hPI depth a b) (fun _ => ?_)
    refine kExtKeep_ite (kExtKeep_pure _) ?_
    refine kExtKeep_bind (hK.whnfCore _ _ _) (fun a' => ?_)
    refine kExtKeep_bind (hK.whnfCore _ _ _) (fun b' => ?_)
    refine kExtKeep_bind (kExtKeep_quickDefEqH hK depth a' b') (fun o' => ?_)
    split
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (kExtKeep_lazyDeltaReductionGH hK eager fe hLDS depth _ a' b') (fun r => ?_)
      split
      · exact kExtKeep_pure _
      · refine kExtKeep_bind (kExtKeep_defeqProjPairGH hK fe hLDS depth _ _) (fun _ => ?_)
        refine kExtKeep_ite (kExtKeep_pure _) ?_
        refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_headIsProjH _)) (fun _ => ?_)
        refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_headIsProjH _)) (fun _ => ?_)
        refine kExtKeep_ite (kExtKeep_defeqStuckH hK eager fe depth _ _) ?_
        refine kExtKeep_bind (hK.whnfCore _ _ _) (fun a₂ => ?_)
        refine kExtKeep_bind (hK.whnfCore _ _ _) (fun b₂ => ?_)
        refine kExtKeep_ite (kExtKeep_defeqStuckH hK eager fe depth _ _) ?_
        exact hK.defeq _ _ _

theorem kExtKeep_defeqBodyGH (hPI : ∀ d a b, KExtKeep (PI d a b)) (hLDS : ∀ d a b, KExtKeep (LDS d a b)) (depth : Nat) (a b : H) :
    KExtKeep (defeqBodyGH eager K fe PI LDS depth a b) := by
  unfold defeqBodyGH
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_ctorTargetForH fe eager a b))
    (fun o => ?_)
  split
  · refine kExtKeep_bind (hK.whnf _ _) (fun w => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_ctorHeadAgainstH fe _ _))
      (fun o' => ?_)
    split
    · exact kExtKeep_defeqLazyGH hK eager fe hPI hLDS depth _ _
    · exact kExtKeep_pure _
    · exact kExtKeep_defeqLazyGH hK eager fe hPI hLDS depth a b
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_ctorTargetForH fe eager b a))
      (fun o => ?_)
    split
    · refine kExtKeep_bind (hK.whnf _ _) (fun w => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_ctorHeadAgainstH fe _ _))
        (fun o' => ?_)
      split
      · exact kExtKeep_defeqLazyGH hK eager fe hPI hLDS depth _ _
      · exact kExtKeep_pure _
      · exact kExtKeep_defeqLazyGH hK eager fe hPI hLDS depth a b
    · exact kExtKeep_defeqLazyGH hK eager fe hPI hLDS depth a b

end Generic

theorem kExtKeep_propIrrelSH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat) (a b : H) :
    KExtKeep (propIrrelSH K fe depth a b) := by
  unfold propIrrelSH
  refine kExtKeep_bind (kExtKeep_proofPWLH fe a) (fun _ => ?_)
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_proofPWLH fe b) (fun _ => ?_)
  dconeB hK

/-- `fusedTermH`: `v` itself, the λ body peeled against the arguments (`betaPeelH`), or `v a1 .. ak`
(`Red.mkAppN`). -/
theorem kExtKeep_fusedTermH (v : H) (args : List H) : KExtKeep (fusedTermH v args) := by
  unfold fusedTermH
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE v)) (fun w => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_betaPeelH _ _ _ _) (fun st => ?_)
      split
      · exact kExtKeep_pure _
      · exact kExtKeep_pure _
    · exact kExtKeep_Red_mkAppN _ _

theorem kExtKeep_unfoldWhnfCH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat) (e : H) :
    KExtKeep (unfoldWhnfCH K fe depth e) := by
  unfold unfoldWhnfCH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn e)) (fun hd => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE hd)) (fun v => ?_)
  split
  · refine kExtKeep_bind (by first
      | exact kExtKeep_of_stateSame (kStateSame_Red_findC fe _)
      | exact kExtKeep_of_stateSame (kStateSame_findC fe _)) (fun o => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_lsLen _)) (fun n => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_constValH fe kExtKeep_instLevelParamsH hd) (fun v' => ?_)
        refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appArgs e)) (fun args => ?_)
        refine kExtKeep_bind (kExtKeep_fusedTermH v' args) (fun a => ?_)
        exact kExtKeep_bind (hK.whnfCore _ _ _) (fun _ => kExtKeep_pure _)
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

theorem kExtKeep_unfoldFusedH (fe : EnvV) (e : H) :
    KExtKeep (unfoldFusedH fe e) := by
  unfold unfoldFusedH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn e)) (fun hd => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE hd)) (fun v => ?_)
  split
  · refine kExtKeep_bind (by first
      | exact kExtKeep_of_stateSame (kStateSame_Red_findC fe _)
      | exact kExtKeep_of_stateSame (kStateSame_findC fe _)) (fun o => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_lsLen _)) (fun n => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_constValH fe kExtKeep_instLevelParamsH hd) (fun v' => ?_)
        refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appArgs e)) (fun args => ?_)
        refine kExtKeep_bind (kExtKeep_fusedTermH v' args) (fun a => ?_)
        exact kExtKeep_pure _
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

/-- `whnfLoopFH` (the loop of `whnf` with the fused unfolding): the proof of `kExtKeep_whnfLoopH`. -/
theorem kExtKeep_whnfLoopFH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat) :
    ∀ (n : Nat) (e : H), KExtKeep (whnfLoopFH K fe depth n e)
  | 0, _ => by unfold whnfLoopFH; exact kExtKeep_throw _
  | n + 1, e => by
    unfold whnfLoopFH
    refine kExtKeep_bind (hK.whnfCore false depth e) (fun e1 => ?_)
    refine kExtKeep_bind (kExtKeep_reduceNatH hK fe depth e1) (fun o => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_isLitH _)) (fun b => ?_)
      split
      · exact kExtKeep_pure _
      · exact kExtKeep_whnfLoopFH hK fe depth n _
    · refine kExtKeep_bind (kExtKeep_unfoldFusedH fe e1) (fun o2 => ?_)
      split
      · exact kExtKeep_whnfLoopFH hK fe depth n _
      · exact kExtKeep_pure _

/-- **The body of `whnf`** with the fused unfolding, given the knot one level down. -/
theorem kExtKeep_whnfBodyFH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool)
    (depth : Nat) (e : H) : KExtKeep (whnfBodyFH fe eager K depth e) := by
  unfold whnfBodyFH
  exact kExtKeep_whnfLoopFH hK fe depth _ e

theorem kExtKeep_lazyDeltaStepFH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KExtKeep (lazyDeltaStepFH eager K fe depth a b) := by
  unfold lazyDeltaStepFH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_unfoldableHeadH fe a)) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_unfoldableHeadH fe b)) (fun _ => ?_)
  repeat' (first
    | dleafB
    | with_reducible (first
       | exact kExtKeep_unfoldWhnfCH hK _ _ _
       | exact kExtKeep_tryUnfoldProjAppH hK _ _
       | exact kExtKeep_Red_strOfListExpandH _ _ _
       | exact kExtKeep_deltaQuickH hK _ _ _
       | exact kExtKeep_defeqSpineH hK _ _ _ _ _)
    | with_reducible (refine kExtKeep_ite ?_ ?_)
    | with_reducible (refine kExtKeep_bind ?_ (fun _ => ?_))
    | split)

/-! ## The `defeq` field of `m3BodiesU5` -/

theorem kExtKeep_defeqU5 (fe : EnvV) :
    ∀ e K, KnotKeepsX K → ∀ d a b, KExtKeep ((m3BodiesU5 fe).defeq e K d a b) := by
  intro e K hK d a b
  show KExtKeep (defeqBodyBG (fun _ k => propIrrelSH k fe) (fun eager k => lazyDeltaStepFH eager k fe) fe e K d a b)
  unfold defeqBodyBG
  exact kExtKeep_defeqBodyGH hK e fe (fun d a b => kExtKeep_propIrrelSH hK fe d a b)
    (fun d a b => kExtKeep_lazyDeltaStepFH hK e fe d a b) d a b

end ConLecheX86.F2.Prove.F11.KeepU5
