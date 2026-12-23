import ConLecheX86.F2.Compose.Values.LazyBodyKeeps
import ConLecheX86.F2.Models.Head.DefeqW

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

open ConLecheX86.Link.Head

/-! ## The unfolding with a limit -/

theorem kDeclKeep_peelTo : ∀ (n : Nat) (t : H) (e : Nat), KDeclKeep (peelTo n t e)
  | 0, _, _ => by unfold peelTo; exact kDeclKeep_pure _
  | n + 1, t, e => by
    unfold peelTo
    refine kDeclKeep_bind (by first
      | exact kDeclKeep_of_stateSame (kStateSame_viewE t)
      | exact kDeclKeep_of_stateSame (kStateSame_Red_view t)) (fun v => ?_)
    split
    · exact kDeclKeep_peelTo n _ _
    · exact kDeclKeep_pure _

theorem kDeclKeep_linkC (fe : EnvV) (n : H) : KDeclKeep (linkC fe n) := by
  unfold linkC; exact kDeclKeep_of_stateSame (kStateSame_get_pure _)

theorem kDeclKeep_lbrM (h : H) : KDeclKeep (lbrM h) := by unfold lbrM; exact kDeclKeep_of_stateSame (kStateSame_get_pure _)

theorem kDeclKeep_hasLPM (h : H) : KDeclKeep (hasLPM h) := by unfold hasLPM; exact kDeclKeep_of_stateSame (kStateSame_get_pure _)

theorem kDeclKeep_coreLook (fe : EnvV) (lim : Option Nat) (t : H) : KDeclKeep (coreLook fe lim t) := by
  unfold coreLook
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE t)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appFn _)) (fun h => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE _)) (fun w => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_linkC fe _) (fun o => ?_)
      split <;> exact kDeclKeep_pure _
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

theorem kDeclKeep_rawBodyH (fe : EnvV) (n e : H) (args : List H) : KDeclKeep (rawBodyH fe n e args) := by
  unfold rawBodyH
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_linkC fe _) (fun o => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_hasLPM _) (fun _ => ?_)
    refine kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => ?_)
    refine kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => ?_)
    refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE _)) (fun v => ?_)
    split <;> exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

section Unfold

variable {K : KnotH} (hK : KnotKeeps K) (C : EnvV → Bool → KnotH → WmFns) (fe : EnvV) (eager : Bool)
  (hW : ∀ d lim t L args i, KDeclKeep (wmCoreH (wmPc C fe eager K d lim) t L args i))
include hK hW

theorem kDeclKeep_unfoldGoH (d : Nat) (lim : Option Nat) (e v L b : H) (args : List H) {inst : H → Nat → RM H} (hi : ∀ t i, KDeclKeep (inst t i)) :
    KDeclKeep (unfoldGoH C fe eager K d lim e v L b args inst) := by
  unfold unfoldGoH
  refine kDeclKeep_bind (kDeclKeep_peelTo _ _ _) (fun ti => ?_)
  have hgo : KDeclKeep (do
      let v ← inst ti.1 ti.2
      let a ← Red.mkAppRange v args.toArray ti.2 args.length
      let r ← K.whnfCore true d a
      pure (r, 0)) :=
    kDeclKeep_bind (hi _ _) (fun _ => kDeclKeep_bind (kDeclKeep_Red_mkAppRange _ _ _ _) (fun _ => kDeclKeep_bind (hK.whnfCore _ _ _) (fun _ => kDeclKeep_pure _)))
  refine kDeclKeep_bind (kDeclKeep_coreLook fe _ _) (fun lk => ?_)
  refine kDeclKeep_ite ?_ hgo
  refine kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => ?_)
  refine kDeclKeep_ite ?_ hgo
  refine kDeclKeep_bind (hW _ _ _ _ _ _) (fun o => ?_)
  split
  · exact kDeclKeep_pure _
  · exact hgo

theorem kDeclKeep_unfoldValH (d : Nat) (lim : Option Nat) (e v : H) (args : List H) : KDeclKeep (unfoldValH C fe eager K d lim e v args) := by
  unfold unfoldValH
  have hplain : KDeclKeep (do
      let a ← Red.mkAppN v args
      let r ← K.whnfCore true d a
      pure (r, 0)) := kDeclKeep_bind (kDeclKeep_Red_mkAppN _ _) (fun _ => kDeclKeep_bind (hK.whnfCore _ _ _) (fun _ => kDeclKeep_pure _))
  split
  · exact hplain
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE v)) (fun w => ?_)
    split
    · exact kDeclKeep_unfoldGoH hK C fe eager hW d lim e _ 0 _ _ (fun t i => kDeclKeep_Red_instRevRange _ _ _ _ _)
    · exact hplain

theorem kDeclKeep_unfoldConstH {lr : H → H → Array H → RM H} (hlr : ∀ L t args, KDeclKeep (lr L t args)) (hask : ∀ h, KDeclKeep ((C fe eager K).askRaw h))
    (d : Nat) (lim : Option Nat) (e hd n : H) (args : List H) : KDeclKeep (unfoldConstH C fe eager K lr d lim e hd n args) := by
  unfold unfoldConstH
  have hcopy : KDeclKeep (do
      let v ← constValH fe hd
      unfoldValH C fe eager K d none e v args) :=
    kDeclKeep_bind (kDeclKeep_constValH fe kDeclKeep_instLevelParamsH hd) (fun _ => kDeclKeep_unfoldValH hK C fe eager hW _ _ _ _ _)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (by unfold probeConstVal; exact kStateSame_get_pure _)) (fun o => ?_)
  split
  · exact kDeclKeep_unfoldValH hK C fe eager hW _ _ _ _ _
  · refine kDeclKeep_bind (kDeclKeep_rawBodyH fe _ _ _) (fun o => ?_)
    split
    · exact kDeclKeep_bind (hask _) (fun _ => kDeclKeep_ite (kDeclKeep_unfoldGoH hK C fe eager hW _ _ _ _ _ _ _ (fun _ _ => hlr _ _ _)) hcopy)
    · exact hcopy

/-- **`unfoldLimH`.** -/
theorem kDeclKeep_unfoldLimH {lr : H → H → Array H → RM H} (hlr : ∀ L t args, KDeclKeep (lr L t args)) (hask : ∀ h, KDeclKeep ((C fe eager K).askRaw h))
    (d : Nat) (lim : Option Nat) (e : H) : KDeclKeep (unfoldLimH C fe eager K lr d lim e) := by
  unfold unfoldLimH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appFn e)) (fun hd => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE hd)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (by first
      | exact kDeclKeep_of_stateSame (kStateSame_Red_findC fe _)
      | exact kDeclKeep_of_stateSame (kStateSame_findC fe _)) (fun o => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_lsLen _)) (fun _ => ?_)
      refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appArgs e)) (fun args => ?_)
      exact kDeclKeep_bind (kDeclKeep_unfoldConstH hK C fe eager hW hlr hask _ _ _ _ _ _) (fun _ => kDeclKeep_pure _)
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

/-- **The loop on the head machine.** -/
theorem kDeclKeep_lazyLoopW {lr : EnvV → H → H → Array H → RM H} (hlr : ∀ L t args, KDeclKeep (lr fe L t args)) (hask : ∀ h, KDeclKeep ((C fe eager K).askRaw h))
    (d : Nat) (a b : H) : KDeclKeep (lazyLoopW C fe eager K lr d a b) := by
  unfold lazyLoopW
  exact kDeclKeep_lazyLoopH hK eager fe _ (fun d lim e => kDeclKeep_unfoldLimH hK C fe eager hW hlr hask d lim e) d _ a b

end Unfold

/-! ## The projection loop's step -/

set_option maxHeartbeats 2000000 in
/-- **`lazyDeltaStepUH`.** -/
theorem kDeclKeep_lazyDeltaStepUH {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV) {UW : Nat → Option Nat → H → RM (Option (H × Nat))}
    (hUW : ∀ d lim e, KDeclKeep (UW d lim e)) (depth : Nat) (a b : H) : KDeclKeep (lazyDeltaStepUH eager K fe UW depth a b) := by
  unfold lazyDeltaStepUH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_unfoldableHeadH fe a)) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_unfoldableHeadH fe b)) (fun _ => ?_)
  have hq : ∀ x y, KDeclKeep (deltaQuickH K depth x y) := fun x y => kDeclKeep_deltaQuickH hK depth x y
  have h1 : ∀ e (f : H → RM DeltaStepH), (∀ x, KDeclKeep (f x)) → KDeclKeep (do
      match ← UW depth none e with
      | some (x, _) => f x
      | none => pure .unknown) := fun e f hf => kDeclKeep_bind (hUW _ _ _) (fun o => by split <;> first | exact hf _ | exact kDeclKeep_pure _)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (kDeclKeep_Red_strOfListExpandH _ _ _) (fun o => ?_)
    split
    · exact hq _ _
    · refine kDeclKeep_bind (kDeclKeep_tryUnfoldProjAppH hK _ _) (fun o' => ?_)
      split
      · exact hq _ _
      · exact h1 _ _ (fun _ => hq _ _)
  · refine kDeclKeep_bind (kDeclKeep_Red_strOfListExpandH _ _ _) (fun o => ?_)
    split
    · exact hq _ _
    · refine kDeclKeep_bind (kDeclKeep_tryUnfoldProjAppH hK _ _) (fun o' => ?_)
      split
      · exact hq _ _
      · exact h1 _ _ (fun _ => hq _ _)
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_headHintH fe a)) (fun ha => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_headHintH fe b)) (fun hb => ?_)
    refine kDeclKeep_ite (h1 _ _ (fun _ => hq _ _)) ?_
    refine kDeclKeep_ite (h1 _ _ (fun _ => hq _ _)) ?_
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_sameConstHeadsH a b)) (fun same => ?_)
    refine kDeclKeep_bind (kDeclKeep_ite (kDeclKeep_defeqSpineH hK _ _ _ _ _) (kDeclKeep_pure _)) (fun c => ?_)
    refine kDeclKeep_ite (kDeclKeep_pure _) ?_
    refine kDeclKeep_bind (hUW _ _ _) (fun o => ?_)
    split
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (hUW _ _ _) (fun o' => ?_)
      split
      · exact kDeclKeep_pure _
      · exact hq _ _

/-! ## The comparison's body -/

/-- **`defeqBodyW`.** -/
theorem kDeclKeep_defeqBodyW {K : KnotH} (hK : KnotKeeps K) (C : EnvV → Bool → KnotH → WmFns) (fe : EnvV) (eager : Bool)
    (hW : ∀ d lim t L args i, KDeclKeep (wmCoreH (wmPc C fe eager K d lim) t L args i)) {lr : EnvV → H → H → Array H → RM H}
    (hlr : ∀ L t args, KDeclKeep (lr fe L t args)) (hask : ∀ h, KDeclKeep ((C fe eager K).askRaw h)) (d : Nat) (a b : H) : KDeclKeep (defeqBodyW C lr fe eager K d a b) := by
  unfold defeqBodyW defeqBodyLB
  exact kDeclKeep_defeqBodyLH hK eager fe (fun d a b => kDeclKeep_defeqLazyLH hK eager fe (fun d a b => kDeclKeep_propIrrelSH hK fe d a b)
    (fun d a b => kDeclKeep_lazyDeltaStepUH hK eager fe (fun d lim e => kDeclKeep_unfoldLimH hK C fe eager hW hlr hask d lim e) d a b)
    (fun d a b => kDeclKeep_lazyLoopW hK C fe eager hW hlr hask d a b) d a b) d a b

end ConLecheX86.F2.Compose.Values.KeepsU5
