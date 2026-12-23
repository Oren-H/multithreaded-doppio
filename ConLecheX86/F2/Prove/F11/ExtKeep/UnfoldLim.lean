import ConLecheX86.F2.Prove.F11.ExtKeep.LazyBody
import ConLecheX86.Hand.F2.Model2.CopyR

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep.Knot
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep
open ConLecheX86.Prove.F11.ExtKeep.M3c
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep.M3c

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.ExtKeep.Infer
open ConLecheX86.Prove.F11.ExtKeep.M3a
open ConLecheX86.Prove.F11.ExtKeep.M3aShared
open ConLecheX86.Prove.F11.ExtKeep.PropPW
open ConLecheX86.Prove.F11.ExtKeep.Iota
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Iota
open ConLecheX86.Prove.F11.ExtKeep.WhnfCore

namespace ConLecheX86.F2.Prove.F11.ExtKeep.Defeq
open_if_ns ConLecheX86.Prove.F11.ExtKeep.Defeq
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open ConLecheX86.Link.Head

/-! ## The unfolding with a limit -/

theorem kExtKeep_peelTo : ∀ (n : Nat) (t : H) (e : Nat), KExtKeep (peelTo n t e)
  | 0, _, _ => by unfold peelTo; exact kExtKeep_pure _
  | n + 1, t, e => by
    unfold peelTo
    refine kExtKeep_bind (by first
      | exact kExtKeep_of_stateSame (kStateSame_viewE t)
      | exact kExtKeep_of_stateSame (kStateSame_Red_view t)) (fun v => ?_)
    split
    · exact kExtKeep_peelTo n _ _
    · exact kExtKeep_pure _

theorem kExtKeep_linkC (fe : EnvV) (n : H) : KExtKeep (linkC fe n) := by
  unfold linkC; exact kExtKeep_of_stateSame (kStateSame_get_pure _)

theorem kExtKeep_lbrM (h : H) : KExtKeep (lbrM h) := by unfold lbrM; exact kExtKeep_of_stateSame (kStateSame_get_pure _)

theorem kExtKeep_hasLPM (h : H) : KExtKeep (hasLPM h) := by unfold hasLPM; exact kExtKeep_of_stateSame (kStateSame_get_pure _)

theorem kExtKeep_coreLook (fe : EnvV) (lim : Option Nat) (t : H) : KExtKeep (coreLook fe lim t) := by
  unfold coreLook
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE t)) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn _)) (fun h => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE _)) (fun w => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_linkC fe _) (fun o => ?_)
      split <;> exact kExtKeep_pure _
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

theorem kExtKeep_rawBodyH (fe : EnvV) (n e : H) (args : List H) : KExtKeep (rawBodyH fe n e args) := by
  unfold rawBodyH
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_linkC fe _) (fun o => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_hasLPM _) (fun _ => ?_)
    refine kExtKeep_bind (kExtKeep_lbrM _) (fun _ => ?_)
    refine kExtKeep_bind (kExtKeep_lbrM _) (fun _ => ?_)
    refine kExtKeep_ite ?_ (kExtKeep_pure _)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE _)) (fun v => ?_)
    split <;> exact kExtKeep_pure _
  · exact kExtKeep_pure _

section Unfold

variable (Lm : Lim2) {K : KnotH} (hK : KnotKeepsX K) (C : EnvV → Bool → KnotH → WmFns) (fe : EnvV) (eager : Bool)
  (hW : ∀ d lim t L args i, KExtKeep (wmCoreHF2 Lm (wmPc C fe eager K d lim) t L args i))
include hK hW

theorem kExtKeep_unfoldGoH (d : Nat) (lim : Option Nat) (e v L b : H) (args : List H) {inst : H → Nat → RM H} (hi : ∀ t i, KExtKeep (inst t i)) :
    KExtKeep (unfoldGoHF2 Lm C fe eager K d lim e v L b args inst) := by
  unfold unfoldGoHF2
  refine kExtKeep_bind (kExtKeep_peelTo _ _ _) (fun ti => ?_)
  have hgo : KExtKeep (do
      let v ← inst ti.1 ti.2
      let a ← Red.mkAppRangeF2 v args.toArray ti.2 args.length
      let r ← K.whnfCore true d a
      pure (r, 0)) :=
    kExtKeep_bind (hi _ _) (fun _ => kExtKeep_bind (M3a.kExtKeep_Red_mkAppRange _ _ _ _) (fun _ => kExtKeep_bind (hK.whnfCore _ _ _) (fun _ => kExtKeep_pure _)))
  refine kExtKeep_bind (kExtKeep_coreLook fe _ _) (fun lk => ?_)
  refine kExtKeep_ite ?_ hgo
  refine kExtKeep_bind (kExtKeep_lbrM _) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_lbrM _) (fun _ => ?_)
  refine kExtKeep_ite ?_ hgo
  refine kExtKeep_bind (hW _ _ _ _ _ _) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · exact hgo

theorem kExtKeep_unfoldValH (d : Nat) (lim : Option Nat) (e v : H) (args : List H) : KExtKeep (unfoldValHF2 Lm C fe eager K d lim e v args) := by
  unfold unfoldValHF2
  have hplain : KExtKeep (do
      let a ← Red.mkAppNF2 v args
      let r ← K.whnfCore true d a
      pure (r, 0)) := kExtKeep_bind (M3c.kExtKeep_Red_mkAppN _ _) (fun _ => kExtKeep_bind (hK.whnfCore _ _ _) (fun _ => kExtKeep_pure _))
  split
  · exact hplain
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE v)) (fun w => ?_)
    split
    · exact kExtKeep_unfoldGoH Lm hK C fe eager hW d lim e _ 0 _ _ (fun t i => M3c.kExtKeep_Red_instRevRange _ _ _ _ _)
    · exact hplain

theorem kExtKeep_unfoldConstH {lr : H → H → Array H → RM H} (hlr : ∀ L t args, KExtKeep (lr L t args)) (hask : ∀ h, KExtKeep ((C fe eager K).askRaw h))
    (d : Nat) (lim : Option Nat) (e hd n : H) (args : List H) : KExtKeep (unfoldConstHF2 Lm C fe eager K lr d lim e hd n args) := by
  unfold unfoldConstHF2
  have hcopy : KExtKeep (do
      let v ← constValHF2 fe hd
      unfoldValHF2 Lm C fe eager K d none e v args) :=
    kExtKeep_bind (M3c.kExtKeep_constValH fe PropPW.kExtKeep_instLevelParamsH hd) (fun _ => kExtKeep_unfoldValH Lm hK C fe eager hW _ _ _ _ _)
  refine kExtKeep_bind (kExtKeep_of_stateSame (by unfold probeConstVal; exact kStateSame_get_pure _)) (fun o => ?_)
  split
  · exact kExtKeep_unfoldValH Lm hK C fe eager hW _ _ _ _ _
  · refine kExtKeep_bind (kExtKeep_rawBodyH fe _ _ _) (fun o => ?_)
    split
    · exact kExtKeep_bind (hask _) (fun _ => kExtKeep_ite (kExtKeep_unfoldGoH Lm hK C fe eager hW _ _ _ _ _ _ _ (fun _ _ => hlr _ _ _)) hcopy)
    · exact hcopy

/-- **`unfoldLimH`.** -/
theorem kExtKeep_unfoldLimH {lr : H → H → Array H → RM H} (hlr : ∀ L t args, KExtKeep (lr L t args)) (hask : ∀ h, KExtKeep ((C fe eager K).askRaw h))
    (d : Nat) (lim : Option Nat) (e : H) : KExtKeep (unfoldLimHF2 Lm C fe eager K lr d lim e) := by
  unfold unfoldLimHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn e)) (fun hd => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE hd)) (fun v => ?_)
  split
  · refine kExtKeep_bind (by first
      | exact kExtKeep_of_stateSame (kStateSame_Red_findC fe _)
      | exact kExtKeep_of_stateSame (kStateSame_findC fe _)) (fun o => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_lsLen _)) (fun _ => ?_)
      refine kExtKeep_ite ?_ (kExtKeep_pure _)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appArgs e)) (fun args => ?_)
      exact kExtKeep_bind (kExtKeep_unfoldConstH Lm hK C fe eager hW hlr hask _ _ _ _ _ _) (fun _ => kExtKeep_pure _)
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

/-- **The loop on the head machine.** -/
theorem kExtKeep_lazyLoopW {lr : EnvV → H → H → Array H → RM H} (hlr : ∀ L t args, KExtKeep (lr fe L t args)) (hask : ∀ h, KExtKeep ((C fe eager K).askRaw h))
    (d : Nat) (a b : H) : KExtKeep (lazyLoopWF2 Lm C fe eager K lr d a b) := by
  unfold lazyLoopWF2
  exact kExtKeep_lazyLoopH hK eager fe _ (fun d lim e => kExtKeep_unfoldLimH Lm hK C fe eager hW hlr hask d lim e) d _ a b

end Unfold

/-! ## The projection loop's step -/

set_option maxHeartbeats 2000000 in
/-- **`lazyDeltaStepUH`.** -/
theorem kExtKeep_lazyDeltaStepUH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV) {UW : Nat → Option Nat → H → RM (Option (H × Nat))}
    (hUW : ∀ d lim e, KExtKeep (UW d lim e)) (depth : Nat) (a b : H) : KExtKeep (lazyDeltaStepUHF2 eager K fe UW depth a b) := by
  unfold lazyDeltaStepUHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_unfoldableHeadH fe a)) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_unfoldableHeadH fe b)) (fun _ => ?_)
  have hq : ∀ x y, KExtKeep (deltaQuickHF2 K depth x y) := fun x y => kExtKeep_deltaQuickH hK depth x y
  have h1 : ∀ e (f : H → RM DeltaStepH), (∀ x, KExtKeep (f x)) → KExtKeep (do
      match ← UW depth none e with
      | some (x, _) => f x
      | none => pure .unknown) := fun e f hf => kExtKeep_bind (hUW _ _ _) (fun o => by split <;> first | exact hf _ | exact kExtKeep_pure _)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (M3a.kExtKeep_Red_strOfListExpandH _ _ _) (fun o => ?_)
    split
    · exact hq _ _
    · refine kExtKeep_bind (kExtKeep_tryUnfoldProjAppH hK _ _) (fun o' => ?_)
      split
      · exact hq _ _
      · exact h1 _ _ (fun _ => hq _ _)
  · refine kExtKeep_bind (M3a.kExtKeep_Red_strOfListExpandH _ _ _) (fun o => ?_)
    split
    · exact hq _ _
    · refine kExtKeep_bind (kExtKeep_tryUnfoldProjAppH hK _ _) (fun o' => ?_)
      split
      · exact hq _ _
      · exact h1 _ _ (fun _ => hq _ _)
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_headHintH fe a)) (fun ha => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_headHintH fe b)) (fun hb => ?_)
    refine kExtKeep_ite (h1 _ _ (fun _ => hq _ _)) ?_
    refine kExtKeep_ite (h1 _ _ (fun _ => hq _ _)) ?_
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_sameConstHeadsH a b)) (fun same => ?_)
    refine kExtKeep_bind (kExtKeep_ite (kExtKeep_defeqSpineH hK _ _ _ _ _) (kExtKeep_pure _)) (fun c => ?_)
    refine kExtKeep_ite (kExtKeep_pure _) ?_
    refine kExtKeep_bind (hUW _ _ _) (fun o => ?_)
    split
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (hUW _ _ _) (fun o' => ?_)
      split
      · exact kExtKeep_pure _
      · exact hq _ _

/-! ## The comparison's body -/

/-- **`defeqBodyW`.** -/
theorem kExtKeep_defeqBodyW (Lm : Lim2) {K : KnotH} (hK : KnotKeepsX K) (C : EnvV → Bool → KnotH → WmFns) (fe : EnvV) (eager : Bool)
    (hW : ∀ d lim t L args i, KExtKeep (wmCoreHF2 Lm (wmPc C fe eager K d lim) t L args i)) {lr : EnvV → H → H → Array H → RM H}
    (hlr : ∀ L t args, KExtKeep (lr fe L t args)) (hask : ∀ h, KExtKeep ((C fe eager K).askRaw h)) (d : Nat) (a b : H) : KExtKeep (defeqBodyWF2 Lm C lr fe eager K d a b) := by
  unfold defeqBodyWF2 defeqBodyLBF2
  exact kExtKeep_defeqBodyLH hK eager fe (fun d a b => kExtKeep_defeqLazyLH hK eager fe (fun d a b => kExtKeep_propIrrelSH hK fe d a b)
    (fun d a b => kExtKeep_lazyDeltaStepUH hK eager fe (fun d lim e => kExtKeep_unfoldLimH Lm hK C fe eager hW hlr hask d lim e) d a b)
    (fun d a b => kExtKeep_lazyLoopW Lm hK C fe eager hW hlr hask d a b) d a b) d a b

end ConLecheX86.F2.Prove.F11.ExtKeep.Defeq
