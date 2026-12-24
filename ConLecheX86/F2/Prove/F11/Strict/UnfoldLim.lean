import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.Prove.F11.Strict.Record
import ConLecheX86.F2.Prove.F11.Strict.Walks
import ConLecheX86.F2.Prove.F11.Strict.LazyBody

set_option autoImplicit false

open ConLecheX86.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict.Knot ConLecheX86.F2.Prove.F11.Strict.Walks
open ConLecheX86.Prove.F11.EnvKeepRead (DeclFlags)
open ConLecheX86.Prove.F11.OpenRun (bind_run)
open ConLecheX86.F2.Prove.F11.EnvKeepRead (intern_flags2 internC2_declFlags)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F11.Strict.M3c
open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.F2.Prove.F11.Strict.Infer
open ConLecheX86.F2.Prove.F11.Strict.M3a
open ConLecheX86.F2.Prove.F11.Strict.M3aShared
open ConLecheX86.F2.Prove.F11.Strict.PropPW
open ConLecheX86.F2.Prove.F11.Strict.Iota
open ConLecheX86.F2.Prove.F11.Strict.WhnfCore

namespace ConLecheX86.F2.Prove.F11.Strict.Defeq

variable {dd : Nat}

open ConLecheX86.F2.Prove.F11.Strict.Defeq
open ConLecheX86.Link.Head

theorem st_peelTo : ∀ (n : Nat) (t : H) (e : Nat), St dd (peelTo n t e)
  | 0, _, _ => by unfold peelTo; exact st_pure _
  | n + 1, t, e => by
    unfold peelTo
    refine st_bind (by first
      | exact rd_viewE t
      | exact rd_Red_view t) (fun v => ?_)
    split
    · exact st_peelTo n _ _
    · exact st_pure _

theorem st_linkC (fe : EnvV) (n : H) : St dd (linkC fe n) := by
  unfold linkC; exact st_get_pure (fun _ => rfl)

theorem st_lbrM (h : H) : St dd (lbrM h) := by unfold lbrM; exact st_get_pure (fun _ => rfl)

theorem st_hasLPM (h : H) : St dd (hasLPM h) := by unfold hasLPM; exact st_get_pure (fun _ => rfl)

theorem st_coreLook (fe : EnvV) (lim : Option Nat) (t : H) : St dd (coreLook fe lim t) := by
  unfold coreLook
  refine st_bind (rd_viewE t) (fun v => ?_)
  split
  · refine st_bind (rd_Red_appFn _) (fun h => ?_)
    refine st_bind (rd_viewE _) (fun w => ?_)
    split
    · refine st_bind (st_linkC fe _) (fun o => ?_)
      split <;> exact st_pure _
    · exact st_pure _
    · exact st_pure _
  · exact st_pure _

theorem st_rawBodyH (fe : EnvV) (n e : H) (args : List H) : St dd (rawBodyH fe n e args) := by
  unfold rawBodyH
  refine st_ite (st_pure _) ?_
  refine st_bind (st_linkC fe _) (fun o => ?_)
  split
  · refine st_bind (st_hasLPM _) (fun _ => ?_)
    refine st_bind (st_lbrM _) (fun _ => ?_)
    refine st_bind (st_lbrM _) (fun _ => ?_)
    refine st_ite ?_ (st_pure _)
    refine st_bind (rd_viewE _) (fun v => ?_)
    split <;> exact st_pure _
  · exact st_pure _

section Unfold

variable (Lm : Lim2) {K : KnotH} (hK : StKnot K) (C : EnvV → Bool → KnotH → WmFns) (fe : EnvV) (eager : Bool)
  (hW : ∀ d lim t L args i, St d (wmCoreHF2 Lm (wmPc C fe eager K d lim) t L args i))

include hK hW

theorem st_unfoldGoH (d : Nat) (lim : Option Nat) (e v L b : H) (args : List H) {inst : H → Nat → RM H} (hi : ∀ {dp : Nat} t i, St dp (inst t i)) :
    St d (unfoldGoHF2 Lm C fe eager K d lim e v L b args inst) := by
  unfold unfoldGoHF2
  refine st_bind (st_peelTo _ _ _) (fun ti => ?_)
  have hgo : St d (do
      let v ← inst ti.1 ti.2
      let a ← Red.mkAppRangeF2 v args.toArray ti.2 args.length
      let r ← K.whnfCore true d a
      pure (r, 0)) :=
    st_bind (hi _ _) (fun _ => st_bind (M3a.st_Red_mkAppRange _ _ _ _) (fun _ => st_bind (hK.whnfCore _ _ _) (fun _ => st_pure _)))
  refine st_bind (st_coreLook fe _ _) (fun lk => ?_)
  refine st_ite ?_ hgo
  refine st_bind (st_lbrM _) (fun _ => ?_)
  refine st_bind (st_lbrM _) (fun _ => ?_)
  refine st_ite ?_ hgo
  refine st_bind (hW _ _ _ _ _ _) (fun o => ?_)
  split
  · exact st_pure _
  · exact hgo

theorem st_unfoldValH (d : Nat) (lim : Option Nat) (e v : H) (args : List H) : St d (unfoldValHF2 Lm C fe eager K d lim e v args) := by
  unfold unfoldValHF2
  have hplain : St d (do
      let a ← Red.mkAppNF2 v args
      let r ← K.whnfCore true d a
      pure (r, 0)) := st_bind (M3c.st_Red_mkAppN _ _) (fun _ => st_bind (hK.whnfCore _ _ _) (fun _ => st_pure _))
  split
  · exact hplain
  · refine st_bind (rd_viewE v) (fun w => ?_)
    split
    · exact st_unfoldGoH Lm hK C fe eager hW d lim e _ 0 _ _ (fun t i => M3c.st_Red_instRevRange _ _ _ _ _)
    · exact hplain

theorem st_unfoldConstH {lr : H → H → Array H → RM H} (hlr : ∀ {dp : Nat} L t args, St dp (lr L t args)) (hask : ∀ {dp : Nat} h, St dp ((C fe eager K).askRaw h))
    (d : Nat) (lim : Option Nat) (e hd n : H) (args : List H) : St d (unfoldConstHF2 Lm C fe eager K lr d lim e hd n args) := by
  unfold unfoldConstHF2
  have hcopy : St d (do
      let v ← constValHF2 fe hd
      unfoldValHF2 Lm C fe eager K d none e v args) :=
    st_bind (M3c.st_constValH fe PropPW.st_instLevelParamsH hd) (fun _ => st_unfoldValH Lm hK C fe eager hW _ _ _ _ _)
  refine st_bind (by unfold probeConstVal; exact st_get_pure (fun _ => rfl)) (fun o => ?_)
  split
  · exact st_unfoldValH Lm hK C fe eager hW _ _ _ _ _
  · refine st_bind (st_rawBodyH fe _ _ _) (fun o => ?_)
    split
    · exact st_bind (hask _) (fun _ => st_ite (st_unfoldGoH Lm hK C fe eager hW _ _ _ _ _ _ _ (fun _ _ => hlr _ _ _)) hcopy)
    · exact hcopy

theorem st_unfoldLimH {lr : H → H → Array H → RM H} (hlr : ∀ {dp : Nat} L t args, St dp (lr L t args)) (hask : ∀ {dp : Nat} h, St dp ((C fe eager K).askRaw h))
    (d : Nat) (lim : Option Nat) (e : H) : St d (unfoldLimHF2 Lm C fe eager K lr d lim e) := by
  unfold unfoldLimHF2
  refine st_bind (rd_Red_appFn e) (fun hd => ?_)
  refine st_bind (rd_viewE hd) (fun v => ?_)
  split
  · refine st_bind (by first
      | exact rd_Red_findC fe _
      | exact rd_findC fe _) (fun o => ?_)
    split
    · refine st_bind (rd_lsLen _) (fun _ => ?_)
      refine st_ite ?_ (st_pure _)
      refine st_bind (rd_Red_appArgs e) (fun args => ?_)
      exact st_bind (st_unfoldConstH Lm hK C fe eager hW hlr hask _ _ _ _ _ _) (fun _ => st_pure _)
    · exact st_pure _
  · exact st_pure _

theorem st_lazyLoopW {lr : EnvV → H → H → Array H → RM H} (hlr : ∀ {dp : Nat} L t args, St dp (lr fe L t args)) (hask : ∀ {dp : Nat} h, St dp ((C fe eager K).askRaw h))
    (d : Nat) (a b : H) : St d (lazyLoopWF2 Lm C fe eager K lr d a b) := by
  unfold lazyLoopWF2
  exact st_lazyLoopH hK eager fe _ (fun d lim e => st_unfoldLimH Lm hK C fe eager hW hlr hask d lim e) d _ a b

end Unfold

set_option maxHeartbeats 2000000 in
theorem st_lazyDeltaStepUH {K : KnotH} (hK : StKnot K) (eager : Bool) (fe : EnvV) {UW : Nat → Option Nat → H → RM (Option (H × Nat))}
    (hUW : ∀ d lim e, St d (UW d lim e)) (depth : Nat) (a b : H) : St depth (lazyDeltaStepUHF2 eager K fe UW depth a b) := by
  unfold lazyDeltaStepUHF2
  refine st_bind (rd_unfoldableHeadH fe a) (fun _ => ?_)
  refine st_bind (rd_unfoldableHeadH fe b) (fun _ => ?_)
  have hq : ∀ x y, St depth (deltaQuickHF2 K depth x y) := fun x y => st_deltaQuickH hK depth x y
  have h1 : ∀ e (f : H → RM DeltaStepH), (∀ x, St depth (f x)) → St depth (do
      match ← UW depth none e with
      | some (x, _) => f x
      | none => pure .unknown) := fun e f hf => st_bind (hUW _ _ _) (fun o => by split <;> first | exact hf _ | exact st_pure _)
  split
  · exact st_pure _
  · refine st_bind (M3a.st_Red_strOfListExpandH _ _ _) (fun o => ?_)
    split
    · exact hq _ _
    · refine st_bind (st_tryUnfoldProjAppH hK _ _) (fun o' => ?_)
      split
      · exact hq _ _
      · exact h1 _ _ (fun _ => hq _ _)
  · refine st_bind (M3a.st_Red_strOfListExpandH _ _ _) (fun o => ?_)
    split
    · exact hq _ _
    · refine st_bind (st_tryUnfoldProjAppH hK _ _) (fun o' => ?_)
      split
      · exact hq _ _
      · exact h1 _ _ (fun _ => hq _ _)
  · refine st_bind (rd_headHintH fe a) (fun ha => ?_)
    refine st_bind (rd_headHintH fe b) (fun hb => ?_)
    refine st_ite (h1 _ _ (fun _ => hq _ _)) ?_
    refine st_ite (h1 _ _ (fun _ => hq _ _)) ?_
    refine st_bind (rd_sameConstHeadsH a b) (fun same => ?_)
    refine st_bind (st_ite (st_defeqSpineH hK _ _ _ _ _) (st_pure _)) (fun c => ?_)
    refine st_ite (st_pure _) ?_
    refine st_bind (hUW _ _ _) (fun o => ?_)
    split
    · exact st_pure _
    · refine st_bind (hUW _ _ _) (fun o' => ?_)
      split
      · exact st_pure _
      · exact hq _ _

theorem st_defeqBodyW (Lm : Lim2) {K : KnotH} (hK : StKnot K) (C : EnvV → Bool → KnotH → WmFns) (fe : EnvV) (eager : Bool)
    (hW : ∀ d lim t L args i, St d (wmCoreHF2 Lm (wmPc C fe eager K d lim) t L args i)) {lr : EnvV → H → H → Array H → RM H}
    (hlr : ∀ {dp : Nat} L t args, St dp (lr fe L t args)) (hask : ∀ {dp : Nat} h, St dp ((C fe eager K).askRaw h)) (d : Nat) (a b : H) : St d (defeqBodyWF2 Lm C lr fe eager K d a b) := by
  unfold defeqBodyWF2 defeqBodyLBF2
  exact st_defeqBodyLH hK eager fe (fun d a b => st_defeqLazyLH hK eager fe (fun d a b => st_propIrrelSH hK fe d a b)
    (fun d a b => st_lazyDeltaStepUH hK eager fe (fun d lim e => st_unfoldLimH Lm hK C fe eager hW hlr hask d lim e) d a b)
    (fun d a b => st_lazyLoopW Lm hK C fe eager hW hlr hask d a b) d a b) d a b

end ConLecheX86.F2.Prove.F11.Strict.Defeq
