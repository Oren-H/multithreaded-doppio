import ConLecheX86.F2.Copies.BelowKeepH2
import ConLecheX86.F2.Compose.Values.HeadKeeps
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Compose.Values.MaskKeepsF2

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

namespace ConLecheX86.F2.Compose.Values.HeadKeepsF2

/-! ## The field of a projection function -/

theorem kDeclKeep_projFieldDefH (fe : EnvV) (f : H) : KDeclKeep (projFieldDefH fe f) := by
  unfold projFieldDefH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appFn f)) (fun hd => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE hd)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun st => ?_)
    refine kDeclKeep_ite (kDeclKeep_pure _) ?_
    refine kDeclKeep_bind (by first
      | exact kDeclKeep_of_stateSame (kStateSame_Red_findC fe _)
      | exact kDeclKeep_of_stateSame (kStateSame_findC fe _)) (fun o => ?_)
    split <;> exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

theorem kDeclKeep_projFieldOfH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (depth : Nat) (f sn : H) (i : Nat) : KDeclKeep (projFieldOfHF2 K fe depth f sn i) := by
  unfold projFieldOfHF2
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appFn f)) (fun hd => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE hd)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun st => ?_)
    refine kDeclKeep_ite (kDeclKeep_pure _) ?_
    refine kDeclKeep_bind (by first
      | exact kDeclKeep_of_stateSame (kStateSame_Red_findC fe _)
      | exact kDeclKeep_of_stateSame (kStateSame_findC fe _)) (fun o => ?_)
    split
    · refine kDeclKeep_bind (ConLecheX86.Prove.F11.KnotKeepDefeq.kDeclKeep_mkProjHF2 _ _ _) (fun p => ?_)
      exact kDeclKeep_bind (hK.whnfCore _ _ _) (fun _ => kDeclKeep_pure _)
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

theorem kDeclKeep_mkApp2H : ∀ (xy : List (H × H)) (p q : H), KDeclKeep (mkApp2HF2 p q xy)
  | [], _, _ => by unfold mkApp2HF2; exact kDeclKeep_pure _
  | (x, y) :: r, p, q => by
    unfold mkApp2HF2
    refine kDeclKeep_bind (ConLecheX86.Prove.F11.KnotKeepM3c.kDeclKeep_Red_mkAppF2 _ _) (fun p' => ?_)
    exact kDeclKeep_bind (ConLecheX86.Prove.F11.KnotKeepM3c.kDeclKeep_Red_mkAppF2 _ _) (fun q' => kDeclKeep_mkApp2H r p' q')

theorem kDeclKeep_projFieldTwoH {K : KnotH} (hK : KnotKeeps K) (depth : Nat) (w w' : H) (xy : List (H × H)) : KDeclKeep (projFieldTwoHF2 K depth w w' xy) := by
  unfold projFieldTwoHF2
  refine kDeclKeep_bind (kDeclKeep_mkApp2H _ _ _) (fun pq => ?_)
  refine kDeclKeep_bind (hK.whnfCore _ _ _) (fun a => ?_)
  refine kDeclKeep_bind (hK.whnfCore _ _ _) (fun b => ?_)
  exact kDeclKeep_ite (kDeclKeep_pure _) (hK.defeq _ _ _)

theorem kDeclKeep_askPairsH {K : KnotH} (hK : KnotKeeps K) (depth : Nat) : ∀ xy : List (H × H), KDeclKeep (askPairsH K depth xy)
  | [] => by unfold askPairsH; exact kDeclKeep_pure _
  | (x, y) :: r => by
    unfold askPairsH
    refine kDeclKeep_ite (kDeclKeep_askPairsH hK depth r) ?_
    exact kDeclKeep_bind (hK.defeq _ _ _) (fun _ => kDeclKeep_ite (kDeclKeep_askPairsH hK depth r) (kDeclKeep_pure _))

theorem kDeclKeep_askRowH {K : KnotH} (hK : KnotKeeps K) (depth : Nat) (xy : List (H × H)) : ∀ r : List Nat, KDeclKeep (askRowH K depth xy r)
  | [] => by unfold askRowH; exact kDeclKeep_pure _
  | j :: r => by
    unfold askRowH
    split
    · exact kDeclKeep_throw _
    · refine kDeclKeep_ite (kDeclKeep_askRowH hK depth xy r) ?_
      exact kDeclKeep_bind (hK.defeq _ _ _) (fun _ => kDeclKeep_ite (kDeclKeep_askRowH hK depth xy r) (kDeclKeep_pure _))

/-- One field on both sides before the arguments: the mask, the row's questions, the two applications. -/
theorem kDeclKeep_projFieldMaskH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (depth : Nat) (w : H) (xy : List (H × H)) :
    KDeclKeep (projFieldMaskHF2 K fe eager depth w xy) := by
  unfold projFieldMaskHF2
  split
  · exact kDeclKeep_projFieldTwoH hK _ _ _ _
  · refine kDeclKeep_bind (kDeclKeep_projMaskH fe w _) (fun x => ?_)
    split
    · exact kDeclKeep_projFieldTwoH hK _ _ _ _
    · exact kDeclKeep_bind (kDeclKeep_askRowH hK _ _ _) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_projFieldTwoH hK _ _ _ _))

/-- **`projFieldH`.** -/
theorem kDeclKeep_projFieldH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (depth : Nat) (a b v : H) : KDeclKeep (projFieldHF2 K fe eager depth a b v) := by
  unfold projFieldHF2 projFnH
  refine kDeclKeep_bind (kDeclKeep_projFnGo _ _ _) (fun o => ?_)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appFn _)) (fun ha => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appFn _)) (fun hb => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appArgs _)) (fun as => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appArgs _)) (fun bs => ?_)
    refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
    refine kDeclKeep_bind (kDeclKeep_maskLbr _) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) ?_)
    refine kDeclKeep_bind (kDeclKeep_maskLbr _) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) ?_)
    split
    · refine kDeclKeep_ite (kDeclKeep_pure _) ?_
      refine kDeclKeep_bind (kDeclKeep_projFieldDefH fe _) (fun _ => ?_)
      refine kDeclKeep_ite (kDeclKeep_pure _) ?_
      refine kDeclKeep_bind (kDeclKeep_projFieldOfH hK fe _ _ _ _) (fun wf => ?_)
      split
      · exact kDeclKeep_pure _
      · refine kDeclKeep_ite (kDeclKeep_ite (kDeclKeep_pure _) ?_) ?_
        · split
          · exact kDeclKeep_bind (kDeclKeep_projFieldMaskH hK fe eager _ _ _) (fun _ => kDeclKeep_pure _)
          · exact kDeclKeep_bind (kDeclKeep_askPairsH hK _ _) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_pure _))
        · split
          · exact kDeclKeep_pure _
          · refine kDeclKeep_bind (kDeclKeep_projFieldOfH hK fe _ _ _ _) (fun wg => ?_)
            split
            · exact kDeclKeep_bind (kDeclKeep_ite (kDeclKeep_projFieldMaskH hK fe eager _ _ _) (kDeclKeep_projFieldTwoH hK _ _ _ _)) (fun _ => kDeclKeep_pure _)
            · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _

/-! ## The loop -/

section Loop

variable {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV) {UW : Nat → Option Nat → H → RM (Option (H × Nat))} (coded : H → Bool)
include hK

theorem kDeclKeep_lazyQuickH (depth j : Nat) (a b : H) : KDeclKeep (lazyQuickHF2 K depth j a b) := by
  unfold lazyQuickHF2
  refine kDeclKeep_bind (ConLecheX86.Prove.F11.KnotKeepDefeq.kDeclKeep_quickDefEqHF2 hK depth a b) (fun o => ?_)
  split <;> exact kDeclKeep_pure _

omit hK in
theorem kDeclKeep_limitH (r : Nat) (o : H) : KDeclKeep (limitH fe coded r o) := by
  unfold limitH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE o)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_headViewH o)) (fun w => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_levelsNilQH _)) (fun _ => ?_)
      exact kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_pure _)
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

omit hK in
theorem kDeclKeep_headLamValueH (g : H) : KDeclKeep (lazyStepH.headLamValueH fe g) := by
  unfold lazyStepH.headLamValueH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE g)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (by first
      | exact kDeclKeep_of_stateSame (kStateSame_Red_findC fe _)
      | exact kDeclKeep_of_stateSame (kStateSame_findC fe _)) (fun o => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE _)) (fun w => ?_)
      split <;> exact kDeclKeep_pure _
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

theorem kDeclKeep_lazyUnfoldA (hUW : ∀ d lim e, KDeclKeep (UW d lim e)) (depth : Nat) (lim : Option Nat) (a b : H) :
    KDeclKeep (lazyUnfoldAF2 K UW depth lim a b) := by
  unfold lazyUnfoldAF2
  refine kDeclKeep_bind (hUW _ _ _) (fun o => ?_)
  split
  · exact kDeclKeep_lazyQuickH hK _ _ _ _
  · exact kDeclKeep_pure _

theorem kDeclKeep_lazyUnfoldB (hUW : ∀ d lim e, KDeclKeep (UW d lim e)) (depth : Nat) (lim : Option Nat) (a b : H) :
    KDeclKeep (lazyUnfoldBF2 K UW depth lim a b) := by
  unfold lazyUnfoldBF2
  refine kDeclKeep_bind (hUW _ _ _) (fun o => ?_)
  split
  · exact kDeclKeep_lazyQuickH hK _ _ _ _
  · exact kDeclKeep_pure _

theorem kDeclKeep_lazyBoth (hUW : ∀ d lim e, KDeclKeep (UW d lim e)) (depth : Nat) (a b : H) : KDeclKeep (lazyStepH.bothF2 K UW depth a b) := by
  unfold lazyStepH.bothF2
  refine kDeclKeep_bind (hUW _ _ _) (fun o => ?_)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (hUW _ _ _) (fun o' => ?_)
    split
    · exact kDeclKeep_pure _
    · exact kDeclKeep_lazyQuickH hK _ _ _ _

set_option maxHeartbeats 2000000 in
/-- **One step of the loop.** -/
theorem kDeclKeep_lazyStepH (hUW : ∀ d lim e, KDeclKeep (UW d lim e)) (depth : Nat) (a b : H) : KDeclKeep (lazyStepHF2 eager K fe UW coded depth a b) := by
  unfold lazyStepHF2
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_unfoldableHeadH fe a)) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_unfoldableHeadH fe b)) (fun _ => ?_)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (ConLecheX86.Prove.F11.KnotKeepM3a.kDeclKeep_Red_strOfListExpandHF2 _ _ _) (fun o => ?_)
    split
    · exact kDeclKeep_lazyQuickH hK _ _ _ _
    · refine kDeclKeep_bind (kDeclKeep_tryUnfoldProjAppH hK _ _) (fun o' => ?_)
      split
      · exact kDeclKeep_lazyQuickH hK _ _ _ _
      · exact kDeclKeep_bind (kDeclKeep_limitH fe coded _ _) (fun _ => kDeclKeep_lazyUnfoldA hK hUW _ _ _ _)
  · refine kDeclKeep_bind (ConLecheX86.Prove.F11.KnotKeepM3a.kDeclKeep_Red_strOfListExpandHF2 _ _ _) (fun o => ?_)
    split
    · exact kDeclKeep_lazyQuickH hK _ _ _ _
    · refine kDeclKeep_bind (kDeclKeep_tryUnfoldProjAppH hK _ _) (fun o' => ?_)
      split
      · exact kDeclKeep_lazyQuickH hK _ _ _ _
      · exact kDeclKeep_bind (kDeclKeep_limitH fe coded _ _) (fun _ => kDeclKeep_lazyUnfoldB hK hUW _ _ _ _)
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_headHintH fe a)) (fun ha => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_headHintH fe b)) (fun hb => ?_)
    refine kDeclKeep_ite (kDeclKeep_bind (kDeclKeep_limitH fe coded _ _) (fun _ => kDeclKeep_lazyUnfoldA hK hUW _ _ _ _)) ?_
    refine kDeclKeep_ite (kDeclKeep_bind (kDeclKeep_limitH fe coded _ _) (fun _ => kDeclKeep_lazyUnfoldB hK hUW _ _ _ _)) ?_
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_sameConstHeadsH a b)) (fun same => ?_)
    refine kDeclKeep_bind (kDeclKeep_ite (ConLecheX86.Prove.F11.KnotKeepDefeq.kDeclKeep_defeqSpineHF2 hK _ _ _ _ _) (kDeclKeep_pure _)) (fun c => ?_)
    refine kDeclKeep_ite (kDeclKeep_pure _) ?_
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appFn _)) (fun ga => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appFn _)) (fun gb => ?_)
    refine kDeclKeep_bind (kDeclKeep_ite (kDeclKeep_headLamValueH fe _) (kDeclKeep_pure _)) (fun o => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_projFieldH hK fe eager _ _ _ _) (fun r => ?_)
      split
      · exact kDeclKeep_pure _
      · exact kDeclKeep_lazyBoth hK hUW _ _ _
    · exact kDeclKeep_lazyBoth hK hUW _ _ _

/-- **`lazyLoopH`.** -/
theorem kDeclKeep_lazyLoopH (hUW : ∀ d lim e, KDeclKeep (UW d lim e)) (depth : Nat) : ∀ (n : Nat) (a b : H), KDeclKeep (lazyLoopHF2 eager K fe UW coded depth n a b) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro a b
  cases n with
  | zero => rw [lazyLoopHF2]; exact kDeclKeep_throw _
  | succ n =>
    rw [lazyLoopHF2]
    refine kDeclKeep_bind (ConLecheX86.Prove.F11.KnotKeepDefeq.kDeclKeep_defeqOffsetHF2 hK fe depth a b) (fun o => ?_)
    split
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_hasFvarH a)) (fun _ => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_hasFvarH b)) (fun _ => ?_)
      refine kDeclKeep_bind (kDeclKeep_ite (ConLecheX86.Prove.F11.KnotKeepM3cMk.kDeclKeep_reduceNatHMkF2 hK _ _ _) (kDeclKeep_pure _)) (fun o₁ => ?_)
      split
      · exact kDeclKeep_bind (hK.defeq _ _ _) (fun _ => kDeclKeep_pure _)
      · refine kDeclKeep_bind (kDeclKeep_ite (ConLecheX86.Prove.F11.KnotKeepM3cMk.kDeclKeep_reduceNatHMkF2 hK _ _ _) (kDeclKeep_pure _)) (fun o₂ => ?_)
        split
        · exact kDeclKeep_bind (hK.defeq _ _ _) (fun _ => kDeclKeep_pure _)
        · refine kDeclKeep_bind (kDeclKeep_lazyStepH hK eager fe coded hUW depth _ _) (fun st => ?_)
          split
          · by_cases hj : ‹Nat› ≤ n
            · rw [ite_eq_left hj]; exact ih _ (by lia) _ _
            · rw [ite_eq_right hj]; exact kDeclKeep_throw _
          · exact kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_throw _)
          · exact kDeclKeep_pure _

end Loop

/-! ## The comparison's body around any loop -/

section Body

variable {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV)
variable {PI : Nat → H → H → RM Bool} {LDS : Nat → H → H → RM DeltaStepH} {LR : Nat → H → H → RM LazyResH} {DL : Nat → H → H → RM Bool}
include hK

omit hK in
theorem kStateSame_indAppH (e : H) : KStateSame (indAppH fe e) := by
  unfold indAppH
  refine kStateSame_bind (kStateSame_viewE e) (fun v => ?_)
  split
  · refine kStateSame_bind (kStateSame_headViewH e) (fun w => ?_)
    split
    · refine kStateSame_bind kStateSame_get (fun s => ?_)
      split <;> exact kStateSame_pure _
    · exact kStateSame_pure _
  · exact kStateSame_pure _

omit hK in
theorem kStateSame_pairIndH (a b : H) : KStateSame (pairIndH fe a b) := by
  unfold pairIndH
  refine kStateSame_bind (kStateSame_indAppH fe a) (fun t => ?_)
  split
  · exact kStateSame_indAppH fe b
  · exact kStateSame_pure _

theorem kDeclKeep_defeqLazyLH (hPI : ∀ d a b, KDeclKeep (PI d a b)) (hLDS : ∀ d a b, KDeclKeep (LDS d a b)) (hLR : ∀ d a b, KDeclKeep (LR d a b)) (depth : Nat) (a b : H) :
    KDeclKeep (defeqLazyLHF2 eager K fe PI LDS LR depth a b) := by
  unfold defeqLazyLHF2
  refine kDeclKeep_bind (ConLecheX86.Prove.F11.KnotKeepDefeq.kDeclKeep_quickDefEqHF2 hK depth a b) (fun o => ?_)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (hPI depth a b) (fun _ => ?_)
    refine kDeclKeep_ite (kDeclKeep_pure _) ?_
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_pairIndH fe a b)) (fun t => ?_)
    refine kDeclKeep_bind (hK.whnfCore _ _ _) (fun a' => ?_)
    refine kDeclKeep_bind (hK.whnfCore _ _ _) (fun b' => ?_)
    refine kDeclKeep_bind (ConLecheX86.Prove.F11.KnotKeepDefeq.kDeclKeep_quickDefEqHF2 hK depth a' b') (fun o' => ?_)
    split
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (kDeclKeep_ite (kDeclKeep_pure _) (hLR depth a' b')) (fun r => ?_)
      split
      · exact kDeclKeep_pure _
      · refine kDeclKeep_bind (ConLecheX86.F2.Compose.Values.KeepsU5.kDeclKeep_defeqProjPairGHF2 hK fe hLDS depth _ _) (fun _ => ?_)
        refine kDeclKeep_ite (kDeclKeep_pure _) ?_
        refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_headIsProjH _)) (fun _ => ?_)
        refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_headIsProjH _)) (fun _ => ?_)
        refine kDeclKeep_ite (ConLecheX86.Prove.F11.KnotKeepDefeq.kDeclKeep_defeqStuckHF2 hK eager fe depth _ _) ?_
        refine kDeclKeep_bind (hK.whnfCore _ _ _) (fun a₂ => ?_)
        refine kDeclKeep_bind (hK.whnfCore _ _ _) (fun b₂ => ?_)
        refine kDeclKeep_ite (ConLecheX86.Prove.F11.KnotKeepDefeq.kDeclKeep_defeqStuckHF2 hK eager fe depth _ _) ?_
        exact hK.defeq _ _ _

/-- **The body**, for every lazy procedure. -/
theorem kDeclKeep_defeqBodyLH (hDL : ∀ d a b, KDeclKeep (DL d a b)) (depth : Nat) (a b : H) : KDeclKeep (defeqBodyLH eager K fe DL depth a b) := by
  unfold defeqBodyLH
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_ctorTargetForH fe eager a b))
    (fun o => ?_)
  split
  · refine kDeclKeep_bind (hK.whnf _ _) (fun w => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_ctorHeadAgainstH fe _ _))
      (fun o' => ?_)
    split
    · exact hDL depth _ _
    · exact kDeclKeep_pure _
    · exact hDL depth a b
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_ctorTargetForH fe eager b a))
      (fun o => ?_)
    split
    · refine kDeclKeep_bind (hK.whnf _ _) (fun w => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_ctorHeadAgainstH fe _ _))
        (fun o' => ?_)
      split
      · exact hDL depth _ _
      · exact kDeclKeep_pure _
      · exact hDL depth a b
    · exact hDL depth a b

end Body

end ConLecheX86.F2.Compose.Values.HeadKeepsF2
