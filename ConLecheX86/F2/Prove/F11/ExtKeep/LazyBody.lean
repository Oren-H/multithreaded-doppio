import ConLecheX86.F2.Prove.F11.ExtKeep.BodiesU5
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Prove.F11.ExtKeep.Mask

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

namespace ConLecheX86.F2.Prove.F11.ExtKeep.Defeq
open_if_ns ConLecheX86.Prove.F11.ExtKeep.Defeq
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

/-! ## The field of a projection function -/

theorem kExtKeep_projFieldDefH (fe : EnvV) (f : H) : KExtKeep (projFieldDefH fe f) := by
  unfold projFieldDefH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn f)) (fun hd => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE hd)) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun st => ?_)
    refine kExtKeep_ite (kExtKeep_pure _) ?_
    refine kExtKeep_bind (by first
      | exact kExtKeep_of_stateSame (kStateSame_Red_findC fe _)
      | exact kExtKeep_of_stateSame (kStateSame_findC fe _)) (fun o => ?_)
    split <;> exact kExtKeep_pure _
  · exact kExtKeep_pure _

theorem kExtKeep_projFieldOfH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat) (f sn : H) (i : Nat) : KExtKeep (projFieldOfHF2 K fe depth f sn i) := by
  unfold projFieldOfHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn f)) (fun hd => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE hd)) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun st => ?_)
    refine kExtKeep_ite (kExtKeep_pure _) ?_
    refine kExtKeep_bind (by first
      | exact kExtKeep_of_stateSame (kStateSame_Red_findC fe _)
      | exact kExtKeep_of_stateSame (kStateSame_findC fe _)) (fun o => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_mkProjH _ _ _) (fun p => ?_)
      exact kExtKeep_bind (hK.whnfCore _ _ _) (fun _ => kExtKeep_pure _)
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

theorem kExtKeep_mkApp2H : ∀ (xy : List (H × H)) (p q : H), KExtKeep (mkApp2HF2 p q xy)
  | [], _, _ => by unfold mkApp2HF2; exact kExtKeep_pure _
  | (x, y) :: r, p, q => by
    unfold mkApp2HF2
    refine kExtKeep_bind (M3c.kExtKeep_Red_mkApp _ _) (fun p' => ?_)
    exact kExtKeep_bind (M3c.kExtKeep_Red_mkApp _ _) (fun q' => kExtKeep_mkApp2H r p' q')

theorem kExtKeep_projFieldTwoH {K : KnotH} (hK : KnotKeepsX K) (depth : Nat) (w w' : H) (xy : List (H × H)) : KExtKeep (projFieldTwoHF2 K depth w w' xy) := by
  unfold projFieldTwoHF2
  refine kExtKeep_bind (kExtKeep_mkApp2H _ _ _) (fun pq => ?_)
  refine kExtKeep_bind (hK.whnfCore _ _ _) (fun a => ?_)
  refine kExtKeep_bind (hK.whnfCore _ _ _) (fun b => ?_)
  exact kExtKeep_ite (kExtKeep_pure _) (hK.defeq _ _ _)

theorem kExtKeep_askPairsH {K : KnotH} (hK : KnotKeepsX K) (depth : Nat) : ∀ xy : List (H × H), KExtKeep (askPairsH K depth xy)
  | [] => by unfold askPairsH; exact kExtKeep_pure _
  | (x, y) :: r => by
    unfold askPairsH
    refine kExtKeep_ite (kExtKeep_askPairsH hK depth r) ?_
    exact kExtKeep_bind (hK.defeq _ _ _) (fun _ => kExtKeep_ite (kExtKeep_askPairsH hK depth r) (kExtKeep_pure _))

theorem kExtKeep_askRowH {K : KnotH} (hK : KnotKeepsX K) (depth : Nat) (xy : List (H × H)) : ∀ r : List Nat, KExtKeep (askRowH K depth xy r)
  | [] => by unfold askRowH; exact kExtKeep_pure _
  | j :: r => by
    unfold askRowH
    split
    · exact kExtKeep_throw _
    · refine kExtKeep_ite (kExtKeep_askRowH hK depth xy r) ?_
      exact kExtKeep_bind (hK.defeq _ _ _) (fun _ => kExtKeep_ite (kExtKeep_askRowH hK depth xy r) (kExtKeep_pure _))

/-- One field on both sides before the arguments: the mask, the row's questions, the two applications. -/
theorem kExtKeep_projFieldMaskH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (depth : Nat) (w : H) (xy : List (H × H)) :
    KExtKeep (projFieldMaskHF2 K fe eager depth w xy) := by
  unfold projFieldMaskHF2
  split
  · exact kExtKeep_projFieldTwoH hK _ _ _ _
  · refine kExtKeep_bind (kExtKeep_projMaskH fe w _) (fun x => ?_)
    split
    · exact kExtKeep_projFieldTwoH hK _ _ _ _
    · exact kExtKeep_bind (kExtKeep_askRowH hK _ _ _) (fun _ => kExtKeep_ite (kExtKeep_pure _) (kExtKeep_projFieldTwoH hK _ _ _ _))

/-- **`projFieldH`.** -/
theorem kExtKeep_projFieldH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (depth : Nat) (a b v : H) : KExtKeep (projFieldHF2 K fe eager depth a b v) := by
  unfold projFieldHF2 projFnH
  refine kExtKeep_bind (kExtKeep_projFnGo _ _ _) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn _)) (fun ha => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn _)) (fun hb => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appArgs _)) (fun as => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appArgs _)) (fun bs => ?_)
    refine kExtKeep_ite ?_ (kExtKeep_pure _)
    refine kExtKeep_bind (kExtKeep_maskLbr _) (fun _ => kExtKeep_ite (kExtKeep_pure _) ?_)
    refine kExtKeep_bind (kExtKeep_maskLbr _) (fun _ => kExtKeep_ite (kExtKeep_pure _) ?_)
    split
    · refine kExtKeep_ite (kExtKeep_pure _) ?_
      refine kExtKeep_bind (kExtKeep_projFieldDefH fe _) (fun _ => ?_)
      refine kExtKeep_ite (kExtKeep_pure _) ?_
      refine kExtKeep_bind (kExtKeep_projFieldOfH hK fe _ _ _ _) (fun wf => ?_)
      split
      · exact kExtKeep_pure _
      · refine kExtKeep_ite (kExtKeep_ite (kExtKeep_pure _) ?_) ?_
        · split
          · exact kExtKeep_bind (kExtKeep_projFieldMaskH hK fe eager _ _ _) (fun _ => kExtKeep_pure _)
          · exact kExtKeep_bind (kExtKeep_askPairsH hK _ _) (fun _ => kExtKeep_ite (kExtKeep_pure _) (kExtKeep_pure _))
        · split
          · exact kExtKeep_pure _
          · refine kExtKeep_bind (kExtKeep_projFieldOfH hK fe _ _ _ _) (fun wg => ?_)
            split
            · exact kExtKeep_bind (kExtKeep_ite (kExtKeep_projFieldMaskH hK fe eager _ _ _) (kExtKeep_projFieldTwoH hK _ _ _ _)) (fun _ => kExtKeep_pure _)
            · exact kExtKeep_pure _
    · exact kExtKeep_pure _

/-! ## The loop -/

section Loop

variable {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV) {UW : Nat → Option Nat → H → RM (Option (H × Nat))} (coded : H → Bool)
include hK

theorem kExtKeep_lazyQuickH (depth j : Nat) (a b : H) : KExtKeep (lazyQuickHF2 K depth j a b) := by
  unfold lazyQuickHF2
  refine kExtKeep_bind (kExtKeep_quickDefEqH hK depth a b) (fun o => ?_)
  split <;> exact kExtKeep_pure _

omit hK in
theorem kExtKeep_limitH (r : Nat) (o : H) : KExtKeep (limitH fe coded r o) := by
  unfold limitH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE o)) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_headViewH o)) (fun w => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_levelsNilQH _)) (fun _ => ?_)
      exact kExtKeep_ite (kExtKeep_pure _) (kExtKeep_pure _)
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

omit hK in
theorem kExtKeep_headLamValueH (g : H) : KExtKeep (lazyStepH.headLamValueH fe g) := by
  unfold lazyStepH.headLamValueH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE g)) (fun v => ?_)
  split
  · refine kExtKeep_bind (by first
      | exact kExtKeep_of_stateSame (kStateSame_Red_findC fe _)
      | exact kExtKeep_of_stateSame (kStateSame_findC fe _)) (fun o => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE _)) (fun w => ?_)
      split <;> exact kExtKeep_pure _
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

theorem kExtKeep_lazyUnfoldA (hUW : ∀ d lim e, KExtKeep (UW d lim e)) (depth : Nat) (lim : Option Nat) (a b : H) :
    KExtKeep (lazyUnfoldAF2 K UW depth lim a b) := by
  unfold lazyUnfoldAF2
  refine kExtKeep_bind (hUW _ _ _) (fun o => ?_)
  split
  · exact kExtKeep_lazyQuickH hK _ _ _ _
  · exact kExtKeep_pure _

theorem kExtKeep_lazyUnfoldB (hUW : ∀ d lim e, KExtKeep (UW d lim e)) (depth : Nat) (lim : Option Nat) (a b : H) :
    KExtKeep (lazyUnfoldBF2 K UW depth lim a b) := by
  unfold lazyUnfoldBF2
  refine kExtKeep_bind (hUW _ _ _) (fun o => ?_)
  split
  · exact kExtKeep_lazyQuickH hK _ _ _ _
  · exact kExtKeep_pure _

theorem kExtKeep_lazyBoth (hUW : ∀ d lim e, KExtKeep (UW d lim e)) (depth : Nat) (a b : H) : KExtKeep (lazyStepH.bothF2 K UW depth a b) := by
  unfold lazyStepH.bothF2
  refine kExtKeep_bind (hUW _ _ _) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (hUW _ _ _) (fun o' => ?_)
    split
    · exact kExtKeep_pure _
    · exact kExtKeep_lazyQuickH hK _ _ _ _

set_option maxHeartbeats 2000000 in
/-- **One step of the loop.** -/
theorem kExtKeep_lazyStepH (hUW : ∀ d lim e, KExtKeep (UW d lim e)) (depth : Nat) (a b : H) : KExtKeep (lazyStepHF2 eager K fe UW coded depth a b) := by
  unfold lazyStepHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_unfoldableHeadH fe a)) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_unfoldableHeadH fe b)) (fun _ => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (M3a.kExtKeep_Red_strOfListExpandH _ _ _) (fun o => ?_)
    split
    · exact kExtKeep_lazyQuickH hK _ _ _ _
    · refine kExtKeep_bind (kExtKeep_tryUnfoldProjAppH hK _ _) (fun o' => ?_)
      split
      · exact kExtKeep_lazyQuickH hK _ _ _ _
      · exact kExtKeep_bind (kExtKeep_limitH fe coded _ _) (fun _ => kExtKeep_lazyUnfoldA hK hUW _ _ _ _)
  · refine kExtKeep_bind (M3a.kExtKeep_Red_strOfListExpandH _ _ _) (fun o => ?_)
    split
    · exact kExtKeep_lazyQuickH hK _ _ _ _
    · refine kExtKeep_bind (kExtKeep_tryUnfoldProjAppH hK _ _) (fun o' => ?_)
      split
      · exact kExtKeep_lazyQuickH hK _ _ _ _
      · exact kExtKeep_bind (kExtKeep_limitH fe coded _ _) (fun _ => kExtKeep_lazyUnfoldB hK hUW _ _ _ _)
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_headHintH fe a)) (fun ha => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_headHintH fe b)) (fun hb => ?_)
    refine kExtKeep_ite (kExtKeep_bind (kExtKeep_limitH fe coded _ _) (fun _ => kExtKeep_lazyUnfoldA hK hUW _ _ _ _)) ?_
    refine kExtKeep_ite (kExtKeep_bind (kExtKeep_limitH fe coded _ _) (fun _ => kExtKeep_lazyUnfoldB hK hUW _ _ _ _)) ?_
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_sameConstHeadsH a b)) (fun same => ?_)
    refine kExtKeep_bind (kExtKeep_ite (kExtKeep_defeqSpineH hK _ _ _ _ _) (kExtKeep_pure _)) (fun c => ?_)
    refine kExtKeep_ite (kExtKeep_pure _) ?_
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn _)) (fun ga => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn _)) (fun gb => ?_)
    refine kExtKeep_bind (kExtKeep_ite (kExtKeep_headLamValueH fe _) (kExtKeep_pure _)) (fun o => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_projFieldH hK fe eager _ _ _ _) (fun r => ?_)
      split
      · exact kExtKeep_pure _
      · exact kExtKeep_lazyBoth hK hUW _ _ _
    · exact kExtKeep_lazyBoth hK hUW _ _ _

/-- **`lazyLoopH`.** -/
theorem kExtKeep_lazyLoopH (hUW : ∀ d lim e, KExtKeep (UW d lim e)) (depth : Nat) : ∀ (n : Nat) (a b : H), KExtKeep (lazyLoopHF2 eager K fe UW coded depth n a b) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro a b
  cases n with
  | zero => rw [lazyLoopHF2]; exact kExtKeep_throw _
  | succ n =>
    rw [lazyLoopHF2]
    refine kExtKeep_bind (kExtKeep_defeqOffsetH hK fe depth a b) (fun o => ?_)
    split
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_hasFvarH a)) (fun _ => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_hasFvarH b)) (fun _ => ?_)
      refine kExtKeep_bind (kExtKeep_ite (M3c.kExtKeep_reduceNatH hK _ _ _) (kExtKeep_pure _)) (fun o₁ => ?_)
      split
      · exact kExtKeep_bind (hK.defeq _ _ _) (fun _ => kExtKeep_pure _)
      · refine kExtKeep_bind (kExtKeep_ite (M3c.kExtKeep_reduceNatH hK _ _ _) (kExtKeep_pure _)) (fun o₂ => ?_)
        split
        · exact kExtKeep_bind (hK.defeq _ _ _) (fun _ => kExtKeep_pure _)
        · refine kExtKeep_bind (kExtKeep_lazyStepH hK eager fe coded hUW depth _ _) (fun st => ?_)
          split
          · by_cases hj : ‹Nat› ≤ n
            · rw [ite_eq_left hj]; exact ih _ (by lia) _ _
            · rw [ite_eq_right hj]; exact kExtKeep_throw _
          · exact kExtKeep_ite (kExtKeep_pure _) (kExtKeep_throw _)
          · exact kExtKeep_pure _

end Loop

/-! ## The comparison's body around any loop -/

section Body

variable {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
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

theorem kExtKeep_defeqLazyLH (hPI : ∀ d a b, KExtKeep (PI d a b)) (hLDS : ∀ d a b, KExtKeep (LDS d a b)) (hLR : ∀ d a b, KExtKeep (LR d a b)) (depth : Nat) (a b : H) :
    KExtKeep (defeqLazyLHF2 eager K fe PI LDS LR depth a b) := by
  unfold defeqLazyLHF2
  refine kExtKeep_bind (kExtKeep_quickDefEqH hK depth a b) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (hPI depth a b) (fun _ => ?_)
    refine kExtKeep_ite (kExtKeep_pure _) ?_
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_pairIndH fe a b)) (fun t => ?_)
    refine kExtKeep_bind (hK.whnfCore _ _ _) (fun a' => ?_)
    refine kExtKeep_bind (hK.whnfCore _ _ _) (fun b' => ?_)
    refine kExtKeep_bind (kExtKeep_quickDefEqH hK depth a' b') (fun o' => ?_)
    split
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (kExtKeep_ite (kExtKeep_pure _) (hLR depth a' b')) (fun r => ?_)
      split
      · exact kExtKeep_pure _
      · refine kExtKeep_bind (kExtKeep_defeqProjPairGH hK fe LDS hLDS depth _ _) (fun _ => ?_)
        refine kExtKeep_ite (kExtKeep_pure _) ?_
        refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_headIsProjH _)) (fun _ => ?_)
        refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_headIsProjH _)) (fun _ => ?_)
        refine kExtKeep_ite (kExtKeep_defeqStuckH hK eager fe depth _ _) ?_
        refine kExtKeep_bind (hK.whnfCore _ _ _) (fun a₂ => ?_)
        refine kExtKeep_bind (hK.whnfCore _ _ _) (fun b₂ => ?_)
        refine kExtKeep_ite (kExtKeep_defeqStuckH hK eager fe depth _ _) ?_
        exact hK.defeq _ _ _

/-- **The body**, for every lazy procedure. -/
theorem kExtKeep_defeqBodyLH (hDL : ∀ d a b, KExtKeep (DL d a b)) (depth : Nat) (a b : H) : KExtKeep (defeqBodyLH eager K fe DL depth a b) := by
  unfold defeqBodyLH
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_ctorTargetForH fe eager a b))
    (fun o => ?_)
  split
  · refine kExtKeep_bind (hK.whnf _ _) (fun w => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_ctorHeadAgainstH fe _ _))
      (fun o' => ?_)
    split
    · exact hDL depth _ _
    · exact kExtKeep_pure _
    · exact hDL depth a b
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_ctorTargetForH fe eager b a))
      (fun o => ?_)
    split
    · refine kExtKeep_bind (hK.whnf _ _) (fun w => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_ctorHeadAgainstH fe _ _))
        (fun o' => ?_)
      split
      · exact hDL depth _ _
      · exact kExtKeep_pure _
      · exact hDL depth a b
    · exact hDL depth a b

end Body

end ConLecheX86.F2.Prove.F11.ExtKeep.Defeq
