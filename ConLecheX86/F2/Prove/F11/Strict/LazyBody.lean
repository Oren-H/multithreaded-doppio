import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.Prove.F11.Strict.Record
import ConLecheX86.F2.Prove.F11.Strict.Walks
import ConLecheX86.F2.Prove.F11.Strict.Mask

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

theorem st_projFieldDefH (fe : EnvV) (f : H) : St dd (projFieldDefH fe f) := by
  unfold projFieldDefH
  refine st_bind (rd_Red_appFn f) (fun hd => ?_)
  refine st_bind (rd_viewE hd) (fun v => ?_)
  split
  · refine st_get_bind (fun _ => rfl) (fun st => ?_)
    refine st_ite (st_pure _) ?_
    refine st_bind (by first
      | exact rd_Red_findC fe _
      | exact rd_findC fe _) (fun o => ?_)
    split <;> exact st_pure _
  · exact st_pure _

theorem st_projFieldOfH {K : KnotH} (hK : StKnot K) (fe : EnvV) (depth : Nat) (f sn : H) (i : Nat) : St depth (projFieldOfHF2 K fe depth f sn i) := by
  unfold projFieldOfHF2
  refine st_bind (rd_Red_appFn f) (fun hd => ?_)
  refine st_bind (rd_viewE hd) (fun v => ?_)
  split
  · refine st_get_bind (fun _ => rfl) (fun st => ?_)
    refine st_ite (st_pure _) ?_
    refine st_bind (by first
      | exact rd_Red_findC fe _
      | exact rd_findC fe _) (fun o => ?_)
    split
    · refine st_bind (st_mkProjH _ _ _) (fun p => ?_)
      exact st_bind (hK.whnfCore _ _ _) (fun _ => st_pure _)
    · exact st_pure _
  · exact st_pure _

theorem st_mkApp2H : ∀ (xy : List (H × H)) (p q : H), St dd (mkApp2HF2 p q xy)
  | [], _, _ => by unfold mkApp2HF2; exact st_pure _
  | (x, y) :: r, p, q => by
    unfold mkApp2HF2
    refine st_bind (M3c.st_Red_mkApp _ _) (fun p' => ?_)
    exact st_bind (M3c.st_Red_mkApp _ _) (fun q' => st_mkApp2H r p' q')

theorem st_projFieldTwoH {K : KnotH} (hK : StKnot K) (depth : Nat) (w w' : H) (xy : List (H × H)) : St depth (projFieldTwoHF2 K depth w w' xy) := by
  unfold projFieldTwoHF2
  refine st_bind (st_mkApp2H _ _ _) (fun pq => ?_)
  refine st_bind (hK.whnfCore _ _ _) (fun a => ?_)
  refine st_bind (hK.whnfCore _ _ _) (fun b => ?_)
  exact st_ite (st_pure _) (hK.defeq _ _ _)

theorem st_askPairsH {K : KnotH} (hK : StKnot K) (depth : Nat) : ∀ xy : List (H × H), St depth (askPairsH K depth xy)
  | [] => by unfold askPairsH; exact st_pure _
  | (x, y) :: r => by
    unfold askPairsH
    refine st_ite (st_askPairsH hK depth r) ?_
    exact st_bind (hK.defeq _ _ _) (fun _ => st_ite (st_askPairsH hK depth r) (st_pure _))

theorem st_askRowH {K : KnotH} (hK : StKnot K) (depth : Nat) (xy : List (H × H)) : ∀ r : List Nat, St depth (askRowH K depth xy r)
  | [] => by unfold askRowH; exact st_pure _
  | j :: r => by
    unfold askRowH
    split
    · exact st_throw _
    · refine st_ite (st_askRowH hK depth xy r) ?_
      exact st_bind (hK.defeq _ _ _) (fun _ => st_ite (st_askRowH hK depth xy r) (st_pure _))

theorem st_projFieldMaskH {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool) (depth : Nat) (w : H) (xy : List (H × H)) :
    St depth (projFieldMaskHF2 K fe eager depth w xy) := by
  unfold projFieldMaskHF2
  split
  · exact st_projFieldTwoH hK _ _ _ _
  · refine st_bind (st_projMaskH fe w _) (fun x => ?_)
    split
    · exact st_projFieldTwoH hK _ _ _ _
    · exact st_bind (st_askRowH hK _ _ _) (fun _ => st_ite (st_pure _) (st_projFieldTwoH hK _ _ _ _))

theorem st_projFieldH {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool) (depth : Nat) (a b v : H) : St depth (projFieldHF2 K fe eager depth a b v) := by
  unfold projFieldHF2 projFnH
  refine st_bind (st_projFnGo _ _ _) (fun o => ?_)
  split
  · exact st_pure _
  · refine st_bind (rd_Red_appFn _) (fun ha => ?_)
    refine st_bind (rd_Red_appFn _) (fun hb => ?_)
    refine st_bind (rd_Red_appArgs _) (fun as => ?_)
    refine st_bind (rd_Red_appArgs _) (fun bs => ?_)
    refine st_ite ?_ (st_pure _)
    refine st_bind (st_maskLbr _) (fun _ => st_ite (st_pure _) ?_)
    refine st_bind (st_maskLbr _) (fun _ => st_ite (st_pure _) ?_)
    split
    · refine st_ite (st_pure _) ?_
      refine st_bind (st_projFieldDefH fe _) (fun _ => ?_)
      refine st_ite (st_pure _) ?_
      refine st_bind (st_projFieldOfH hK fe _ _ _ _) (fun wf => ?_)
      split
      · exact st_pure _
      · refine st_ite (st_ite (st_pure _) ?_) ?_
        · split
          · exact st_bind (st_projFieldMaskH hK fe eager _ _ _) (fun _ => st_pure _)
          · exact st_bind (st_askPairsH hK _ _) (fun _ => st_ite (st_pure _) (st_pure _))
        · split
          · exact st_pure _
          · refine st_bind (st_projFieldOfH hK fe _ _ _ _) (fun wg => ?_)
            split
            · exact st_bind (st_ite (st_projFieldMaskH hK fe eager _ _ _) (st_projFieldTwoH hK _ _ _ _)) (fun _ => st_pure _)
            · exact st_pure _
    · exact st_pure _

section Loop

variable {K : KnotH} (hK : StKnot K) (eager : Bool) (fe : EnvV) {UW : Nat → Option Nat → H → RM (Option (H × Nat))} (coded : H → Bool)

include hK

theorem st_lazyQuickH (depth j : Nat) (a b : H) : St depth (lazyQuickHF2 K depth j a b) := by
  unfold lazyQuickHF2
  refine st_bind (st_quickDefEqH hK depth a b) (fun o => ?_)
  split <;> exact st_pure _

omit hK in
theorem st_limitH (r : Nat) (o : H) : St dd (limitH fe coded r o) := by
  unfold limitH
  refine st_bind (rd_viewE o) (fun v => ?_)
  split
  · refine st_bind (rd_headViewH o) (fun w => ?_)
    split
    · refine st_bind (rd_levelsNilQH _) (fun _ => ?_)
      exact st_ite (st_pure _) (st_pure _)
    · exact st_pure _
  · exact st_pure _

omit hK in
theorem st_headLamValueH (g : H) : St dd (lazyStepH.headLamValueH fe g) := by
  unfold lazyStepH.headLamValueH
  refine st_bind (rd_viewE g) (fun v => ?_)
  split
  · refine st_bind (by first
      | exact rd_Red_findC fe _
      | exact rd_findC fe _) (fun o => ?_)
    split
    · refine st_bind (rd_viewE _) (fun w => ?_)
      split <;> exact st_pure _
    · exact st_pure _
  · exact st_pure _

theorem st_lazyUnfoldA (hUW : ∀ d lim e, St d (UW d lim e)) (depth : Nat) (lim : Option Nat) (a b : H) :
    St depth (lazyUnfoldAF2 K UW depth lim a b) := by
  unfold lazyUnfoldAF2
  refine st_bind (hUW _ _ _) (fun o => ?_)
  split
  · exact st_lazyQuickH hK _ _ _ _
  · exact st_pure _

theorem st_lazyUnfoldB (hUW : ∀ d lim e, St d (UW d lim e)) (depth : Nat) (lim : Option Nat) (a b : H) :
    St depth (lazyUnfoldBF2 K UW depth lim a b) := by
  unfold lazyUnfoldBF2
  refine st_bind (hUW _ _ _) (fun o => ?_)
  split
  · exact st_lazyQuickH hK _ _ _ _
  · exact st_pure _

theorem st_lazyBoth (hUW : ∀ d lim e, St d (UW d lim e)) (depth : Nat) (a b : H) : St depth (lazyStepH.bothF2 K UW depth a b) := by
  unfold lazyStepH.bothF2
  refine st_bind (hUW _ _ _) (fun o => ?_)
  split
  · exact st_pure _
  · refine st_bind (hUW _ _ _) (fun o' => ?_)
    split
    · exact st_pure _
    · exact st_lazyQuickH hK _ _ _ _

set_option maxHeartbeats 2000000 in
theorem st_lazyStepH (hUW : ∀ d lim e, St d (UW d lim e)) (depth : Nat) (a b : H) : St depth (lazyStepHF2 eager K fe UW coded depth a b) := by
  unfold lazyStepHF2
  refine st_bind (rd_unfoldableHeadH fe a) (fun _ => ?_)
  refine st_bind (rd_unfoldableHeadH fe b) (fun _ => ?_)
  split
  · exact st_pure _
  · refine st_bind (M3a.st_Red_strOfListExpandH _ _ _) (fun o => ?_)
    split
    · exact st_lazyQuickH hK _ _ _ _
    · refine st_bind (st_tryUnfoldProjAppH hK _ _) (fun o' => ?_)
      split
      · exact st_lazyQuickH hK _ _ _ _
      · exact st_bind (st_limitH fe coded _ _) (fun _ => st_lazyUnfoldA hK hUW _ _ _ _)
  · refine st_bind (M3a.st_Red_strOfListExpandH _ _ _) (fun o => ?_)
    split
    · exact st_lazyQuickH hK _ _ _ _
    · refine st_bind (st_tryUnfoldProjAppH hK _ _) (fun o' => ?_)
      split
      · exact st_lazyQuickH hK _ _ _ _
      · exact st_bind (st_limitH fe coded _ _) (fun _ => st_lazyUnfoldB hK hUW _ _ _ _)
  · refine st_bind (rd_headHintH fe a) (fun ha => ?_)
    refine st_bind (rd_headHintH fe b) (fun hb => ?_)
    refine st_ite (st_bind (st_limitH fe coded _ _) (fun _ => st_lazyUnfoldA hK hUW _ _ _ _)) ?_
    refine st_ite (st_bind (st_limitH fe coded _ _) (fun _ => st_lazyUnfoldB hK hUW _ _ _ _)) ?_
    refine st_bind (rd_sameConstHeadsH a b) (fun same => ?_)
    refine st_bind (st_ite (st_defeqSpineH hK _ _ _ _ _) (st_pure _)) (fun c => ?_)
    refine st_ite (st_pure _) ?_
    refine st_bind (rd_Red_appFn _) (fun ga => ?_)
    refine st_bind (rd_Red_appFn _) (fun gb => ?_)
    refine st_bind (st_ite (st_headLamValueH fe _) (st_pure _)) (fun o => ?_)
    split
    · refine st_bind (st_projFieldH hK fe eager _ _ _ _) (fun r => ?_)
      split
      · exact st_pure _
      · exact st_lazyBoth hK hUW _ _ _
    · exact st_lazyBoth hK hUW _ _ _

theorem st_lazyLoopH (hUW : ∀ d lim e, St d (UW d lim e)) (depth : Nat) : ∀ (n : Nat) (a b : H), St depth (lazyLoopHF2 eager K fe UW coded depth n a b) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro a b
  cases n with
  | zero => rw [lazyLoopHF2]; exact st_throw _
  | succ n =>
    rw [lazyLoopHF2]
    refine st_bind (st_defeqOffsetH hK fe depth a b) (fun o => ?_)
    split
    · exact st_pure _
    · refine st_bind (rd_hasFvarH a) (fun _ => ?_)
      refine st_bind (rd_hasFvarH b) (fun _ => ?_)
      refine st_bind (st_ite (M3c.st_reduceNatH hK _ _ _) (st_pure _)) (fun o₁ => ?_)
      split
      · exact st_bind (hK.defeq _ _ _) (fun _ => st_pure _)
      · refine st_bind (st_ite (M3c.st_reduceNatH hK _ _ _) (st_pure _)) (fun o₂ => ?_)
        split
        · exact st_bind (hK.defeq _ _ _) (fun _ => st_pure _)
        · refine st_bind (st_lazyStepH hK eager fe coded hUW depth _ _) (fun st => ?_)
          split
          · by_cases hj : ‹Nat› ≤ n
            · rw [ite_eq_left hj]; exact ih _ (by lia) _ _
            · rw [ite_eq_right hj]; exact st_throw _
          · exact st_ite (st_pure _) (st_throw _)
          · exact st_pure _

end Loop

section Body

variable {K : KnotH} (hK : StKnot K) (eager : Bool) (fe : EnvV)

variable {PI : Nat → H → H → RM Bool} {LDS : Nat → H → H → RM DeltaStepH} {LR : Nat → H → H → RM LazyResH} {DL : Nat → H → H → RM Bool}

include hK

omit hK in
theorem rd_indAppH (e : H) : St dd (indAppH fe e) := by
  unfold indAppH
  refine st_bind (rd_viewE e) (fun v => ?_)
  split
  · refine st_bind (rd_headViewH e) (fun w => ?_)
    split
    · refine st_get_bind (fun _ => rfl) (fun s => ?_)
      split <;> exact st_pure _
    · exact st_pure _
  · exact st_pure _

omit hK in
theorem rd_pairIndH (a b : H) : St dd (pairIndH fe a b) := by
  unfold pairIndH
  refine st_bind (rd_indAppH fe a) (fun t => ?_)
  split
  · exact rd_indAppH fe b
  · exact st_pure _

theorem st_defeqLazyLH (hPI : ∀ d a b, St d (PI d a b)) (hLDS : ∀ d a b, St d (LDS d a b)) (hLR : ∀ d a b, St d (LR d a b)) (depth : Nat) (a b : H) :
    St depth (defeqLazyLHF2 eager K fe PI LDS LR depth a b) := by
  unfold defeqLazyLHF2
  refine st_bind (st_quickDefEqH hK depth a b) (fun o => ?_)
  split
  · exact st_pure _
  · refine st_bind (hPI depth a b) (fun _ => ?_)
    refine st_ite (st_pure _) ?_
    refine st_bind (rd_pairIndH fe a b) (fun t => ?_)
    refine st_bind (hK.whnfCore _ _ _) (fun a' => ?_)
    refine st_bind (hK.whnfCore _ _ _) (fun b' => ?_)
    refine st_bind (st_quickDefEqH hK depth a' b') (fun o' => ?_)
    split
    · exact st_pure _
    · refine st_bind (st_ite (st_pure _) (hLR depth a' b')) (fun r => ?_)
      split
      · exact st_pure _
      · refine st_bind (st_defeqProjPairGH hK fe LDS hLDS depth _ _) (fun _ => ?_)
        refine st_ite (st_pure _) ?_
        refine st_bind (rd_headIsProjH _) (fun _ => ?_)
        refine st_bind (rd_headIsProjH _) (fun _ => ?_)
        refine st_ite (st_defeqStuckH hK eager fe depth _ _) ?_
        refine st_bind (hK.whnfCore _ _ _) (fun a₂ => ?_)
        refine st_bind (hK.whnfCore _ _ _) (fun b₂ => ?_)
        refine st_ite (st_defeqStuckH hK eager fe depth _ _) ?_
        exact hK.defeq _ _ _

theorem st_defeqBodyLH (hDL : ∀ d a b, St d (DL d a b)) (depth : Nat) (a b : H) : St depth (defeqBodyLH eager K fe DL depth a b) := by
  unfold defeqBodyLH
  refine st_ite (st_pure _) ?_
  refine st_bind (rd_ctorTargetForH fe eager a b)
    (fun o => ?_)
  split
  · refine st_bind (hK.whnf _ _) (fun w => ?_)
    refine st_bind (rd_ctorHeadAgainstH fe _ _)
      (fun o' => ?_)
    split
    · exact hDL depth _ _
    · exact st_pure _
    · exact hDL depth a b
  · refine st_bind (rd_ctorTargetForH fe eager b a)
      (fun o => ?_)
    split
    · refine st_bind (hK.whnf _ _) (fun w => ?_)
      refine st_bind (rd_ctorHeadAgainstH fe _ _)
        (fun o' => ?_)
      split
      · exact hDL depth _ _
      · exact st_pure _
      · exact hDL depth a b
    · exact hDL depth a b

end Body

end ConLecheX86.F2.Prove.F11.Strict.Defeq
