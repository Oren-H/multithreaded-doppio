import ConLecheX86.F2.Compose.Values.HeadKeeps
import ConLecheX86.F2.Copies.BelowKeepH2
import ConLecheX86.F2.Prove.Head.Fns
import ConLecheX86.F2.Prove.Head.HotHeadKeeps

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
open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.Head

namespace ConLecheX86.F2.Compose.Values.KeepsU5

open ConLecheX86.Link.Head ConLecheX86.Model.WhnfCoreH ConLecheX86.Hand.Model.ProjLazy

/-! ## The iota step on the major alone, and the levels -/

theorem kDeclKeep_noCertNear (fe : EnvV) (isK : Bool) (T : H) (n : Nat) : KDeclKeep (WmIota.noCertNear fe isK T n) := by
  unfold WmIota.noCertNear noCertNearH
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun s => ?_)
  exact kDeclKeep_ite (kDeclKeep_of_stateSame (kStateSame_iotaNoCertH _ _ _ _)) (kDeclKeep_pure _)

/-- An entry of the kept answers about recursors is written. -/
theorem kDeclKeep_rkPut (x : Nat) (s : RkSlot) : KDeclKeep (rkPut x s) := kDeclKeep_modify (fun _ => rfl)

theorem kDeclKeep_rkKeep (fe : EnvV) (r cj b : H) (nf na : Nat) : KDeclKeep (rkKeep fe r cj b nf na) := by
  unfold rkKeep
  exact kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => kDeclKeep_ite (kDeclKeep_rkPut _ _) (kDeclKeep_pure _))

/-- The rule for a major made ready. -/
theorem kDeclKeep_ruleStep (fe : EnvV) (c r : H) (isK : Bool) (rules : List RecRuleH) (v : MajorViewH) : KDeclKeep (ruleStepHF2 fe c r isK rules v) := by
  unfold ruleStepHF2
  split
  · split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame <| kStateSame_Red_appArgsArr _) (fun _ => kDeclKeep_ite ?_ (kDeclKeep_pure _))
      refine kDeclKeep_bind (kDeclKeep_noCertNear _ _ _ _) (fun _ => kDeclKeep_ite ?_ (kDeclKeep_pure _))
      refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => ?_)
      exact kDeclKeep_bind (kDeclKeep_ruleBodyAtH _ (kDeclKeep_ruleBodyComputeF2 _) _) (fun _ => kDeclKeep_bind (kDeclKeep_rkKeep _ _ _ _ _ _) (fun _ => kDeclKeep_pure _))
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

/-- The short way. -/
theorem kDeclKeep_shortWay {k : KnotH} (hK : KnotKeeps k) (fe : EnvV) (e : Bool) (d : Nat) (c r : H) (isK : Bool) (rules : List RecRuleH) (m : H) :
    KDeclKeep (shortHF2 fe e k d c r isK rules m) := by
  unfold shortHF2
  refine kDeclKeep_bind (hK.whnf _ _) (fun _ => kDeclKeep_bind (kDeclKeep_litToCtorIfNatHF2 _ _ _) (fun _ => kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => ?_)))
  split
  · split
    · exact kDeclKeep_pure _
    · exact kDeclKeep_ruleStep _ _ _ _ _ _
  · exact kDeclKeep_bind (kDeclKeep_majorToCtorHF2 hK _ _ _ _ _ _ _) (fun _ => kDeclKeep_ruleStep _ _ _ _ _ _)
  · exact kDeclKeep_pure _

theorem kDeclKeep_slowWay {k : KnotH} (hK : KnotKeeps k) (fe : EnvV) (e : Bool) (d : Nat) (c r : H) (isK : Bool) (rules : List RecRuleH) (m : H) :
    KDeclKeep (slowHF2 fe e k d c r isK rules m) := by
  unfold slowHF2
  exact kDeclKeep_bind (kDeclKeep_prepareMajorHF2 hK _ _ _ _ _ _ _) (fun _ => kDeclKeep_ruleStep _ _ _ _ _ _)

/-- A major that is no constructor's application as it stands. -/
theorem kDeclKeep_prepWay {k : KnotH} (hK : KnotKeeps k) (fe : EnvV) (e : Bool) (d : Nat) (c r : H) (cv : CValH) (mI : Nat) (isK : Bool) (rules : List RecRuleH)
    (m : H) : KDeclKeep (prepHF2 fe e k d c r cv mI isK rules m) := by
  unfold prepHF2
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => kDeclKeep_ite (kDeclKeep_shortWay hK _ _ _ _ _ _ _ _) (kDeclKeep_ite (kDeclKeep_ite ?_ (kDeclKeep_slowWay hK _ _ _ _ _ _ _ _)) (kDeclKeep_pure _)))
  exact kDeclKeep_bind (kDeclKeep_rkPut _ _) (fun _ => kDeclKeep_shortWay hK _ _ _ _ _ _ _ _)

/-- **`wm_iota`'s model declares nothing.** -/
theorem kDeclKeep_wmIota {k : KnotH} (hK : KnotKeeps k) (fe : EnvV) (e : Bool) (d : Nat) (c r : H) (cv : CValH) (mI : Nat) (isK : Bool) (rules : List RecRuleH)
    (m : H) : KDeclKeep (WmIota.wmIotaHF2 fe e k d c r cv mI isK rules m) := by
  unfold WmIota.wmIotaHF2 ConLecheX86.Link.Head.wmIotaHF2
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => ?_)
  dsimp only
  split
  · refine kDeclKeep_ite (kDeclKeep_ite (kDeclKeep_prepWay hK _ _ _ _ _ _ _ _ _ _) (kDeclKeep_ite (kDeclKeep_slowWay hK _ _ _ _ _ _ _ _) (kDeclKeep_pure _))) ?_
    split
    · exact kDeclKeep_pure _
    · exact kDeclKeep_ite (kDeclKeep_ruleStep _ _ _ _ _ _) (kDeclKeep_pure _)
  · exact kDeclKeep_ite (kDeclKeep_slowWay hK _ _ _ _ _ _ _ _) (kDeclKeep_pure _)
  · exact kDeclKeep_prepWay hK _ _ _ _ _ _ _ _ _ _

/-- **`wm_lv`'s model declares nothing.** -/
theorem kDeclKeep_wmLv (fe : EnvV) (t L : H) : KDeclKeep (wmLvHF2 fe t L) :=
  ConLecheX86.Hand.Prove.F11.KnotKeepWhnfCoreP.kDeclKeep_constInstHF2 fe L t

/-! ## Building what a slot stands for -/

theorem admissible_keeps4 {α A B D E : Type} (R : RState → RState → Prop) :
    Lean.Order.admissible (fun f : A → B → D → E → RM α => ∀ a b d e, Keeps R (f a b d e)) :=
  Lean.Order.admissible_pi_apply (P := fun _ (g : B → D → E → RM α) => ∀ b d e, Keeps R (g b d e)) (fun _ => admissible_keeps3 R)

/-- **A slot built, a term under an environment with and without levels, the environment's slots**: the four together, by the induction of their common
fixpoint. -/
theorem kDeclKeep_force {lr : H → H → Array H → RM H} (hlr : ∀ L t args, KDeclKeep (lr L t args)) :
    (∀ A i, KDeclKeep (wmForceHF2 lr A i)) ∧ (∀ A t e L, KDeclKeep (wmInstLHF2 lr A t e L)) ∧ (∀ A e n, KDeclKeep (wmSlotsHF2 lr A e n)) ∧
      ∀ A t e, KDeclKeep (wmInstHF2 lr A t e) := by
  refine wmForceHF2.mutual_fixpoint_induct lr _ _ _ _ (admissible_keeps2 _) (admissible_keeps4 _) (admissible_keeps3 _) (admissible_keeps3 _) ?_ ?_ ?_ ?_
  · intro fL fI ihL ihI A i
    dsimp only
    refine kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_ite (kDeclKeep_pure _) ?_)
    split
    · exact kDeclKeep_bind (ihI _ _ _) (fun _ => kDeclKeep_pure _)
    · exact kDeclKeep_bind (ihL _ _ _ _) (fun _ => kDeclKeep_pure _)
  · intro fS ihS A t e L
    dsimp only
    refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => ?_)
    exact kDeclKeep_bind (ihS _ _ _) (fun _ => kDeclKeep_bind (kDeclKeep_asks (hlr _ _ _)) (fun _ => kDeclKeep_pure _))
  · intro fF fS ihF ihS A e n
    cases n with
    | zero => exact kDeclKeep_pure _
    | succ n =>
      dsimp only
      exact kDeclKeep_ite (ihS _ _ _) (kDeclKeep_bind (ihF _ _) (fun _ => ihS _ _ _))
  · intro fS ihS A t e
    dsimp only
    refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) ?_)
    exact kDeclKeep_bind (ihS _ _ _) (fun _ => kDeclKeep_bind (ConLecheX86.Hand.Prove.F11.KnotKeepWhnfCoreP.kDeclKeep_askRangeHF2 _ _ _ _) (fun _ => kDeclKeep_pure _))

/-! ## The record -/

theorem kDeclKeep_xSeenBy (pe : H) (i : Nat) : KDeclKeep (ConLecheX86.Hand.Model.SeenBy.xSeenByH pe i) := by
  intro s s' a h
  rw [ConLecheX86.Hand.Model.SeenBy.xSeenByH_run] at h
  cases h
  have hs : (ConLecheX86.Hand.Model.SeenBy.seenByPut s pe i).store = s.store := by
    unfold ConLecheX86.Hand.Model.SeenBy.seenByPut
    split
    · exact store_xPut _ _ _
    · rfl
  show DeclFlags _ _
  rw [hs]

theorem kDeclKeep_askSeenBy (pe : H) (i : Nat) : KDeclKeep (ConLecheX86.Hand.Model.SeenBy.askSeenByH pe i) := by
  unfold ConLecheX86.Hand.Model.SeenBy.askSeenByH
  exact kDeclKeep_bind (kDeclKeep_xSeenBy pe i) (fun _ => kDeclKeep_ite (kDeclKeep_asks (kDeclKeep_pure _)) (kDeclKeep_pure _))

/-- The head form's put. -/
theorem kDeclKeep_wantPut1 (eager : Bool) (fe : EnvV) (a W : H) : KDeclKeep (wantPut1H eager fe a W) := by
  unfold wantPut1H
  refine kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_bind (kDeclKeep_freshH fe a) (fun _ => kDeclKeep_modify (fun s => ?_)))
  split
  · rw [show (RState.putWRaw s a W).store = s.store from ConLecheX86.Prove.F11.EnvKeepRead.Knot.store_xPut _ _ _]
  · rfl

/-- **`FnsKeep` for the text's record**: no routine beside the machine declares anything, given the same of the walk `lr`, of the counts' table and of the knot. -/
theorem fnsKeep_wmC {lr : EnvV → H → H → Array H → RM H} {ask : H → RM Bool} (hlr : ∀ fe L t args, KDeclKeep (lr fe L t args)) (hask : ∀ h, KDeclKeep (ask h))
    (fe : EnvV) (e : Bool) {K : KnotH} (hK : KnotKeeps K) : FnsKeep (wmC lr ask fe e K) where
  force := (kDeclKeep_force (hlr fe)).1
  inst := (kDeclKeep_force (hlr fe)).2.2.2
  lv := fun t L => kDeclKeep_asks (kDeclKeep_wmLv fe t L)
  lr := hlr fe
  iota := fun d c us ci x => by
    cases ci with
    | recInfo cv mI rP isK rules => exact kDeclKeep_wmIota hK _ _ _ _ _ _ _ _ _ _
    | _ => exact kDeclKeep_throw _
  iotaRec := fun d c us ci args => by
    cases ci with
    | recInfo cv mI rP isK rules => exact kDeclKeep_iotaRecHF2 hK _ _ _ _ _ _ _ _ _ _ _
    | _ => exact kDeclKeep_throw _
  seenBy := kDeclKeep_askSeenBy
  askRaw := hask
  enter := by
    intro s s' a h
    by_cases r : 24880 ≤ s.hm.room
    · rw [show (wmC lr ask fe e K).enter s = _ from enterM_yes r] at h; cases h; rfl
    · rw [show (wmC lr ask fe e K).enter s = _ from enterM_no r] at h; cases h; rfl
  leave := kDeclKeep_modify (fun _ => rfl)
  head := fun p d n => kDeclKeep_wmHead hK fe (numH fe) p d n
  apps := ConLecheX86.Prove.F11.KnotKeepM3c.kDeclKeep_Red_mkAppNF2
  keepHead := kDeclKeep_wantPut1 e fe

end ConLecheX86.F2.Compose.Values.KeepsU5
