import ConLecheX86.Prove.F11.KnotKeepWhnfCore
import ConLecheX86.M3c.Defeq

open Kraken.X64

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

namespace ConLecheX86.Prove.F11.KnotKeepDefeq

/-! ## The store reads the defeq procedure needs that the earlier parts did not -/

/-- `viewS`: a string node's string. -/
theorem kStateSame_viewS (h : H) : KStateSame (viewS h) := by
  intro s s' a hr
  unfold viewS at hr
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok hr
  obtain ⟨ha, hs⟩ := kGet_ok h1
  rw [ha, hs] at h2
  cases hv : s.store.viewS? h with
  | none => simp only [hv] at h2; exact (gen_throw_ok h2).elim
  | some v => simp only [hv] at h2; exact (gen_pure_ok h2).2

/-- `levelsH`: the level handles of a level list. -/
theorem kStateSame_levelsH (us : H) : KStateSame (levelsH us) := by
  intro s s' a hr
  unfold levelsH at hr
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok hr
  obtain ⟨ha, hs⟩ := kGet_ok h1
  rw [ha, hs] at h2
  cases hv : s.store.viewLs? us with
  | none => simp only [hv] at h2; exact (gen_throw_ok h2).elim
  | some v => simp only [hv] at h2; exact (gen_pure_ok h2).2

/-- `hasFvarH`: the decoded term's free-variable flag. -/
theorem kStateSame_hasFvarH (h : H) : KStateSame (M3c.hasFvarH h) := by
  unfold M3c.hasFvarH; exact kStateSame_get_pure _

/-- `mkFVarH`, `mkLamH`: one interned node each. -/
theorem kDeclKeep_mkFVarH (idx : Nat) (ty : H) : KDeclKeep (mkFVarH idx ty) := by
  unfold mkFVarH; exact kDeclKeep_mkE _

theorem kDeclKeep_mkLamH (t b : H) : KDeclKeep (mkLamH t b) := by
  unfold mkLamH; exact kDeclKeep_mkE _

/-- `mkProjH`: one interned projection node. -/
theorem kDeclKeep_mkProjH (S : H) (i : Nat) (e : H) : KDeclKeep (mkProjH S i e) := by
  unfold mkProjH; exact kDeclKeep_mkE _

/-- `M3c.projNodesH`: CoreC's `projNodesI` at the defeq layer - the `.proj T i b` nodes for the indices,
one interned node each. (M3a has a `projNodesH` of its own; both are needed, under their own names.) -/
theorem kDeclKeep_M3cProjNodesH (T b : H) :
    ∀ is : List Nat, KDeclKeep (M3c.projNodesH T b is) := by
  intro is
  induction is with
  | nil => unfold M3c.projNodesH; exact kDeclKeep_pure _
  | cons i rest ih =>
    unfold M3c.projNodesH
    refine kDeclKeep_bind (kDeclKeep_mkProjH _ _ _) (fun _ => ?_)
    exact kDeclKeep_bind ih (fun _ => kDeclKeep_pure _)

/-- `headViewH`: the spine head, viewed. -/
theorem kStateSame_headViewH (e : H) : KStateSame (headViewH e) := by
  unfold headViewH
  exact kStateSame_bind (kStateSame_Red_appFn e) (fun _ => kStateSame_viewE _)

/-- `liftFueledH`: an exhausted comparison declines; neither arm touches the store. -/
theorem kStateSame_liftFueledH {α : Type} (o : Option α) : KStateSame (liftFueledH o) := by
  cases o with
  | none => unfold liftFueledH; exact kStateSame_throw _
  | some a => unfold liftFueledH; exact kStateSame_pure _

/-- `isEquivLsH`: the two level lists read, then M3k's pairwise comparison. -/
theorem kDeclKeep_isEquivLsH (us vs : H) : KDeclKeep (isEquivLsH us vs) := by
  unfold isEquivLsH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_levelsH us)) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_levelsH vs)) (fun _ => ?_)
  exact kDeclKeep_isEquivListLH _ _

macro "sleaf" : tactic => `(tactic| first
  | exact kStateSame_pure _
  | exact kStateSame_throw _
  | exact kStateSame_get
  | exact kStateSame_viewE _
  | exact kStateSame_viewS _
  | exact kStateSame_levelsH _
  | exact kStateSame_levelsNilQH _
  | exact kStateSame_hasFvarH _
  | exact kStateSame_headViewH _
  | exact kStateSame_lsLen _
  | exact kStateSame_isLitH _
  | exact kStateSame_findC _ _
  | exact kStateSame_findTableC _ _
  | exact kStateSame_Red_appFn _
  | exact kStateSame_Red_appArgs _
  | exact kStateSame_Red_numArgs _
  | exact kStateSame_liftFueledH _)

macro "scone" : tactic => `(tactic|
  (repeat' (first
     | sleaf
     | refine kStateSame_bind ?_ (fun _ => ?_)
     | split)))

/-- `headHintH`: the head constant's reducibility hint. -/
theorem kStateSame_headHintH (fe : EnvV) (e : H) : KStateSame (headHintH fe e) := by
  unfold headHintH; scone

/-- `unfoldableHeadH`: a definition head at its own number of levels. -/
theorem kStateSame_unfoldableHeadH (fe : EnvV) (e : H) : KStateSame (unfoldableHeadH fe e) := by
  unfold unfoldableHeadH; scone

/-- `sameConstHeadsH`: two applications with the same constant head. -/
theorem kStateSame_sameConstHeadsH (a b : H) : KStateSame (sameConstHeadsH a b) := by
  unfold sameConstHeadsH; scone

/-- `etaCtorShapeH`: a saturated constructor application. -/
theorem kStateSame_etaCtorShapeH (fe : EnvV) (e : H) : KStateSame (etaCtorShapeH fe e) := by
  unfold etaCtorShapeH; scone

/-- `etaCtorPartialH`: how many arguments a partial constructor application still wants. -/
theorem kStateSame_etaCtorPartialH (fe : EnvV) (e : H) : KStateSame (etaCtorPartialH fe e) := by
  unfold etaCtorPartialH; scone

/-- `recMajorEtaH`: the single rule's family has η. -/
theorem kStateSame_recMajorEtaH (fe : EnvV) : ∀ rs : List RecRuleH,
    KStateSame (recMajorEtaH fe rs) := by
  intro rs
  match rs with
  | [] => unfold recMajorEtaH; exact kStateSame_pure _
  | [rl] => unfold recMajorEtaH; scone
  | _ :: _ :: _ => unfold recMajorEtaH; exact kStateSame_pure _

/-- `recEtaPartialH`: how many arguments a partial recursor application still wants. -/
theorem kStateSame_recEtaPartialH (fe : EnvV) (e : H) : KStateSame (recEtaPartialH fe e) := by
  unfold recEtaPartialH
  refine kStateSame_bind (kStateSame_headViewH e) (fun v => ?_)
  split
  · refine kStateSame_bind (kStateSame_findC _ _) (fun c => ?_)
    split
    · refine kStateSame_bind (kStateSame_Red_numArgs _) (fun _ => ?_)
      refine kStateSame_bind (kStateSame_recMajorEtaH fe _) (fun _ => ?_)
      split
      · exact kStateSame_pure _
      · exact kStateSame_pure _
    · exact kStateSame_pure _
  · exact kStateSame_pure _

/-- `ioNeutralH`: the spine head is not a λ, a `let` or a `bvar`. -/
theorem kStateSame_ioNeutralH (e : H) : KStateSame (ioNeutralH e) := by
  unfold ioNeutralH; scone

/-- `isForallEH`. -/
theorem kStateSame_isForallEH (e : H) : KStateSame (isForallEH e) := by
  unfold isForallEH; scone

/-- `isNatZeroH`. -/
theorem kStateSame_isNatZeroH (fe : EnvV) (e : H) : KStateSame (isNatZeroH fe e) := by
  unfold isNatZeroH; scone

/-- `natPredH?`: a literal's predecessor is interned, so this one keeps the numbers and not the store. -/
theorem kDeclKeep_natPredH? (fe : EnvV) (e : H) : KDeclKeep (natPredH? fe e) := by
  unfold natPredH?
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · exact kDeclKeep_bind (kDeclKeep_mkNatLitH _) (fun _ => kDeclKeep_pure _)
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE _)) (fun _ => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_levelsNilQH _)) (fun _ => ?_)
      split
      · split
        · exact kDeclKeep_pure _
        · exact kDeclKeep_pure _
      · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

/-- `headIsProjH`. -/
theorem kStateSame_headIsProjH (e : H) : KStateSame (headIsProjH e) := by
  unfold headIsProjH; scone

/-- `binderPairH?`: two λs or two ∀s. -/
theorem kStateSame_binderPairH? (lam : Bool) (a b : H) : KStateSame (binderPairH? lam a b) := by
  unfold binderPairH?; scone

/-- `ctorTargetH`, `ctorTargetForH`: the constructor a side could be compared against. -/
theorem kStateSame_ctorTargetH (fe : EnvV) (e : H) : KStateSame (ctorTargetH fe e) := by
  unfold ctorTargetH; scone

theorem kStateSame_ctorTargetForH (fe : EnvV) (eager : Bool) (o e : H) :
    KStateSame (ctorTargetForH fe eager o e) := by
  unfold ctorTargetForH
  refine kStateSame_bind (kStateSame_hasFvarH o) (fun _ => ?_)
  split
  · exact kStateSame_ctorTargetH _ _
  · exact kStateSame_pure _

/-- `ctorHeadAgainstH`. -/
theorem kStateSame_ctorHeadAgainstH (fe : EnvV) (c w : H) :
    KStateSame (ctorHeadAgainstH fe c w) := by
  unfold ctorHeadAgainstH; scone

macro "dleaf" : tactic => `(tactic| with_reducible (first
  | exact kDeclKeep_pure _
  | exact kDeclKeep_throw _
  | exact kDeclKeep_of_stateSame kStateSame_get
  | exact kDeclKeep_mkProjH _ _ _
  | exact kDeclKeep_M3cProjNodesH _ _ _
  | exact kDeclKeep_of_stateSame (kStateSame_viewE _)
  | exact kDeclKeep_of_stateSame (kStateSame_viewS _)
  | exact kDeclKeep_of_stateSame (kStateSame_levelsH _)
  | exact kDeclKeep_of_stateSame (kStateSame_levelsNilQH _)
  | exact kDeclKeep_of_stateSame (kStateSame_hasFvarH _)
  | exact kDeclKeep_of_stateSame (kStateSame_headViewH _)
  | exact kDeclKeep_of_stateSame (kStateSame_liftFueledH _)
  | exact kDeclKeep_of_stateSame (kStateSame_headHintH _ _)
  | exact kDeclKeep_of_stateSame (kStateSame_unfoldableHeadH _ _)
  | exact kDeclKeep_of_stateSame (kStateSame_sameConstHeadsH _ _)
  | exact kDeclKeep_of_stateSame (kStateSame_etaCtorShapeH _ _)
  | exact kDeclKeep_of_stateSame (kStateSame_etaCtorPartialH _ _)
  | exact kDeclKeep_of_stateSame (kStateSame_recEtaPartialH _ _)
  | exact kDeclKeep_of_stateSame (kStateSame_ioNeutralH _)
  | exact kDeclKeep_of_stateSame (kStateSame_isForallEH _)
  | exact kDeclKeep_of_stateSame (kStateSame_isNatZeroH _ _)
  | exact kDeclKeep_of_stateSame (kStateSame_headIsProjH _)
  | exact kDeclKeep_of_stateSame (kStateSame_binderPairH? _ _ _)
  | exact kDeclKeep_of_stateSame (kStateSame_ctorTargetForH _ _ _ _)
  | exact kDeclKeep_of_stateSame (kStateSame_ctorHeadAgainstH _ _ _)
  | exact kDeclKeep_of_stateSame (kStateSame_isLitH _)
  | exact kDeclKeep_of_stateSame (kStateSame_findC _ _)
  | exact kDeclKeep_of_stateSame (kStateSame_findTableC _ _)
  | exact kDeclKeep_of_stateSame (kStateSame_lsLen _)
  | exact kDeclKeep_of_stateSame (kStateSame_Red_appFn _)
  | exact kDeclKeep_of_stateSame (kStateSame_Red_appArgs _)
  | exact kDeclKeep_of_stateSame (kStateSame_Red_appArgsArr _)
  | exact kDeclKeep_of_stateSame (kStateSame_Red_numArgs _)
  | exact kDeclKeep_mkFVarH _ _
  | exact kDeclKeep_mkLamH _ _
  | exact kDeclKeep_mkAppH _ _
  | exact kDeclKeep_mkNatLitH _
  | exact kDeclKeep_abs1H _ _
  | exact kDeclKeep_levelZeroH
  | exact kDeclKeep_Red_mkE _
  | exact kDeclKeep_Red_inst1 _ _ _
  | exact kDeclKeep_Red_instRev _ _ _
  | exact kDeclKeep_Red_strLitH _
  | exact kDeclKeep_Red_strLitToCtor _
  | exact kDeclKeep_isEquivLsH _ _
  | exact kDeclKeep_isEquivLH _ _
  | exact kDeclKeep_isEquivListLH _ _
  | exact kDeclKeep_natPredH? _ _
  | exact kDeclKeep_projNodesH _ _ _
  | exact kDeclKeep_unfoldDefinitionH _ kDeclKeep_instLevelParamsH _))

/-- The cone: the leaves, then the knot's own record (given as the argument, so that no name has to be
guessed through macro hygiene), then the two combinators and `split`. -/
macro "dcone" h:ident : tactic => `(tactic|
  (repeat' (first
     | dleaf
     | with_reducible (first
        | exact KnotKeeps.whnf $h _ _
        | exact KnotKeeps.infer $h _ _
        | exact KnotKeeps.inferIO $h _ _
        | exact KnotKeeps.defeq $h _ _ _
        | exact KnotKeeps.whnfCore $h _ _ _
        | exact kDeclKeep_defEqListH $h _ _ _ _ _
        | exact kDeclKeep_proofIrrelH $h _ _ _ _ _
        | exact kDeclKeep_unitLikeLoopH $h _ _ _ _ _
        | exact kDeclKeep_reduceNatH $h _ _ _
        | exact kDeclKeep_reduceProjCoreH _ _ _ _
        | exact kDeclKeep_iotaRecAtH $h _ _ _ _)
     | with_reducible (refine kDeclKeep_ite ?_ ?_)
     | with_reducible (refine kDeclKeep_bind ?_ (fun _ => ?_))
     | split)))

set_option maxHeartbeats 1000000 in
/-- `defeqSpineH`: same constant head, same spine length, equivalent levels, arguments last to first. -/
theorem kDeclKeep_defeqSpineH {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KDeclKeep (defeqSpineH eager K fe depth a b) := by
  unfold defeqSpineH; dcone hK

set_option maxHeartbeats 1000000 in
/-- `propIrrelH`: the fast arms, then both io types' types whnf'd to sorts equivalent to `Prop`. -/
theorem kDeclKeep_propIrrelH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (depth : Nat) (a b : H) :
    KDeclKeep (propIrrelH K fe depth a b) := by
  unfold propIrrelH
  refine kDeclKeep_bind (kDeclKeep_proofPWLH fe a) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_proofPWLH fe b) (fun _ => ?_)
  dcone hK

set_option maxHeartbeats 1000000 in
/-- `structEtaCertWithH`: the structure-η certificate against a known target type. -/
theorem kDeclKeep_structEtaCertWithH {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b wtb : H) : KDeclKeep (structEtaCertWithH eager K fe depth a b wtb) := by
  unfold structEtaCertWithH; dcone hK

set_option maxHeartbeats 1000000 in
theorem kDeclKeep_structEtaFullH {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KDeclKeep (structEtaFullH eager K fe depth a b) := by
  unfold structEtaFullH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_etaCtorShapeH fe a)) (fun _ => ?_)
  refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
  refine kDeclKeep_bind (hK.inferIO _ _) (fun _ => ?_)
  refine kDeclKeep_bind (hK.whnf _ _) (fun _ => ?_)
  exact kDeclKeep_structEtaCertWithH hK eager fe depth a b _

set_option maxHeartbeats 1000000 in
/-- `structEtaExpandH`: `n` binders opened, then the full certificate. -/
theorem kDeclKeep_structEtaExpandH {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV) :
    ∀ (n depth : Nat) (a b t : H), KDeclKeep (structEtaExpandH eager K fe n depth a b t) := by
  intro n
  induction n with
  | zero =>
    intro depth a b t
    unfold structEtaExpandH
    exact kDeclKeep_structEtaFullH hK eager fe depth a b
  | succ n ih =>
    intro depth a b t
    unfold structEtaExpandH
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE t)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_mkFVarH _ _) (fun _ => ?_)
      refine kDeclKeep_bind (kDeclKeep_Red_inst1 _ _ _) (fun _ => ?_)
      refine kDeclKeep_bind (kDeclKeep_mkAppH _ _) (fun _ => ?_)
      refine kDeclKeep_bind (kDeclKeep_mkAppH _ _) (fun _ => ?_)
      exact ih _ _ _ _
    · exact kDeclKeep_pure _

set_option maxHeartbeats 1000000 in
/-- `structEtaCertH`: the saturated case, else the partial one through the expansion. -/
theorem kDeclKeep_structEtaCertH {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KDeclKeep (structEtaCertH eager K fe depth a b) := by
  unfold structEtaCertH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_etaCtorShapeH fe a)) (fun _ => ?_)
  refine kDeclKeep_ite (kDeclKeep_structEtaFullH hK eager fe depth a b) ?_
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_etaCtorPartialH fe a)) (fun o => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_ioNeutralH b)) (fun _ => ?_)
    refine kDeclKeep_ite (kDeclKeep_pure _) ?_
    refine kDeclKeep_bind (hK.inferIO _ _) (fun _ => ?_)
    refine kDeclKeep_bind (hK.inferIO _ _) (fun _ => ?_)
    refine kDeclKeep_bind (hK.defeq _ _ _) (fun _ => ?_)
    refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
    exact kDeclKeep_structEtaExpandH hK eager fe _ _ _ _ _
  · exact kDeclKeep_pure _

set_option maxHeartbeats 1000000 in
/-- `structUnitCertH`: both sides' io types unit-like and definitionally equal. -/
theorem kDeclKeep_structUnitCertH {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KDeclKeep (structUnitCertH eager K fe depth a b) := by
  unfold structUnitCertH; dcone hK

set_option maxHeartbeats 1000000 in
/-- `etaCertH`: λ-η with the body type checked. -/
theorem kDeclKeep_etaCertH {K : KnotH} (hK : KnotKeeps K) (depth : Nat) (ty₁ body₁ b : H) :
    KDeclKeep (etaCertH K depth ty₁ body₁ b) := by
  unfold etaCertH; dcone hK

set_option maxHeartbeats 1000000 in
/-- `recEtaTeleH`: the recursor's telescope opened, the ι step taken, the λ rebuilt. -/
theorem kDeclKeep_recEtaTeleH {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV) :
    ∀ (n depth : Nat) (f T : H), KDeclKeep (recEtaTeleH eager K fe n depth f T) := by
  intro n
  induction n with
  | zero =>
    intro depth f T
    unfold recEtaTeleH
    refine kDeclKeep_bind (kDeclKeep_iotaRecAtH hK fe eager depth f) (fun o => ?_)
    split
    · refine kDeclKeep_bind (hK.infer _ _) (fun _ => ?_)
      refine kDeclKeep_bind (hK.defeq _ _ _) (fun _ => ?_)
      split
      · exact kDeclKeep_pure _
      · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _
  | succ n ih =>
    intro depth f T
    unfold recEtaTeleH
    refine kDeclKeep_bind (hK.whnf _ _) (fun _ => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE _)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_mkFVarH _ _) (fun _ => ?_)
      refine kDeclKeep_bind (kDeclKeep_Red_inst1 _ _ _) (fun _ => ?_)
      refine kDeclKeep_bind (kDeclKeep_mkAppH _ _) (fun _ => ?_)
      refine kDeclKeep_bind (ih _ _ _) (fun o => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_abs1H _ _) (fun _ => ?_)
        exact kDeclKeep_bind (kDeclKeep_mkLamH _ _) (fun _ => kDeclKeep_pure _)
      · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _

set_option maxHeartbeats 1000000 in
/-- `recEtaCertH`: recursor η on the right side. -/
theorem kDeclKeep_recEtaCertH {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KDeclKeep (recEtaCertH eager K fe depth a b) := by
  unfold recEtaCertH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_ioNeutralH a)) (fun _ => ?_)
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_recEtaPartialH fe b)) (fun o => ?_)
  split
  · refine kDeclKeep_bind (hK.inferIO _ _) (fun _ => ?_)
    refine kDeclKeep_bind (kDeclKeep_recEtaTeleH hK eager fe _ _ _ _) (fun o' => ?_)
    split
    · exact hK.defeq _ _ _
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

set_option maxHeartbeats 1000000 in
/-- `stuckIrrelH`: recursor η both ways, structure η both ways, unit-like, proof irrelevance. -/
theorem kDeclKeep_stuckIrrelH {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KDeclKeep (stuckIrrelH eager K fe depth a b) := by
  unfold stuckIrrelH
  refine kDeclKeep_bind (kDeclKeep_recEtaCertH hK eager fe depth a b) (fun _ => ?_)
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_recEtaCertH hK eager fe depth b a) (fun _ => ?_)
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_structEtaCertH hK eager fe depth a b) (fun _ => ?_)
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_structEtaCertH hK eager fe depth b a) (fun _ => ?_)
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_structUnitCertH hK eager fe depth a b) (fun _ => ?_)
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  exact kDeclKeep_proofIrrelH hK _ _ _ _ _

set_option maxHeartbeats 1000000 in
/-- `defeqBindersInnerH`: the bodies, and for λs their types. -/
theorem kDeclKeep_defeqBindersInnerH {K : KnotH} (hK : KnotKeeps K) (lam : Bool) (depth : Nat)
    (b₁ b₂ : H) : KDeclKeep (defeqBindersInnerH K lam depth b₁ b₂) := by
  unfold defeqBindersInnerH; dcone hK

set_option maxHeartbeats 1000000 in
/-- `defeqDomainH`: syntactically equal domains pass without opening. -/
theorem kDeclKeep_defeqDomainH {K : KnotH} (hK : KnotKeeps K) (depth : Nat) (fvs : Array H)
    (ty₁ ty₂ dom₂ : H) : KDeclKeep (defeqDomainH K depth fvs ty₁ ty₂ dom₂) := by
  unfold defeqDomainH; dcone hK

set_option maxHeartbeats 1000000 in
theorem kDeclKeep_defeqBindersH {K : KnotH} (hK : KnotKeeps K) (lam : Bool) :
    ∀ (fuel depth : Nat) (fvs : Array H) (ty₁ body₁ ty₂ body₂ : H),
      KDeclKeep (defeqBindersH K lam fuel depth fvs ty₁ body₁ ty₂ body₂) := by
  intro fuel
  induction fuel with
  | zero =>
    intro depth fvs ty₁ body₁ ty₂ body₂
    refine kDeclKeep_bind (kDeclKeep_Red_instRev _ _ _) (fun _ => ?_)
    refine kDeclKeep_bind (kDeclKeep_defeqDomainH hK _ _ _ _ _) (fun _ => ?_)
    refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
    refine kDeclKeep_bind (kDeclKeep_mkFVarH _ _) (fun _ => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_binderPairH? _ _ _)) (fun _ => ?_)
    refine kDeclKeep_bind (kDeclKeep_Red_instRev _ _ _) (fun _ => ?_)
    refine kDeclKeep_bind (kDeclKeep_Red_instRev _ _ _) (fun _ => ?_)
    exact kDeclKeep_defeqBindersInnerH hK _ _ _ _
  | succ n ih =>
    intro depth fvs ty₁ body₁ ty₂ body₂
    delta defeqBindersH
    refine kDeclKeep_bind (kDeclKeep_Red_instRev _ _ _) (fun _ => ?_)
    refine kDeclKeep_bind (kDeclKeep_defeqDomainH hK _ _ _ _ _) (fun _ => ?_)
    refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
    refine kDeclKeep_bind (kDeclKeep_mkFVarH _ _) (fun fv => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_binderPairH? _ _ _)) (fun o => ?_)
    cases o with
    | none =>
      refine kDeclKeep_bind (kDeclKeep_Red_instRev _ _ _) (fun _ => ?_)
      refine kDeclKeep_bind (kDeclKeep_Red_instRev _ _ _) (fun _ => ?_)
      exact kDeclKeep_defeqBindersInnerH hK _ _ _ _
    | some t =>
      obtain ⟨ty₁', body₁', ty₂', body₂'⟩ := t
      have ih' : ∀ (d : Nat) (vs : Array H) (t₁ c₁ t₂ c₂ : H),
          KDeclKeep (defeqBindersH K lam n d vs t₁ c₁ t₂ c₂) := ih
      delta defeqBindersH at ih'
      exact ih' (depth + 1) (fvs.push fv) ty₁' body₁' ty₂' body₂'

set_option maxHeartbeats 1000000 in
/-- `quickDefEqH`: the syntactic and binder arms. -/
theorem kDeclKeep_quickDefEqH {K : KnotH} (hK : KnotKeeps K) (depth : Nat) (a b : H) :
    KDeclKeep (quickDefEqH K depth a b) := by
  unfold quickDefEqH
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE a)) (fun va => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE b)) (fun vb => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_isEquivLH _ _) (fun _ => ?_)
    exact kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_liftFueledH _))
      (fun _ => kDeclKeep_pure _)
  · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _
  · exact kDeclKeep_bind (kDeclKeep_defeqBindersH hK _ _ _ _ _ _ _ _) (fun _ => kDeclKeep_pure _)
  · exact kDeclKeep_bind (kDeclKeep_defeqBindersH hK _ _ _ _ _ _ _ _) (fun _ => kDeclKeep_pure _)
  · exact kDeclKeep_pure _

set_option maxHeartbeats 1000000 in
/-- `defeqOffsetH`: zero, literals, predecessors. -/
theorem kDeclKeep_defeqOffsetH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (depth : Nat) (a b : H) :
    KDeclKeep (defeqOffsetH K fe depth a b) := by
  unfold defeqOffsetH; dcone hK

set_option maxHeartbeats 1000000 in
/-- `tryUnfoldProjAppH`: a projection-headed term through the full `whnfCore`. -/
theorem kDeclKeep_tryUnfoldProjAppH {K : KnotH} (hK : KnotKeeps K) (depth : Nat) (e : H) :
    KDeclKeep (tryUnfoldProjAppH K depth e) := by
  unfold tryUnfoldProjAppH; dcone hK

set_option maxHeartbeats 1000000 in
/-- `deltaQuickH`. -/
theorem kDeclKeep_deltaQuickH {K : KnotH} (hK : KnotKeeps K) (depth : Nat) (a b : H) :
    KDeclKeep (deltaQuickH K depth a b) := by
  unfold deltaQuickH
  refine kDeclKeep_bind (kDeclKeep_quickDefEqH hK depth a b) (fun o => ?_)
  split
  · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

set_option maxHeartbeats 2000000 in
/-- `lazyDeltaStepH`: which side unfolds, by the heads and their hints. -/
theorem kDeclKeep_lazyDeltaStepH {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KDeclKeep (lazyDeltaStepH eager K fe depth a b) := by
  unfold lazyDeltaStepH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_unfoldableHeadH fe a)) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_unfoldableHeadH fe b)) (fun _ => ?_)
  repeat' (first
    | dleaf
    | with_reducible (first
       | exact KnotKeeps.whnfCore hK _ _ _
       | exact kDeclKeep_tryUnfoldProjAppH hK _ _
       | exact kDeclKeep_Red_strOfListExpandH _ _ _
       | exact kDeclKeep_deltaQuickH hK _ _ _
       | exact kDeclKeep_defeqSpineH hK _ _ _ _ _)
    | with_reducible (refine kDeclKeep_ite ?_ ?_)
    | with_reducible (refine kDeclKeep_bind ?_ (fun _ => ?_))
    | split)

set_option maxHeartbeats 2000000 in
/-- `lazyDeltaReductionH`: the offset test, the Nat folds, one lazy δ step, on CoreC's loop fuel. -/
theorem kDeclKeep_lazyDeltaReductionH {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV)
    (depth : Nat) : ∀ (n : Nat) (a b : H),
    KDeclKeep (lazyDeltaReductionH eager K fe depth n a b) := by
  intro n
  induction n with
  | zero => intro a b; unfold lazyDeltaReductionH; exact kDeclKeep_throw _
  | succ n ih =>
    intro a b
    unfold lazyDeltaReductionH
    refine kDeclKeep_bind (kDeclKeep_defeqOffsetH hK fe depth a b) (fun o => ?_)
    split
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_hasFvarH a)) (fun _ => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_hasFvarH b)) (fun _ => ?_)
      refine kDeclKeep_bind ?_ (fun o₁ => ?_)
      · refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
        exact kDeclKeep_reduceNatH hK _ _ _
      · split
        · exact kDeclKeep_bind (hK.defeq _ _ _) (fun _ => kDeclKeep_pure _)
        · refine kDeclKeep_bind ?_ (fun o₂ => ?_)
          · refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
            exact kDeclKeep_reduceNatH hK _ _ _
          · split
            · exact kDeclKeep_bind (hK.defeq _ _ _) (fun _ => kDeclKeep_pure _)
            · refine kDeclKeep_bind (kDeclKeep_lazyDeltaStepH hK eager fe depth _ _) (fun st => ?_)
              split
              · exact ih _ _
              · exact kDeclKeep_pure _
              · exact kDeclKeep_pure _
              · exact kDeclKeep_pure _

set_option maxHeartbeats 2000000 in
/-- `lazyDeltaProjReductionH`: the same loop for two projections at one slot. -/
theorem kDeclKeep_lazyDeltaProjReductionH {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (sn : H) (i : Nat) : ∀ (n : Nat) (a b : H),
    KDeclKeep (lazyDeltaProjReductionH eager K fe depth sn i n a b) := by
  intro n
  induction n with
  | zero => intro a b; unfold lazyDeltaProjReductionH; exact kDeclKeep_throw _
  | succ n ih =>
    intro a b
    unfold lazyDeltaProjReductionH
    refine kDeclKeep_bind (kDeclKeep_lazyDeltaStepH hK eager fe depth a b) (fun st => ?_)
    split
    · exact ih _ _
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (kDeclKeep_reduceProjCoreH _ _ _ _) (fun o => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_reduceProjCoreH _ _ _ _) (fun o' => ?_)
        split
        · exact hK.defeq _ _ _
        · exact hK.defeq _ _ _
      · exact hK.defeq _ _ _
    · refine kDeclKeep_bind (kDeclKeep_reduceProjCoreH _ _ _ _) (fun o => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_reduceProjCoreH _ _ _ _) (fun o' => ?_)
        split
        · exact hK.defeq _ _ _
        · exact hK.defeq _ _ _
      · exact hK.defeq _ _ _

set_option maxHeartbeats 1000000 in
/-- `defeqProjPairH`: two projections at the same slot. -/
theorem kDeclKeep_defeqProjPairH {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KDeclKeep (defeqProjPairH eager K fe depth a b) := by
  unfold defeqProjPairH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE a)) (fun va => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE b)) (fun vb => ?_)
  split
  · refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
    exact kDeclKeep_lazyDeltaProjReductionH hK eager fe depth _ _ _ _ _
  · exact kDeclKeep_pure _

set_option maxHeartbeats 2000000 in
/-- `defeqStuckH`: the arms in CoreC's order, each failing arm ending in `stuckIrrelH`. -/
theorem kDeclKeep_defeqStuckH {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KDeclKeep (defeqStuckH eager K fe depth a b) := by
  unfold defeqStuckH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE a)) (fun va => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE b)) (fun vb => ?_)
  repeat' (first
    | dleaf
    | with_reducible (first
       | exact kDeclKeep_stuckIrrelH hK _ _ _ _ _
       | exact kDeclKeep_etaCertH hK _ _ _ _
       | exact kDeclKeep_defEqListH hK _ _ _ _ _
       | exact KnotKeeps.defeq hK _ _ _)
    | with_reducible (refine kDeclKeep_ite ?_ ?_)
    | with_reducible (refine kDeclKeep_bind ?_ (fun _ => ?_))
    | split)

set_option maxHeartbeats 2000000 in
/-- `defeqLazyH`: the quick tests, proof irrelevance, the lazy δ reduction, the stuck arms. -/
theorem kDeclKeep_defeqLazyH {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KDeclKeep (defeqLazyH eager K fe depth a b) := by
  unfold defeqLazyH
  refine kDeclKeep_bind (kDeclKeep_quickDefEqH hK depth a b) (fun o => ?_)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (kDeclKeep_propIrrelH hK fe depth a b) (fun _ => ?_)
    refine kDeclKeep_ite (kDeclKeep_pure _) ?_
    refine kDeclKeep_bind (hK.whnfCore _ _ _) (fun a' => ?_)
    refine kDeclKeep_bind (hK.whnfCore _ _ _) (fun b' => ?_)
    refine kDeclKeep_bind (kDeclKeep_quickDefEqH hK depth a' b') (fun o' => ?_)
    split
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (kDeclKeep_lazyDeltaReductionH hK eager fe depth _ a' b') (fun r => ?_)
      split
      · exact kDeclKeep_pure _
      · refine kDeclKeep_bind (kDeclKeep_defeqProjPairH hK eager fe depth _ _) (fun _ => ?_)
        refine kDeclKeep_ite (kDeclKeep_pure _) ?_
        refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_headIsProjH _)) (fun _ => ?_)
        refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_headIsProjH _)) (fun _ => ?_)
        refine kDeclKeep_ite (kDeclKeep_defeqStuckH hK eager fe depth _ _) ?_
        refine kDeclKeep_bind (hK.whnfCore _ _ _) (fun a₂ => ?_)
        refine kDeclKeep_bind (hK.whnfCore _ _ _) (fun b₂ => ?_)
        refine kDeclKeep_ite (kDeclKeep_defeqStuckH hK eager fe depth _ _) ?_
        exact hK.defeq _ _ _

set_option maxHeartbeats 1000000 in
/-- **The M3c `defeq` body declares nothing**, given the knot one level down. -/
theorem kDeclKeep_defeqBodyH {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KDeclKeep (defeqBodyH eager K fe depth a b) := by
  unfold defeqBodyH
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_ctorTargetForH fe eager a b))
    (fun o => ?_)
  split
  · refine kDeclKeep_bind (hK.whnf _ _) (fun w => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_ctorHeadAgainstH fe _ _))
      (fun o' => ?_)
    split
    · exact kDeclKeep_defeqLazyH hK eager fe depth _ _
    · exact kDeclKeep_pure _
    · exact kDeclKeep_defeqLazyH hK eager fe depth a b
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_ctorTargetForH fe eager b a))
      (fun o => ?_)
    split
    · refine kDeclKeep_bind (hK.whnf _ _) (fun w => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_ctorHeadAgainstH fe _ _))
        (fun o' => ?_)
      split
      · exact kDeclKeep_defeqLazyH hK eager fe depth _ _
      · exact kDeclKeep_pure _
      · exact kDeclKeep_defeqLazyH hK eager fe depth a b
    · exact kDeclKeep_defeqLazyH hK eager fe depth a b

theorem kDeclKeep_defeqBodyB {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool)
    (depth : Nat) (a b : H) : KDeclKeep (defeqBodyB fe eager K depth a b) := by
  unfold defeqBodyB
  exact kDeclKeep_defeqBodyH hK eager fe depth a b

end ConLecheX86.Prove.F11.KnotKeepDefeq
