import ConLecheX86.Prove.F11.BelowKeep.WhnfCore
import ConLecheX86.M3c.Defeq

open Kraken.X64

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

namespace ConLecheX86.Prove.F11.BelowKeep.Defeq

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
theorem kExtKeep_mkFVarH (idx : Nat) (ty : H) : KExtKeep (mkFVarH idx ty) := by
  unfold mkFVarH
  exact kExtKeep_liftW (fun st a st' hi => intern_keeps (.e (.fvar idx ty)) st a st' (ConLecheX86.Link.mkFVar_ok hi).2)

theorem kExtKeep_mkLamH (t b : H) : KExtKeep (mkLamH t b) := by
  unfold mkLamH; exact kExtKeep_mkE _

/-- `mkProjH`: one interned projection node. -/
theorem kExtKeep_mkProjH (S : H) (i : Nat) (e : H) : KExtKeep (mkProjH S i e) := by
  unfold mkProjH; exact kExtKeep_mkE _

/-- `M3c.projNodesH`: CoreC's `projNodesI` at the defeq layer - the `.proj T i b` nodes for the indices,
one interned node each. (M3a has a `projNodesH` of its own; both are needed, under their own names.) -/
theorem kExtKeep_M3cProjNodesH (T b : H) :
    ∀ is : List Nat, KExtKeep (M3c.projNodesH T b is) := by
  intro is
  induction is with
  | nil => unfold M3c.projNodesH; exact kExtKeep_pure _
  | cons i rest ih =>
    unfold M3c.projNodesH
    refine kExtKeep_bind (kExtKeep_mkProjH _ _ _) (fun _ => ?_)
    exact kExtKeep_bind ih (fun _ => kExtKeep_pure _)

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
theorem kExtKeep_isEquivLsH (us vs : H) : KExtKeep (isEquivLsH us vs) := by
  unfold isEquivLsH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_levelsH us)) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_levelsH vs)) (fun _ => ?_)
  exact kExtKeep_isEquivListLH _ _

macro "sleafB" : tactic => `(tactic| with_reducible (first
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
  | exact kStateSame_liftFueledH _))

macro "sconeB" : tactic => `(tactic|
  (repeat' (first
     | with_reducible refine kStateSame_bind ?_ (fun _ => ?_)
     | sleafB
     | split)))

/-- `headHintH`: the head constant's reducibility hint. -/
theorem kStateSame_headHintH (fe : EnvV) (e : H) : KStateSame (headHintH fe e) := by
  unfold headHintH; sconeB

/-- `unfoldableHeadH`: a definition head at its own number of levels. -/
theorem kStateSame_unfoldableHeadH (fe : EnvV) (e : H) : KStateSame (unfoldableHeadH fe e) := by
  unfold unfoldableHeadH; sconeB

/-- `sameConstHeadsH`: two applications with the same constant head. -/
theorem kStateSame_sameConstHeadsH (a b : H) : KStateSame (sameConstHeadsH a b) := by
  unfold sameConstHeadsH; sconeB

/-- `etaCtorShapeH`: a saturated constructor application. -/
theorem kStateSame_etaCtorShapeH (fe : EnvV) (e : H) : KStateSame (etaCtorShapeH fe e) := by
  unfold etaCtorShapeH; sconeB

/-- `plainCtorH`: a full constructor of a plain family. -/
theorem kStateSame_plainCtorH (fe : EnvV) (e : H) : KStateSame (plainCtorH fe e) := by
  unfold plainCtorH; sconeB

/-- `plainPairH`: both sides are. -/
theorem kStateSame_plainPairH (fe : EnvV) (a b : H) : KStateSame (plainPairH fe a b) := by
  unfold plainPairH
  exact kStateSame_bind (kStateSame_plainCtorH fe a) (fun x => by cases x <;> first | exact kStateSame_plainCtorH fe b | exact kStateSame_pure _)

/-- `etaCtorPartialH`: how many arguments a partial constructor application still wants. -/
theorem kStateSame_etaCtorPartialH (fe : EnvV) (e : H) : KStateSame (etaCtorPartialH fe e) := by
  unfold etaCtorPartialH; sconeB

/-- `recMajorEtaH`: the single rule's family has η. -/
theorem kStateSame_recMajorEtaH (fe : EnvV) : ∀ rs : List RecRuleH,
    KStateSame (recMajorEtaH fe rs) := by
  intro rs
  match rs with
  | [] => unfold recMajorEtaH; exact kStateSame_pure _
  | [rl] => unfold recMajorEtaH; sconeB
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
  unfold ioNeutralH; sconeB

/-- `isForallEH`. -/
theorem kStateSame_isForallEH (e : H) : KStateSame (isForallEH e) := by
  unfold isForallEH; sconeB

/-- `isNatZeroH`. -/
theorem kStateSame_isNatZeroH (fe : EnvV) (e : H) : KStateSame (isNatZeroH fe e) := by
  unfold isNatZeroH; sconeB

/-- `natPredH?`: a literal's predecessor is interned, so this one keeps the numbers and not the store. -/
theorem kExtKeep_natPredH? (fe : EnvV) (e : H) : KExtKeep (natPredH? fe e) := by
  unfold natPredH?
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · exact kExtKeep_bind (kExtKeep_mkNatLitH _) (fun _ => kExtKeep_pure _)
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE _)) (fun _ => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_levelsNilQH _)) (fun _ => ?_)
      split
      · split
        · exact kExtKeep_pure _
        · exact kExtKeep_pure _
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

/-- `headIsProjH`. -/
theorem kStateSame_headIsProjH (e : H) : KStateSame (headIsProjH e) := by
  unfold headIsProjH; sconeB

/-- `binderPairH?`: two λs or two ∀s. -/
theorem kStateSame_binderPairH? (lam : Bool) (a b : H) : KStateSame (binderPairH? lam a b) := by
  unfold binderPairH?; sconeB

/-- `ctorTargetH`, `ctorTargetForH`: the constructor a side could be compared against. -/
theorem kStateSame_ctorTargetH (fe : EnvV) (e : H) : KStateSame (ctorTargetH fe e) := by
  unfold ctorTargetH; sconeB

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
  unfold ctorHeadAgainstH; sconeB

macro "dleafB" : tactic => `(tactic| with_reducible (first
  | exact kExtKeep_pure _
  | exact kExtKeep_throw _
  | exact kExtKeep_of_stateSame kStateSame_get
  | exact kExtKeep_mkProjH _ _ _
  | exact kExtKeep_M3cProjNodesH _ _ _
  | exact kExtKeep_of_stateSame (kStateSame_viewE _)
  | exact kExtKeep_of_stateSame (kStateSame_viewS _)
  | exact kExtKeep_of_stateSame (kStateSame_levelsH _)
  | exact kExtKeep_of_stateSame (kStateSame_levelsNilQH _)
  | exact kExtKeep_of_stateSame (kStateSame_hasFvarH _)
  | exact kExtKeep_of_stateSame (kStateSame_headViewH _)
  | exact kExtKeep_of_stateSame (kStateSame_liftFueledH _)
  | exact kExtKeep_of_stateSame (kStateSame_headHintH _ _)
  | exact kExtKeep_of_stateSame (kStateSame_unfoldableHeadH _ _)
  | exact kExtKeep_of_stateSame (kStateSame_sameConstHeadsH _ _)
  | exact kExtKeep_of_stateSame (kStateSame_etaCtorShapeH _ _)
  | exact kExtKeep_of_stateSame (kStateSame_etaCtorPartialH _ _)
  | exact kExtKeep_of_stateSame (kStateSame_recEtaPartialH _ _)
  | exact kExtKeep_of_stateSame (kStateSame_ioNeutralH _)
  | exact kExtKeep_of_stateSame (kStateSame_isForallEH _)
  | exact kExtKeep_of_stateSame (kStateSame_isNatZeroH _ _)
  | exact kExtKeep_of_stateSame (kStateSame_headIsProjH _)
  | exact kExtKeep_of_stateSame (kStateSame_binderPairH? _ _ _)
  | exact kExtKeep_of_stateSame (kStateSame_ctorTargetForH _ _ _ _)
  | exact kExtKeep_of_stateSame (kStateSame_ctorHeadAgainstH _ _ _)
  | exact kExtKeep_of_stateSame (kStateSame_isLitH _)
  | exact kExtKeep_of_stateSame (kStateSame_findC _ _)
  | exact kExtKeep_of_stateSame (kStateSame_findTableC _ _)
  | exact kExtKeep_of_stateSame (kStateSame_lsLen _)
  | exact kExtKeep_of_stateSame (kStateSame_Red_appFn _)
  | exact kExtKeep_of_stateSame (kStateSame_Red_appArgs _)
  | exact kExtKeep_of_stateSame (kStateSame_Red_appArgsArr _)
  | exact kExtKeep_of_stateSame (kStateSame_Red_numArgs _)
  | exact kExtKeep_mkFVarH _ _
  | exact kExtKeep_mkLamH _ _
  | exact kExtKeep_mkAppH _ _
  | exact kExtKeep_mkNatLitH _
  | exact kExtKeep_abs1H _ _
  | exact kExtKeep_levelZeroH
  | exact kExtKeep_Red_mkE _
  | exact kExtKeep_Red_inst1 _ _ _
  | exact kExtKeep_Red_instRev _ _ _
  | exact kExtKeep_Red_strLitH _
  | exact kExtKeep_Red_strLitToCtor _
  | exact kExtKeep_isEquivLsH _ _
  | exact kExtKeep_closeH _ _ _ _
  | exact kExtKeep_isEquivLH _ _
  | exact kExtKeep_isEquivListLH _ _
  | exact kExtKeep_natPredH? _ _
  | exact kExtKeep_projNodesH _ _ _
  | exact kExtKeep_unfoldDefinitionH _ kExtKeep_instLevelParamsH _))

/-- The cone: the combinators first (a `bind`, an `if`, an opened binder), so that no leaf is tried at their nodes; then
the leaves, then the knot's own record (given as the argument, so that no name has to be
guessed through macro hygiene), then `split`. -/
macro "dconeB" h:ident : tactic => `(tactic|
  (repeat' (first
     | with_reducible (refine kExtKeep_bind ?_ (fun _ => ?_))
     | with_reducible (refine kExtKeep_ite ?_ ?_)
     | with_reducible (refine kExtKeep_withOpen (fun _ => ?_))
     | dleafB
     | with_reducible (first
        | exact KnotKeepsX.whnf $h _ _
        | exact KnotKeepsX.infer $h _ _
        | exact KnotKeepsX.inferIO $h _ _
        | exact KnotKeepsX.defeq $h _ _ _
        | exact KnotKeepsX.whnfCore $h _ _ _
        | exact kExtKeep_defEqListH $h _ _ _ _ _
        | exact kExtKeep_proofIrrelH $h _ _ _ _ _
        | exact kExtKeep_unitLikeLoopH $h _ _ _ _ _
        | exact kExtKeep_reduceNatH $h _ _ _
        | exact kExtKeep_reduceProjCoreH _ _ _ _
        | exact kExtKeep_iotaRecAtH $h _ _ _ _)
     | split)))

set_option maxHeartbeats 1000000 in
/-- `defeqSpineH`: same constant head, same spine length, equivalent levels, arguments last to first. -/
theorem kExtKeep_defeqSpineH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KExtKeep (defeqSpineH eager K fe depth a b) := by
  unfold defeqSpineH; dconeB hK

set_option maxHeartbeats 1000000 in
/-- `propIrrelH`: the fast arms, then both io types' types whnf'd to sorts equivalent to `Prop`. -/
theorem kExtKeep_propIrrelH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat) (a b : H) :
    KExtKeep (propIrrelH K fe depth a b) := by
  unfold propIrrelH
  refine kExtKeep_bind (kExtKeep_proofPWLH fe a) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_proofPWLH fe b) (fun _ => ?_)
  dconeB hK

set_option maxHeartbeats 1000000 in
/-- `structEtaCertWithH`: the structure-η certificate against a known target type. -/
theorem kExtKeep_structEtaCertWithH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b wtb : H) : KExtKeep (structEtaCertWithH eager K fe depth a b wtb) := by
  unfold structEtaCertWithH; dconeB hK

set_option maxHeartbeats 1000000 in
theorem kExtKeep_structEtaFullH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KExtKeep (structEtaFullH eager K fe depth a b) := by
  unfold structEtaFullH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_etaCtorShapeH fe a)) (fun _ => ?_)
  refine kExtKeep_ite ?_ (kExtKeep_pure _)
  refine kExtKeep_bind (hK.inferIO _ _) (fun _ => ?_)
  refine kExtKeep_bind (hK.whnf _ _) (fun _ => ?_)
  exact kExtKeep_structEtaCertWithH hK eager fe depth a b _

set_option maxHeartbeats 1000000 in
/-- `structEtaExpandH`: `n` binders opened, then the full certificate. -/
theorem kExtKeep_structEtaExpandH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV) :
    ∀ (n depth : Nat) (a b t : H), KExtKeep (structEtaExpandH eager K fe n depth a b t) := by
  intro n
  induction n with
  | zero =>
    intro depth a b t
    unfold structEtaExpandH
    exact kExtKeep_structEtaFullH hK eager fe depth a b
  | succ n ih =>
    intro depth a b t
    unfold structEtaExpandH
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE t)) (fun v => ?_)
    split
    · refine kExtKeep_withOpen (fun _ => ?_)
      refine kExtKeep_bind (kExtKeep_Red_inst1 _ _ _) (fun _ => ?_)
      refine kExtKeep_bind (kExtKeep_mkAppH _ _) (fun _ => ?_)
      refine kExtKeep_bind (kExtKeep_mkAppH _ _) (fun _ => ?_)
      exact ih _ _ _ _
    · exact kExtKeep_pure _

set_option maxHeartbeats 1000000 in
/-- `structEtaCertH`: the saturated case, else the partial one through the expansion. -/
theorem kExtKeep_structEtaCertH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KExtKeep (structEtaCertH eager K fe depth a b) := by
  unfold structEtaCertH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_etaCtorShapeH fe a)) (fun _ => ?_)
  refine kExtKeep_ite (kExtKeep_structEtaFullH hK eager fe depth a b) ?_
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_etaCtorPartialH fe a)) (fun o => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_ioNeutralH b)) (fun _ => ?_)
    refine kExtKeep_ite (kExtKeep_pure _) ?_
    refine kExtKeep_bind (hK.inferIO _ _) (fun _ => ?_)
    refine kExtKeep_bind (hK.inferIO _ _) (fun _ => ?_)
    refine kExtKeep_bind (hK.defeq _ _ _) (fun _ => ?_)
    refine kExtKeep_ite ?_ (kExtKeep_pure _)
    exact kExtKeep_structEtaExpandH hK eager fe _ _ _ _ _
  · exact kExtKeep_pure _

set_option maxHeartbeats 1000000 in
/-- `structUnitCertH`: both sides' io types unit-like and definitionally equal. -/
theorem kExtKeep_structUnitCertH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KExtKeep (structUnitCertH eager K fe depth a b) := by
  unfold structUnitCertH; dconeB hK

set_option maxHeartbeats 1000000 in
/-- `etaCertH`: λ-η with the body type checked. -/
theorem kExtKeep_etaCertH {K : KnotH} (hK : KnotKeepsX K) (depth : Nat) (ty₁ body₁ b : H) :
    KExtKeep (etaCertH K depth ty₁ body₁ b) := by
  unfold etaCertH; dconeB hK

set_option maxHeartbeats 1000000 in
/-- `recEtaTeleH`: the recursor's telescope opened, the ι step taken, the λ rebuilt. -/
theorem kExtKeep_recEtaTeleH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV) :
    ∀ (n depth : Nat) (f T : H), KExtKeep (recEtaTeleH eager K fe n depth f T) := by
  intro n
  induction n with
  | zero =>
    intro depth f T
    unfold recEtaTeleH
    refine kExtKeep_bind (kExtKeep_iotaRecAtH hK fe eager depth f) (fun o => ?_)
    split
    · refine kExtKeep_bind (hK.infer _ _) (fun _ => ?_)
      refine kExtKeep_bind (hK.defeq _ _ _) (fun _ => ?_)
      split
      · exact kExtKeep_pure _
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _
  | succ n ih =>
    intro depth f T
    unfold recEtaTeleH
    refine kExtKeep_bind (hK.whnf _ _) (fun _ => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE _)) (fun v => ?_)
    split
    · refine kExtKeep_withOpen (fun _ => ?_)
      refine kExtKeep_bind (kExtKeep_Red_inst1 _ _ _) (fun _ => ?_)
      refine kExtKeep_bind (kExtKeep_mkAppH _ _) (fun _ => ?_)
      refine kExtKeep_bind (ih _ _ _) (fun o => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_closeH _ _ _ _) (fun _ => ?_)
        exact kExtKeep_bind (kExtKeep_mkLamH _ _) (fun _ => kExtKeep_pure _)
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _

set_option maxHeartbeats 1000000 in
/-- `recEtaCertH`: recursor η on the right side. -/
theorem kExtKeep_recEtaCertH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KExtKeep (recEtaCertH eager K fe depth a b) := by
  unfold recEtaCertH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_ioNeutralH a)) (fun _ => ?_)
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_recEtaPartialH fe b)) (fun o => ?_)
  split
  · refine kExtKeep_bind (hK.inferIO _ _) (fun _ => ?_)
    refine kExtKeep_bind (kExtKeep_recEtaTeleH hK eager fe _ _ _ _) (fun o' => ?_)
    split
    · exact hK.defeq _ _ _
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

set_option maxHeartbeats 1000000 in
/-- `stuckIrrelH`: recursor η both ways, structure η both ways, unit-like, proof irrelevance. -/
theorem kExtKeep_stuckIrrelH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KExtKeep (stuckIrrelH eager K fe depth a b) := by
  unfold stuckIrrelH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_plainPairH fe a b)) (fun _ => ?_)
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_recEtaCertH hK eager fe depth a b) (fun _ => ?_)
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_recEtaCertH hK eager fe depth b a) (fun _ => ?_)
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_structEtaCertH hK eager fe depth a b) (fun _ => ?_)
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_structEtaCertH hK eager fe depth b a) (fun _ => ?_)
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_structUnitCertH hK eager fe depth a b) (fun _ => ?_)
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  exact kExtKeep_proofIrrelH hK _ _ _ _ _

set_option maxHeartbeats 1000000 in
/-- `defeqBindersInnerH`: the bodies, and for λs their types. -/
theorem kExtKeep_defeqBindersInnerH {K : KnotH} (hK : KnotKeepsX K) (lam : Bool) (depth : Nat)
    (b₁ b₂ : H) : KExtKeep (defeqBindersInnerH K lam depth b₁ b₂) := by
  unfold defeqBindersInnerH; dconeB hK

set_option maxHeartbeats 1000000 in
/-- `defeqDomainH`: syntactically equal domains pass without opening. -/
theorem kExtKeep_defeqDomainH {K : KnotH} (hK : KnotKeepsX K) (depth : Nat) (fvs : Array H)
    (ty₁ ty₂ dom₂ : H) : KExtKeep (defeqDomainH K depth fvs ty₁ ty₂ dom₂) := by
  unfold defeqDomainH; dconeB hK

set_option maxHeartbeats 1000000 in
theorem kExtKeep_defeqBindersH {K : KnotH} (hK : KnotKeepsX K) (lam : Bool) :
    ∀ (fuel depth : Nat) (fvs : Array H) (ty₁ body₁ ty₂ body₂ : H),
      KExtKeep (defeqBindersH K lam fuel depth fvs ty₁ body₁ ty₂ body₂) := by
  intro fuel
  induction fuel with
  | zero =>
    intro depth fvs ty₁ body₁ ty₂ body₂
    refine kExtKeep_bind (kExtKeep_Red_instRev _ _ _) (fun _ => ?_)
    refine kExtKeep_bind (kExtKeep_defeqDomainH hK _ _ _ _ _) (fun _ => ?_)
    refine kExtKeep_ite ?_ (kExtKeep_pure _)
    refine kExtKeep_withOpen (fun _ => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_binderPairH? _ _ _)) (fun _ => ?_)
    refine kExtKeep_bind (kExtKeep_Red_instRev _ _ _) (fun _ => ?_)
    refine kExtKeep_bind (kExtKeep_Red_instRev _ _ _) (fun _ => ?_)
    exact kExtKeep_defeqBindersInnerH hK _ _ _ _
  | succ n ih =>
    intro depth fvs ty₁ body₁ ty₂ body₂
    delta defeqBindersH
    refine kExtKeep_bind (kExtKeep_Red_instRev _ _ _) (fun _ => ?_)
    refine kExtKeep_bind (kExtKeep_defeqDomainH hK _ _ _ _ _) (fun _ => ?_)
    refine kExtKeep_ite ?_ (kExtKeep_pure _)
    refine kExtKeep_withOpen (fun fv => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_binderPairH? _ _ _)) (fun o => ?_)
    cases o with
    | none =>
      refine kExtKeep_bind (kExtKeep_Red_instRev _ _ _) (fun _ => ?_)
      refine kExtKeep_bind (kExtKeep_Red_instRev _ _ _) (fun _ => ?_)
      exact kExtKeep_defeqBindersInnerH hK _ _ _ _
    | some t =>
      obtain ⟨ty₁', body₁', ty₂', body₂'⟩ := t
      have ih' : ∀ (d : Nat) (vs : Array H) (t₁ c₁ t₂ c₂ : H),
          KExtKeep (defeqBindersH K lam n d vs t₁ c₁ t₂ c₂) := ih
      delta defeqBindersH at ih'
      exact ih' (depth + 1) (fvs.push fv) ty₁' body₁' ty₂' body₂'

set_option maxHeartbeats 1000000 in
/-- `quickDefEqH`: the syntactic and binder arms. -/
theorem kExtKeep_quickDefEqH {K : KnotH} (hK : KnotKeepsX K) (depth : Nat) (a b : H) :
    KExtKeep (quickDefEqH K depth a b) := by
  unfold quickDefEqH
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE a)) (fun va => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE b)) (fun vb => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_isEquivLH _ _) (fun _ => ?_)
    exact kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_liftFueledH _))
      (fun _ => kExtKeep_pure _)
  · exact kExtKeep_pure _
  · exact kExtKeep_pure _
  · exact kExtKeep_pure _
  · exact kExtKeep_pure _
  · exact kExtKeep_bind (kExtKeep_defeqBindersH hK _ _ _ _ _ _ _ _) (fun _ => kExtKeep_pure _)
  · exact kExtKeep_bind (kExtKeep_defeqBindersH hK _ _ _ _ _ _ _ _) (fun _ => kExtKeep_pure _)
  · exact kExtKeep_pure _

set_option maxHeartbeats 1000000 in
/-- `defeqOffsetH`: zero, literals, predecessors. -/
theorem kExtKeep_defeqOffsetH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat) (a b : H) :
    KExtKeep (defeqOffsetH K fe depth a b) := by
  unfold defeqOffsetH; dconeB hK

set_option maxHeartbeats 1000000 in
/-- `tryUnfoldProjAppH`: a projection-headed term through the full `whnfCore`. -/
theorem kExtKeep_tryUnfoldProjAppH {K : KnotH} (hK : KnotKeepsX K) (depth : Nat) (e : H) :
    KExtKeep (tryUnfoldProjAppH K depth e) := by
  unfold tryUnfoldProjAppH; dconeB hK

set_option maxHeartbeats 1000000 in
/-- `deltaQuickH`. -/
theorem kExtKeep_deltaQuickH {K : KnotH} (hK : KnotKeepsX K) (depth : Nat) (a b : H) :
    KExtKeep (deltaQuickH K depth a b) := by
  unfold deltaQuickH
  refine kExtKeep_bind (kExtKeep_quickDefEqH hK depth a b) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_pure _
  · exact kExtKeep_pure _

set_option maxHeartbeats 2000000 in
/-- `lazyDeltaStepH`: which side unfolds, by the heads and their hints. -/
theorem kExtKeep_lazyDeltaStepH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KExtKeep (lazyDeltaStepH eager K fe depth a b) := by
  unfold lazyDeltaStepH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_unfoldableHeadH fe a)) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_unfoldableHeadH fe b)) (fun _ => ?_)
  repeat' (first
    | dleafB
    | with_reducible (first
       | exact KnotKeepsX.whnfCore hK _ _ _
       | exact kExtKeep_tryUnfoldProjAppH hK _ _
       | exact kExtKeep_Red_strOfListExpandH _ _ _
       | exact kExtKeep_deltaQuickH hK _ _ _
       | exact kExtKeep_defeqSpineH hK _ _ _ _ _)
    | with_reducible (refine kExtKeep_ite ?_ ?_)
    | with_reducible (refine kExtKeep_bind ?_ (fun _ => ?_))
    | split)

set_option maxHeartbeats 2000000 in
/-- `lazyDeltaReductionH`: the offset test, the Nat folds, one lazy δ step, on CoreC's loop fuel. -/
theorem kExtKeep_lazyDeltaReductionH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) : ∀ (n : Nat) (a b : H),
    KExtKeep (lazyDeltaReductionH eager K fe depth n a b) := by
  intro n
  induction n with
  | zero => intro a b; unfold lazyDeltaReductionH; exact kExtKeep_throw _
  | succ n ih =>
    intro a b
    unfold lazyDeltaReductionH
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
            · refine kExtKeep_bind (kExtKeep_lazyDeltaStepH hK eager fe depth _ _) (fun st => ?_)
              split
              · exact ih _ _
              · exact kExtKeep_pure _
              · exact kExtKeep_pure _
              · exact kExtKeep_pure _

set_option maxHeartbeats 2000000 in
/-- `lazyDeltaProjReductionH`: the same loop for two projections at one slot. -/
theorem kExtKeep_lazyDeltaProjReductionH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (sn : H) (i : Nat) : ∀ (n : Nat) (a b : H),
    KExtKeep (lazyDeltaProjReductionH eager K fe depth sn i n a b) := by
  intro n
  induction n with
  | zero => intro a b; unfold lazyDeltaProjReductionH; exact kExtKeep_throw _
  | succ n ih =>
    intro a b
    unfold lazyDeltaProjReductionH
    refine kExtKeep_bind (kExtKeep_lazyDeltaStepH hK eager fe depth a b) (fun st => ?_)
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

set_option maxHeartbeats 1000000 in
/-- `defeqProjPairH`: two projections at the same slot. -/
theorem kExtKeep_defeqProjPairH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KExtKeep (defeqProjPairH eager K fe depth a b) := by
  unfold defeqProjPairH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE a)) (fun va => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE b)) (fun vb => ?_)
  split
  · refine kExtKeep_ite ?_ (kExtKeep_pure _)
    exact kExtKeep_lazyDeltaProjReductionH hK eager fe depth _ _ _ _ _
  · exact kExtKeep_pure _

set_option maxHeartbeats 2000000 in
/-- `defeqStuckH`: the arms in CoreC's order, each failing arm ending in `stuckIrrelH`. -/
theorem kExtKeep_defeqStuckH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KExtKeep (defeqStuckH eager K fe depth a b) := by
  unfold defeqStuckH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE a)) (fun va => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE b)) (fun vb => ?_)
  repeat' (first
    | dleafB
    | with_reducible (first
       | exact kExtKeep_stuckIrrelH hK _ _ _ _ _
       | exact kExtKeep_etaCertH hK _ _ _ _
       | exact kExtKeep_defEqListH hK _ _ _ _ _
       | exact KnotKeepsX.defeq hK _ _ _)
    | with_reducible (refine kExtKeep_ite ?_ ?_)
    | with_reducible (refine kExtKeep_bind ?_ (fun _ => ?_))
    | split)

set_option maxHeartbeats 2000000 in
/-- `defeqLazyH`: the quick tests, proof irrelevance, the lazy δ reduction, the stuck arms. -/
theorem kExtKeep_defeqLazyH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KExtKeep (defeqLazyH eager K fe depth a b) := by
  unfold defeqLazyH
  refine kExtKeep_bind (kExtKeep_quickDefEqH hK depth a b) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (kExtKeep_propIrrelH hK fe depth a b) (fun _ => ?_)
    refine kExtKeep_ite (kExtKeep_pure _) ?_
    refine kExtKeep_bind (hK.whnfCore _ _ _) (fun a' => ?_)
    refine kExtKeep_bind (hK.whnfCore _ _ _) (fun b' => ?_)
    refine kExtKeep_bind (kExtKeep_quickDefEqH hK depth a' b') (fun o' => ?_)
    split
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (kExtKeep_lazyDeltaReductionH hK eager fe depth _ a' b') (fun r => ?_)
      split
      · exact kExtKeep_pure _
      · refine kExtKeep_bind (kExtKeep_defeqProjPairH hK eager fe depth _ _) (fun _ => ?_)
        refine kExtKeep_ite (kExtKeep_pure _) ?_
        refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_headIsProjH _)) (fun _ => ?_)
        refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_headIsProjH _)) (fun _ => ?_)
        refine kExtKeep_ite (kExtKeep_defeqStuckH hK eager fe depth _ _) ?_
        refine kExtKeep_bind (hK.whnfCore _ _ _) (fun a₂ => ?_)
        refine kExtKeep_bind (hK.whnfCore _ _ _) (fun b₂ => ?_)
        refine kExtKeep_ite (kExtKeep_defeqStuckH hK eager fe depth _ _) ?_
        exact hK.defeq _ _ _

set_option maxHeartbeats 1000000 in
/-- **The M3c `defeq` body declares nothing**, given the knot one level down. -/
theorem kExtKeep_defeqBodyH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KExtKeep (defeqBodyH eager K fe depth a b) := by
  unfold defeqBodyH
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_ctorTargetForH fe eager a b))
    (fun o => ?_)
  split
  · refine kExtKeep_bind (hK.whnf _ _) (fun w => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_ctorHeadAgainstH fe _ _))
      (fun o' => ?_)
    split
    · exact kExtKeep_defeqLazyH hK eager fe depth _ _
    · exact kExtKeep_pure _
    · exact kExtKeep_defeqLazyH hK eager fe depth a b
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_ctorTargetForH fe eager b a))
      (fun o => ?_)
    split
    · refine kExtKeep_bind (hK.whnf _ _) (fun w => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_ctorHeadAgainstH fe _ _))
        (fun o' => ?_)
      split
      · exact kExtKeep_defeqLazyH hK eager fe depth _ _
      · exact kExtKeep_pure _
      · exact kExtKeep_defeqLazyH hK eager fe depth a b
    · exact kExtKeep_defeqLazyH hK eager fe depth a b

theorem kExtKeep_defeqBodyB {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool)
    (depth : Nat) (a b : H) : KExtKeep (defeqBodyB fe eager K depth a b) := by
  unfold defeqBodyB
  exact kExtKeep_defeqBodyH hK eager fe depth a b

end ConLecheX86.Prove.F11.BelowKeep.Defeq
