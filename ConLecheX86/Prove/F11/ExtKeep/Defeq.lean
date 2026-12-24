import ConLecheX86.Prove.F11.ExtKeep.Iota
import ConLecheX86.M3c.Defeq

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open ConLecheX86.Prove.F11.ExtKeep.M3c
open ConLecheX86.Prove.F11.ExtKeep.Infer
open ConLecheX86.Prove.F11.ExtKeep.M3a
open ConLecheX86.Prove.F11.ExtKeep.M3aShared
open ConLecheX86.Prove.F11.ExtKeep.PropPW
open ConLecheX86.Prove.F11.ExtKeep.Iota

namespace ConLecheX86.Prove.F11.ExtKeep.Defeq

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

macro "sleaf" : tactic => `(tactic| with_reducible (first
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

macro "scone" : tactic => `(tactic|
  (repeat' (first
     | with_reducible refine kStateSame_bind ?_ (fun _ => ?_)
     | sleaf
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

/-- `plainCtorH`: a full constructor of a plain family. -/
theorem kStateSame_plainCtorH (fe : EnvV) (e : H) : KStateSame (plainCtorH fe e) := by
  unfold plainCtorH; scone

/-- `plainPairH`: both sides are. -/
theorem kStateSame_plainPairH (fe : EnvV) (a b : H) : KStateSame (plainPairH fe a b) := by
  unfold plainPairH
  exact kStateSame_bind (kStateSame_plainCtorH fe a) (fun x => by cases x <;> first | exact kStateSame_plainCtorH fe b | exact kStateSame_pure _)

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
macro "dcone" h:ident : tactic => `(tactic|
  (repeat' (first
     | with_reducible (refine kExtKeep_bind ?_ (fun _ => ?_))
     | with_reducible (refine kExtKeep_ite ?_ ?_)
     | with_reducible (refine kExtKeep_withOpen (fun _ => ?_))
     | dleaf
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
/-- `defeqBindersInnerH`: the bodies, and for λs their types. -/
theorem kExtKeep_defeqBindersInnerH {K : KnotH} (hK : KnotKeepsX K) (lam : Bool) (depth : Nat)
    (b₁ b₂ : H) : KExtKeep (defeqBindersInnerH K lam depth b₁ b₂) := by
  unfold defeqBindersInnerH; dcone hK

set_option maxHeartbeats 1000000 in
/-- `tryUnfoldProjAppH`: a projection-headed term through the full `whnfCore`. -/
theorem kExtKeep_tryUnfoldProjAppH {K : KnotH} (hK : KnotKeepsX K) (depth : Nat) (e : H) :
    KExtKeep (tryUnfoldProjAppH K depth e) := by
  unfold tryUnfoldProjAppH; dcone hK

end ConLecheX86.Prove.F11.ExtKeep.Defeq
