import ConLecheX86.M3c.Defeq
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.Prove.F11.Strict.Record
import ConLecheX86.F2.Prove.F11.Strict.Walks
import ConLecheX86.F2.Prove.F11.Strict.WhnfCore

set_option autoImplicit false

open ConLecheX86.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict.Knot ConLecheX86.F2.Prove.F11.Strict.Walks
open ConLecheX86.Prove.F11.EnvKeepRead (DeclFlags)
open ConLecheX86.Prove.F11.OpenRun (bind_run)
open ConLecheX86.F2.Prove.F11.EnvKeepRead (intern_flags2 internC2_declFlags)
open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.F2.Prove.F11.Strict.M3c
open ConLecheX86.F2.Prove.F11.Strict.Infer
open ConLecheX86.F2.Prove.F11.Strict.M3a
open ConLecheX86.F2.Prove.F11.Strict.M3aShared
open ConLecheX86.F2.Prove.F11.Strict.PropPW
open ConLecheX86.F2.Prove.F11.Strict.Iota
open ConLecheX86.F2.Prove.F11.Strict.WhnfCore

namespace ConLecheX86.F2.Prove.F11.Strict.Defeq

variable {dd : Nat}

theorem st_mkFVarH (idx : Nat) (ty : H) : St dd (mkFVarHF2 idx ty) := by
  unfold mkFVarHF2
  refine st_liftW (fun st h st' hi => ?_)
  unfold Store.mkFVar2 at hi
  split at hi
  · exact DeclFlags.ctx (intern_flags2 (v := .e _) hi)
  · exact nomatch hi

theorem st_mkLamH (t b : H) : St dd (mkLamHF2 t b) := by
  unfold mkLamHF2; exact M3c.st_mkE _

theorem st_mkProjH (S : H) (i : Nat) (e : H) : St dd (mkProjHF2 S i e) := by
  unfold mkProjHF2; exact M3c.st_mkE _

theorem st_M3cProjNodesH (T b : H) :
    ∀ is : List Nat, St dd (M3c.projNodesHF2 T b is) := by
  intro is
  induction is with
  | nil => rw [M3c.projNodesHF2]; exact st_pure _
  | cons i rest ih =>
    rw [M3c.projNodesHF2]
    refine st_bind (st_mkProjH _ _ _) (fun _ => ?_)
    exact st_bind ih (fun _ => st_pure _)

theorem st_isEquivLsH (us vs : H) : St dd (isEquivLsHF2 us vs) := by
  unfold isEquivLsHF2
  refine st_bind (rd_levelsH us) (fun _ => ?_)
  refine st_bind (rd_levelsH vs) (fun _ => ?_)
  exact Iota.st_isEquivListLH _ _

theorem st_natPredH? (fe : EnvV) (e : H) : St dd (natPredH?MkF2 fe e) := by
  unfold natPredH?MkF2
  refine st_bind (rd_viewE e) (fun v => ?_)
  split
  · exact st_bind (M3c.st_mkNatLitHMk _) (fun _ => st_pure _)
  · refine st_bind (rd_viewE _) (fun _ => ?_)
    split
    · refine st_bind (rd_levelsNilQH _) (fun _ => ?_)
      split
      · split
        · exact st_pure _
        · exact st_pure _
      · exact st_pure _
    · exact st_pure _
  · exact st_pure _

set_option maxHeartbeats 1000000 in
theorem st_defeqSpineH {K : KnotH} (hK : StKnot K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : St depth (defeqSpineHF2 eager K fe depth a b) := by
  unfold defeqSpineHF2
  (repeat' (first
       | with_reducible (first
           | exact st_pure _
           | exact st_throw _
           | with_reducible refine st_get_bind ?_ (fun _ => ?_)
           | exact fun _ => rfl
           | exact st_mkProjH _ _ _
           | exact st_M3cProjNodesH _ _ _
           | exact rd_viewE _
           | exact rd_viewS _
           | exact rd_levelsH _
           | exact rd_levelsNilQH _
           | exact rd_hasFvarH _
           | exact rd_headViewH _
           | exact rd_liftFueledH _
           | exact rd_headHintH _ _
           | exact rd_unfoldableHeadH _ _
           | exact rd_sameConstHeadsH _ _
           | exact rd_etaCtorShapeH _ _
           | exact rd_etaCtorPartialH _ _
           | exact rd_recEtaPartialH _ _
           | exact rd_ioNeutralH _
           | exact rd_isForallEH _
           | exact rd_isNatZeroH _ _
           | exact rd_headIsProjH _
           | exact rd_binderPairH? _ _ _
           | exact rd_ctorTargetForH _ _ _ _
           | exact rd_ctorHeadAgainstH _ _ _
           | exact rd_isLitH _
           | exact rd_findC _ _
           | exact rd_findTableC _ _
           | exact rd_lsLen _
           | exact rd_Red_appFn _
           | exact rd_Red_appArgs _
           | exact rd_Red_appArgsArr _
           | exact rd_Red_numArgs _
           | exact st_mkFVarH _ _
           | exact st_mkLamH _ _
           | exact M3c.st_mkAppH _ _
           | exact M3c.st_mkNatLitH _
           | exact Knot.st_closeH _ _ _ _
           | exact M3c.st_levelZeroH
           | exact M3c.st_Red_mkE _
           | exact M3c.st_Red_inst1 _ _ _
           | exact M3c.st_Red_instRev _ _ _
           | exact M3a.st_Red_strLitH _
           | exact M3a.st_Red_strLitToCtor _
           | exact st_isEquivLsH _ _
           | exact M3a.st_isEquivLH _ _
           | exact Iota.st_isEquivListLH _ _
           | exact st_natPredH? _ _
           | exact Iota.st_projNodesH _ _ _
           | exact M3c.st_unfoldDefinitionH _ PropPW.st_instLevelParamsH _)
       | with_reducible (first
          | exact StKnot.whnf hK _ _
          | exact StKnot.infer hK _ _
          | exact StKnot.inferIO hK _ _
          | exact StKnot.defeq hK _ _ _
          | exact StKnot.whnfCore hK _ _ _
          | exact st_defEqListH hK _ _ _ _ _
          | exact M3aShared.st_proofIrrelH hK _ _ _ _ _
          | exact M3aShared.st_unitLikeLoopH hK _ _ _ _ _
          | exact M3c.st_reduceNatH hK _ _ _
          | exact M3a.st_reduceProjCoreH _ _ _ _
          | exact Iota.st_iotaRecAtH hK _ _ _ _)
       | with_reducible (refine st_ite ?_ ?_)
       | with_reducible (refine Knot.st_withOpen (fun _ => ?_))
       | with_reducible (refine st_bind ?_ (fun _ => ?_))
       | split))

set_option maxHeartbeats 1000000 in
theorem st_structEtaCertWithH {K : KnotH} (hK : StKnot K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b wtb : H) : St depth (structEtaCertWithHF2 eager K fe depth a b wtb) := by
  unfold structEtaCertWithHF2
  (repeat' (first
       | with_reducible (first
           | exact st_pure _
           | exact st_throw _
           | with_reducible refine st_get_bind ?_ (fun _ => ?_)
           | exact fun _ => rfl
           | exact st_mkProjH _ _ _
           | exact st_M3cProjNodesH _ _ _
           | exact rd_viewE _
           | exact rd_viewS _
           | exact rd_levelsH _
           | exact rd_levelsNilQH _
           | exact rd_hasFvarH _
           | exact rd_headViewH _
           | exact rd_liftFueledH _
           | exact rd_headHintH _ _
           | exact rd_unfoldableHeadH _ _
           | exact rd_sameConstHeadsH _ _
           | exact rd_etaCtorShapeH _ _
           | exact rd_etaCtorPartialH _ _
           | exact rd_recEtaPartialH _ _
           | exact rd_ioNeutralH _
           | exact rd_isForallEH _
           | exact rd_isNatZeroH _ _
           | exact rd_headIsProjH _
           | exact rd_binderPairH? _ _ _
           | exact rd_ctorTargetForH _ _ _ _
           | exact rd_ctorHeadAgainstH _ _ _
           | exact rd_isLitH _
           | exact rd_findC _ _
           | exact rd_findTableC _ _
           | exact rd_lsLen _
           | exact rd_Red_appFn _
           | exact rd_Red_appArgs _
           | exact rd_Red_appArgsArr _
           | exact rd_Red_numArgs _
           | exact st_mkFVarH _ _
           | exact st_mkLamH _ _
           | exact M3c.st_mkAppH _ _
           | exact M3c.st_mkNatLitH _
           | exact Knot.st_closeH _ _ _ _
           | exact M3c.st_levelZeroH
           | exact M3c.st_Red_mkE _
           | exact M3c.st_Red_inst1 _ _ _
           | exact M3c.st_Red_instRev _ _ _
           | exact M3a.st_Red_strLitH _
           | exact M3a.st_Red_strLitToCtor _
           | exact st_isEquivLsH _ _
           | exact M3a.st_isEquivLH _ _
           | exact Iota.st_isEquivListLH _ _
           | exact st_natPredH? _ _
           | exact Iota.st_projNodesH _ _ _
           | exact M3c.st_unfoldDefinitionH _ PropPW.st_instLevelParamsH _)
       | with_reducible (first
          | exact StKnot.whnf hK _ _
          | exact StKnot.infer hK _ _
          | exact StKnot.inferIO hK _ _
          | exact StKnot.defeq hK _ _ _
          | exact StKnot.whnfCore hK _ _ _
          | exact st_defEqListH hK _ _ _ _ _
          | exact M3aShared.st_proofIrrelH hK _ _ _ _ _
          | exact M3aShared.st_unitLikeLoopH hK _ _ _ _ _
          | exact M3c.st_reduceNatH hK _ _ _
          | exact M3a.st_reduceProjCoreH _ _ _ _
          | exact Iota.st_iotaRecAtH hK _ _ _ _)
       | with_reducible (refine st_ite ?_ ?_)
       | with_reducible (refine Knot.st_withOpen (fun _ => ?_))
       | with_reducible (refine st_bind ?_ (fun _ => ?_))
       | split))

set_option maxHeartbeats 1000000 in
theorem st_structEtaFullH {K : KnotH} (hK : StKnot K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : St depth (structEtaFullHF2 eager K fe depth a b) := by
  unfold structEtaFullHF2
  refine st_bind (rd_etaCtorShapeH fe a) (fun _ => ?_)
  refine st_ite ?_ (st_pure _)
  refine st_bind (hK.inferIO _ _) (fun _ => ?_)
  refine st_bind (hK.whnf _ _) (fun _ => ?_)
  exact st_structEtaCertWithH hK eager fe depth a b _

set_option maxHeartbeats 1000000 in
theorem st_structEtaExpandH {K : KnotH} (hK : StKnot K) (eager : Bool) (fe : EnvV) :
    ∀ (n depth : Nat) (a b t : H), St depth (structEtaExpandHF2 eager K fe n depth a b t) := by
  intro n
  induction n with
  | zero =>
    intro depth a b t
    rw [structEtaExpandHF2]
    exact st_structEtaFullH hK eager fe depth a b
  | succ n ih =>
    intro depth a b t
    rw [structEtaExpandHF2]
    refine st_bind (rd_viewE t) (fun v => ?_)
    split
    · refine Knot.st_withOpen (fun _ => ?_)
      refine st_bind (M3c.st_Red_inst1 _ _ _) (fun _ => ?_)
      refine st_bind (M3c.st_mkAppH _ _) (fun _ => ?_)
      refine st_bind (M3c.st_mkAppH _ _) (fun _ => ?_)
      exact ih _ _ _ _
    · exact st_pure _

set_option maxHeartbeats 1000000 in
theorem st_structEtaCertH {K : KnotH} (hK : StKnot K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : St depth (structEtaCertHF2 eager K fe depth a b) := by
  unfold structEtaCertHF2
  refine st_bind (rd_etaCtorShapeH fe a) (fun _ => ?_)
  refine st_ite (st_structEtaFullH hK eager fe depth a b) ?_
  refine st_bind (rd_etaCtorPartialH fe a) (fun o => ?_)
  split
  · refine st_bind (rd_ioNeutralH b) (fun _ => ?_)
    refine st_ite (st_pure _) ?_
    refine st_bind (hK.inferIO _ _) (fun _ => ?_)
    refine st_bind (hK.inferIO _ _) (fun _ => ?_)
    refine st_bind (hK.defeq _ _ _) (fun _ => ?_)
    refine st_ite ?_ (st_pure _)
    exact st_structEtaExpandH hK eager fe _ _ _ _ _
  · exact st_pure _

set_option maxHeartbeats 1000000 in
theorem st_structUnitCertH {K : KnotH} (hK : StKnot K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : St depth (structUnitCertHF2 eager K fe depth a b) := by
  unfold structUnitCertHF2
  (repeat' (first
       | with_reducible (first
           | exact st_pure _
           | exact st_throw _
           | with_reducible refine st_get_bind ?_ (fun _ => ?_)
           | exact fun _ => rfl
           | exact st_mkProjH _ _ _
           | exact st_M3cProjNodesH _ _ _
           | exact rd_viewE _
           | exact rd_viewS _
           | exact rd_levelsH _
           | exact rd_levelsNilQH _
           | exact rd_hasFvarH _
           | exact rd_headViewH _
           | exact rd_liftFueledH _
           | exact rd_headHintH _ _
           | exact rd_unfoldableHeadH _ _
           | exact rd_sameConstHeadsH _ _
           | exact rd_etaCtorShapeH _ _
           | exact rd_etaCtorPartialH _ _
           | exact rd_recEtaPartialH _ _
           | exact rd_ioNeutralH _
           | exact rd_isForallEH _
           | exact rd_isNatZeroH _ _
           | exact rd_headIsProjH _
           | exact rd_binderPairH? _ _ _
           | exact rd_ctorTargetForH _ _ _ _
           | exact rd_ctorHeadAgainstH _ _ _
           | exact rd_isLitH _
           | exact rd_findC _ _
           | exact rd_findTableC _ _
           | exact rd_lsLen _
           | exact rd_Red_appFn _
           | exact rd_Red_appArgs _
           | exact rd_Red_appArgsArr _
           | exact rd_Red_numArgs _
           | exact st_mkFVarH _ _
           | exact st_mkLamH _ _
           | exact M3c.st_mkAppH _ _
           | exact M3c.st_mkNatLitH _
           | exact Knot.st_closeH _ _ _ _
           | exact M3c.st_levelZeroH
           | exact M3c.st_Red_mkE _
           | exact M3c.st_Red_inst1 _ _ _
           | exact M3c.st_Red_instRev _ _ _
           | exact M3a.st_Red_strLitH _
           | exact M3a.st_Red_strLitToCtor _
           | exact st_isEquivLsH _ _
           | exact M3a.st_isEquivLH _ _
           | exact Iota.st_isEquivListLH _ _
           | exact st_natPredH? _ _
           | exact Iota.st_projNodesH _ _ _
           | exact M3c.st_unfoldDefinitionH _ PropPW.st_instLevelParamsH _)
       | with_reducible (first
          | exact StKnot.whnf hK _ _
          | exact StKnot.infer hK _ _
          | exact StKnot.inferIO hK _ _
          | exact StKnot.defeq hK _ _ _
          | exact StKnot.whnfCore hK _ _ _
          | exact st_defEqListH hK _ _ _ _ _
          | exact M3aShared.st_proofIrrelH hK _ _ _ _ _
          | exact M3aShared.st_unitLikeLoopH hK _ _ _ _ _
          | exact M3c.st_reduceNatH hK _ _ _
          | exact M3a.st_reduceProjCoreH _ _ _ _
          | exact Iota.st_iotaRecAtH hK _ _ _ _)
       | with_reducible (refine st_ite ?_ ?_)
       | with_reducible (refine Knot.st_withOpen (fun _ => ?_))
       | with_reducible (refine st_bind ?_ (fun _ => ?_))
       | split))

set_option maxHeartbeats 1000000 in
theorem st_etaCertH {K : KnotH} (hK : StKnot K) (depth : Nat) (ty₁ body₁ b : H) :
    St depth (etaCertHF2 K depth ty₁ body₁ b) := by
  unfold etaCertHF2
  (repeat' (first
       | with_reducible (first
           | exact st_pure _
           | exact st_throw _
           | with_reducible refine st_get_bind ?_ (fun _ => ?_)
           | exact fun _ => rfl
           | exact st_mkProjH _ _ _
           | exact st_M3cProjNodesH _ _ _
           | exact rd_viewE _
           | exact rd_viewS _
           | exact rd_levelsH _
           | exact rd_levelsNilQH _
           | exact rd_hasFvarH _
           | exact rd_headViewH _
           | exact rd_liftFueledH _
           | exact rd_headHintH _ _
           | exact rd_unfoldableHeadH _ _
           | exact rd_sameConstHeadsH _ _
           | exact rd_etaCtorShapeH _ _
           | exact rd_etaCtorPartialH _ _
           | exact rd_recEtaPartialH _ _
           | exact rd_ioNeutralH _
           | exact rd_isForallEH _
           | exact rd_isNatZeroH _ _
           | exact rd_headIsProjH _
           | exact rd_binderPairH? _ _ _
           | exact rd_ctorTargetForH _ _ _ _
           | exact rd_ctorHeadAgainstH _ _ _
           | exact rd_isLitH _
           | exact rd_findC _ _
           | exact rd_findTableC _ _
           | exact rd_lsLen _
           | exact rd_Red_appFn _
           | exact rd_Red_appArgs _
           | exact rd_Red_appArgsArr _
           | exact rd_Red_numArgs _
           | exact st_mkFVarH _ _
           | exact st_mkLamH _ _
           | exact M3c.st_mkAppH _ _
           | exact M3c.st_mkNatLitH _
           | exact Knot.st_closeH _ _ _ _
           | exact M3c.st_levelZeroH
           | exact M3c.st_Red_mkE _
           | exact M3c.st_Red_inst1 _ _ _
           | exact M3c.st_Red_instRev _ _ _
           | exact M3a.st_Red_strLitH _
           | exact M3a.st_Red_strLitToCtor _
           | exact st_isEquivLsH _ _
           | exact M3a.st_isEquivLH _ _
           | exact Iota.st_isEquivListLH _ _
           | exact st_natPredH? _ _
           | exact Iota.st_projNodesH _ _ _
           | exact M3c.st_unfoldDefinitionH _ PropPW.st_instLevelParamsH _)
       | with_reducible (first
          | exact StKnot.whnf hK _ _
          | exact StKnot.infer hK _ _
          | exact StKnot.inferIO hK _ _
          | exact StKnot.defeq hK _ _ _
          | exact StKnot.whnfCore hK _ _ _
          | exact st_defEqListH hK _ _ _ _ _
          | exact M3aShared.st_proofIrrelH hK _ _ _ _ _
          | exact M3aShared.st_unitLikeLoopH hK _ _ _ _ _
          | exact M3c.st_reduceNatH hK _ _ _
          | exact M3a.st_reduceProjCoreH _ _ _ _
          | exact Iota.st_iotaRecAtH hK _ _ _ _)
       | with_reducible (refine st_ite ?_ ?_)
       | with_reducible (refine Knot.st_withOpen (fun _ => ?_))
       | with_reducible (refine st_bind ?_ (fun _ => ?_))
       | split))

set_option maxHeartbeats 1000000 in
theorem st_recEtaTeleH {K : KnotH} (hK : StKnot K) (eager : Bool) (fe : EnvV) :
    ∀ (n depth : Nat) (f T : H), St depth (recEtaTeleHF2 eager K fe n depth f T) := by
  intro n
  induction n with
  | zero =>
    intro depth f T
    rw [recEtaTeleHF2]
    refine st_bind (Iota.st_iotaRecAtH hK fe eager depth f) (fun o => ?_)
    split
    · refine st_bind (hK.infer _ _) (fun _ => ?_)
      refine st_bind (hK.defeq _ _ _) (fun _ => ?_)
      split
      · exact st_pure _
      · exact st_pure _
    · exact st_pure _
  | succ n ih =>
    intro depth f T
    rw [recEtaTeleHF2]
    refine st_bind (hK.whnf _ _) (fun _ => ?_)
    refine st_bind (rd_viewE _) (fun v => ?_)
    split
    · refine Knot.st_withOpen (fun _ => ?_)
      refine st_bind (M3c.st_Red_inst1 _ _ _) (fun _ => ?_)
      refine st_bind (M3c.st_mkAppH _ _) (fun _ => ?_)
      refine st_bind (ih _ _ _) (fun o => ?_)
      split
      · refine st_bind (Knot.st_closeH _ _ _ _) (fun _ => ?_)
        exact st_bind (st_mkLamH _ _) (fun _ => st_pure _)
      · exact st_pure _
    · exact st_pure _

set_option maxHeartbeats 1000000 in
theorem st_recEtaCertH {K : KnotH} (hK : StKnot K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : St depth (recEtaCertHF2 eager K fe depth a b) := by
  unfold recEtaCertHF2
  refine st_bind (rd_ioNeutralH a) (fun _ => ?_)
  refine st_ite (st_pure _) ?_
  refine st_bind (rd_recEtaPartialH fe b) (fun o => ?_)
  split
  · refine st_bind (hK.inferIO _ _) (fun _ => ?_)
    refine st_bind (st_recEtaTeleH hK eager fe _ _ _ _) (fun o' => ?_)
    split
    · exact hK.defeq _ _ _
    · exact st_pure _
  · exact st_pure _

set_option maxHeartbeats 1000000 in
theorem st_stuckIrrelH {K : KnotH} (hK : StKnot K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : St depth (stuckIrrelHF2 eager K fe depth a b) := by
  unfold stuckIrrelHF2
  refine st_bind (rd_plainPairH fe a b) (fun _ => ?_)
  refine st_ite (st_pure _) ?_
  refine st_bind (st_recEtaCertH hK eager fe depth a b) (fun _ => ?_)
  refine st_ite (st_pure _) ?_
  refine st_bind (st_recEtaCertH hK eager fe depth b a) (fun _ => ?_)
  refine st_ite (st_pure _) ?_
  refine st_bind (st_structEtaCertH hK eager fe depth a b) (fun _ => ?_)
  refine st_ite (st_pure _) ?_
  refine st_bind (st_structEtaCertH hK eager fe depth b a) (fun _ => ?_)
  refine st_ite (st_pure _) ?_
  refine st_bind (st_structUnitCertH hK eager fe depth a b) (fun _ => ?_)
  refine st_ite (st_pure _) ?_
  exact M3aShared.st_proofIrrelH hK _ _ _ _ _

set_option maxHeartbeats 1000000 in
theorem st_defeqDomainH {K : KnotH} (hK : StKnot K) (depth : Nat) (fvs : Array H)
    (ty₁ ty₂ dom₂ : H) : St depth (defeqDomainHF2 K depth fvs ty₁ ty₂ dom₂) := by
  unfold defeqDomainHF2
  (repeat' (first
       | with_reducible (first
           | exact st_pure _
           | exact st_throw _
           | with_reducible refine st_get_bind ?_ (fun _ => ?_)
           | exact fun _ => rfl
           | exact st_mkProjH _ _ _
           | exact st_M3cProjNodesH _ _ _
           | exact rd_viewE _
           | exact rd_viewS _
           | exact rd_levelsH _
           | exact rd_levelsNilQH _
           | exact rd_hasFvarH _
           | exact rd_headViewH _
           | exact rd_liftFueledH _
           | exact rd_headHintH _ _
           | exact rd_unfoldableHeadH _ _
           | exact rd_sameConstHeadsH _ _
           | exact rd_etaCtorShapeH _ _
           | exact rd_etaCtorPartialH _ _
           | exact rd_recEtaPartialH _ _
           | exact rd_ioNeutralH _
           | exact rd_isForallEH _
           | exact rd_isNatZeroH _ _
           | exact rd_headIsProjH _
           | exact rd_binderPairH? _ _ _
           | exact rd_ctorTargetForH _ _ _ _
           | exact rd_ctorHeadAgainstH _ _ _
           | exact rd_isLitH _
           | exact rd_findC _ _
           | exact rd_findTableC _ _
           | exact rd_lsLen _
           | exact rd_Red_appFn _
           | exact rd_Red_appArgs _
           | exact rd_Red_appArgsArr _
           | exact rd_Red_numArgs _
           | exact st_mkFVarH _ _
           | exact st_mkLamH _ _
           | exact M3c.st_mkAppH _ _
           | exact M3c.st_mkNatLitH _
           | exact Knot.st_closeH _ _ _ _
           | exact M3c.st_levelZeroH
           | exact M3c.st_Red_mkE _
           | exact M3c.st_Red_inst1 _ _ _
           | exact M3c.st_Red_instRev _ _ _
           | exact M3a.st_Red_strLitH _
           | exact M3a.st_Red_strLitToCtor _
           | exact st_isEquivLsH _ _
           | exact M3a.st_isEquivLH _ _
           | exact Iota.st_isEquivListLH _ _
           | exact st_natPredH? _ _
           | exact Iota.st_projNodesH _ _ _
           | exact M3c.st_unfoldDefinitionH _ PropPW.st_instLevelParamsH _)
       | with_reducible (first
          | exact StKnot.whnf hK _ _
          | exact StKnot.infer hK _ _
          | exact StKnot.inferIO hK _ _
          | exact StKnot.defeq hK _ _ _
          | exact StKnot.whnfCore hK _ _ _
          | exact st_defEqListH hK _ _ _ _ _
          | exact M3aShared.st_proofIrrelH hK _ _ _ _ _
          | exact M3aShared.st_unitLikeLoopH hK _ _ _ _ _
          | exact M3c.st_reduceNatH hK _ _ _
          | exact M3a.st_reduceProjCoreH _ _ _ _
          | exact Iota.st_iotaRecAtH hK _ _ _ _)
       | with_reducible (refine st_ite ?_ ?_)
       | with_reducible (refine Knot.st_withOpen (fun _ => ?_))
       | with_reducible (refine st_bind ?_ (fun _ => ?_))
       | split))

set_option maxHeartbeats 1000000 in
theorem st_defeqBindersH {K : KnotH} (hK : StKnot K) (lam : Bool) :
    ∀ (fuel depth : Nat) (fvs : Array H) (ty₁ body₁ ty₂ body₂ : H),
      St depth (defeqBindersHF2 K lam fuel depth fvs ty₁ body₁ ty₂ body₂) := by
  intro fuel
  induction fuel with
  | zero =>
    intro depth fvs ty₁ body₁ ty₂ body₂
    refine st_bind (M3c.st_Red_instRev _ _ _) (fun _ => ?_)
    refine st_bind (st_defeqDomainH hK _ _ _ _ _) (fun _ => ?_)
    refine st_ite ?_ (st_pure _)
    refine Knot.st_withOpen (fun _ => ?_)
    refine st_bind (rd_binderPairH? _ _ _) (fun _ => ?_)
    refine st_bind (M3c.st_Red_instRev _ _ _) (fun _ => ?_)
    refine st_bind (M3c.st_Red_instRev _ _ _) (fun _ => ?_)
    exact st_defeqBindersInnerH hK _ _ _ _
  | succ n ih =>
    intro depth fvs ty₁ body₁ ty₂ body₂
    delta defeqBindersHF2
    refine st_bind (M3c.st_Red_instRev _ _ _) (fun _ => ?_)
    refine st_bind (st_defeqDomainH hK _ _ _ _ _) (fun _ => ?_)
    refine st_ite ?_ (st_pure _)
    refine Knot.st_withOpen (fun fv => ?_)
    refine st_bind (rd_binderPairH? _ _ _) (fun o => ?_)
    cases o with
    | none =>
      refine st_bind (M3c.st_Red_instRev _ _ _) (fun _ => ?_)
      refine st_bind (M3c.st_Red_instRev _ _ _) (fun _ => ?_)
      exact st_defeqBindersInnerH hK _ _ _ _
    | some t =>
      obtain ⟨ty₁', body₁', ty₂', body₂'⟩ := t
      have ih' : ∀ (d : Nat) (vs : Array H) (t₁ c₁ t₂ c₂ : H),
          St d (defeqBindersHF2 K lam n d vs t₁ c₁ t₂ c₂) := ih
      delta defeqBindersHF2 at ih'
      exact ih' (depth + 1) (fvs.push fv) ty₁' body₁' ty₂' body₂'

set_option maxHeartbeats 1000000 in
theorem st_quickDefEqH {K : KnotH} (hK : StKnot K) (depth : Nat) (a b : H) :
    St depth (quickDefEqHF2 K depth a b) := by
  unfold quickDefEqHF2
  refine st_ite (st_pure _) ?_
  refine st_bind (rd_viewE a) (fun va => ?_)
  refine st_bind (rd_viewE b) (fun vb => ?_)
  split
  · refine st_bind (M3a.st_isEquivLH _ _) (fun _ => ?_)
    exact st_bind (rd_liftFueledH _)
      (fun _ => st_pure _)
  · exact st_pure _
  · exact st_pure _
  · exact st_pure _
  · exact st_pure _
  · exact st_bind (st_defeqBindersH hK _ _ _ _ _ _ _ _) (fun _ => st_pure _)
  · exact st_bind (st_defeqBindersH hK _ _ _ _ _ _ _ _) (fun _ => st_pure _)
  · exact st_pure _

set_option maxHeartbeats 1000000 in
theorem st_defeqOffsetH {K : KnotH} (hK : StKnot K) (fe : EnvV) (depth : Nat) (a b : H) :
    St depth (defeqOffsetHF2 K fe depth a b) := by
  unfold defeqOffsetHF2
  (repeat' (first
       | with_reducible (first
           | exact st_pure _
           | exact st_throw _
           | with_reducible refine st_get_bind ?_ (fun _ => ?_)
           | exact fun _ => rfl
           | exact st_mkProjH _ _ _
           | exact st_M3cProjNodesH _ _ _
           | exact rd_viewE _
           | exact rd_viewS _
           | exact rd_levelsH _
           | exact rd_levelsNilQH _
           | exact rd_hasFvarH _
           | exact rd_headViewH _
           | exact rd_liftFueledH _
           | exact rd_headHintH _ _
           | exact rd_unfoldableHeadH _ _
           | exact rd_sameConstHeadsH _ _
           | exact rd_etaCtorShapeH _ _
           | exact rd_etaCtorPartialH _ _
           | exact rd_recEtaPartialH _ _
           | exact rd_ioNeutralH _
           | exact rd_isForallEH _
           | exact rd_isNatZeroH _ _
           | exact rd_headIsProjH _
           | exact rd_binderPairH? _ _ _
           | exact rd_ctorTargetForH _ _ _ _
           | exact rd_ctorHeadAgainstH _ _ _
           | exact rd_isLitH _
           | exact rd_findC _ _
           | exact rd_findTableC _ _
           | exact rd_lsLen _
           | exact rd_Red_appFn _
           | exact rd_Red_appArgs _
           | exact rd_Red_appArgsArr _
           | exact rd_Red_numArgs _
           | exact st_mkFVarH _ _
           | exact st_mkLamH _ _
           | exact M3c.st_mkAppH _ _
           | exact M3c.st_mkNatLitH _
           | exact Knot.st_closeH _ _ _ _
           | exact M3c.st_levelZeroH
           | exact M3c.st_Red_mkE _
           | exact M3c.st_Red_inst1 _ _ _
           | exact M3c.st_Red_instRev _ _ _
           | exact M3a.st_Red_strLitH _
           | exact M3a.st_Red_strLitToCtor _
           | exact st_isEquivLsH _ _
           | exact M3a.st_isEquivLH _ _
           | exact Iota.st_isEquivListLH _ _
           | exact st_natPredH? _ _
           | exact Iota.st_projNodesH _ _ _
           | exact M3c.st_unfoldDefinitionH _ PropPW.st_instLevelParamsH _)
       | with_reducible (first
          | exact StKnot.whnf hK _ _
          | exact StKnot.infer hK _ _
          | exact StKnot.inferIO hK _ _
          | exact StKnot.defeq hK _ _ _
          | exact StKnot.whnfCore hK _ _ _
          | exact st_defEqListH hK _ _ _ _ _
          | exact M3aShared.st_proofIrrelH hK _ _ _ _ _
          | exact M3aShared.st_unitLikeLoopH hK _ _ _ _ _
          | exact M3c.st_reduceNatH hK _ _ _
          | exact M3a.st_reduceProjCoreH _ _ _ _
          | exact Iota.st_iotaRecAtH hK _ _ _ _)
       | with_reducible (refine st_ite ?_ ?_)
       | with_reducible (refine Knot.st_withOpen (fun _ => ?_))
       | with_reducible (refine st_bind ?_ (fun _ => ?_))
       | split))

set_option maxHeartbeats 1000000 in
theorem st_deltaQuickH {K : KnotH} (hK : StKnot K) (depth : Nat) (a b : H) :
    St depth (deltaQuickHF2 K depth a b) := by
  unfold deltaQuickHF2
  refine st_bind (st_quickDefEqH hK depth a b) (fun o => ?_)
  split
  · exact st_pure _
  · exact st_pure _
  · exact st_pure _

set_option maxHeartbeats 2000000 in
theorem st_defeqStuckH {K : KnotH} (hK : StKnot K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : St depth (defeqStuckHF2 eager K fe depth a b) := by
  unfold defeqStuckHF2
  refine st_bind (rd_viewE a) (fun va => ?_)
  refine st_bind (rd_viewE b) (fun vb => ?_)
  repeat' (first
    | with_reducible (first
        | exact st_pure _
        | exact st_throw _
        | with_reducible refine st_get_bind ?_ (fun _ => ?_)
        | exact fun _ => rfl
        | exact st_mkProjH _ _ _
        | exact st_M3cProjNodesH _ _ _
        | exact rd_viewE _
        | exact rd_viewS _
        | exact rd_levelsH _
        | exact rd_levelsNilQH _
        | exact rd_hasFvarH _
        | exact rd_headViewH _
        | exact rd_liftFueledH _
        | exact rd_headHintH _ _
        | exact rd_unfoldableHeadH _ _
        | exact rd_sameConstHeadsH _ _
        | exact rd_etaCtorShapeH _ _
        | exact rd_etaCtorPartialH _ _
        | exact rd_recEtaPartialH _ _
        | exact rd_ioNeutralH _
        | exact rd_isForallEH _
        | exact rd_isNatZeroH _ _
        | exact rd_headIsProjH _
        | exact rd_binderPairH? _ _ _
        | exact rd_ctorTargetForH _ _ _ _
        | exact rd_ctorHeadAgainstH _ _ _
        | exact rd_isLitH _
        | exact rd_findC _ _
        | exact rd_findTableC _ _
        | exact rd_lsLen _
        | exact rd_Red_appFn _
        | exact rd_Red_appArgs _
        | exact rd_Red_appArgsArr _
        | exact rd_Red_numArgs _
        | exact st_mkFVarH _ _
        | exact st_mkLamH _ _
        | exact M3c.st_mkAppH _ _
        | exact M3c.st_mkNatLitH _
        | exact Knot.st_closeH _ _ _ _
        | exact M3c.st_levelZeroH
        | exact M3c.st_Red_mkE _
        | exact M3c.st_Red_inst1 _ _ _
        | exact M3c.st_Red_instRev _ _ _
        | exact M3a.st_Red_strLitH _
        | exact M3a.st_Red_strLitToCtor _
        | exact st_isEquivLsH _ _
        | exact M3a.st_isEquivLH _ _
        | exact Iota.st_isEquivListLH _ _
        | exact st_natPredH? _ _
        | exact Iota.st_projNodesH _ _ _
        | exact M3c.st_unfoldDefinitionH _ PropPW.st_instLevelParamsH _)
    | with_reducible (first
       | exact st_stuckIrrelH hK _ _ _ _ _
       | exact st_etaCertH hK _ _ _ _
       | exact st_defEqListH hK _ _ _ _ _
       | exact StKnot.defeq hK _ _ _)
    | with_reducible (refine st_ite ?_ ?_)
    | with_reducible (refine st_bind ?_ (fun _ => ?_))
    | split)

end ConLecheX86.F2.Prove.F11.Strict.Defeq
