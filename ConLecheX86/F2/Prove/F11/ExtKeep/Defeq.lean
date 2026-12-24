import ConLecheX86.Prove.F11.ExtKeep.Defeq
import ConLecheX86.F2.Prove.F11.ExtKeep.WhnfCore
import ConLecheX86.M3c.Defeq
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep.Knot
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep
open ConLecheX86.Prove.F11.ExtKeep.M3c
open ConLecheX86.Prove.F11.ExtKeep.Infer
open ConLecheX86.Prove.F11.ExtKeep.M3a
open ConLecheX86.Prove.F11.ExtKeep.M3aShared
open ConLecheX86.Prove.F11.ExtKeep.PropPW
open ConLecheX86.Prove.F11.ExtKeep.Iota
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Iota

namespace ConLecheX86.F2.Prove.F11.ExtKeep.Defeq
open_if_ns ConLecheX86.Prove.F11.ExtKeep.Defeq
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

/-! ## The store reads the defeq procedure needs that the earlier parts did not -/

/-- `mkFVarH`, `mkLamH`: one interned node each. -/
theorem kExtKeep_mkFVarH (idx : Nat) (ty : H) : KExtKeep (mkFVarHF2 idx ty) := by
  unfold mkFVarHF2
  exact M3c.kExtKeep_liftW (fun st a st' hi => M3c.intern_keeps (.e (.fvar idx ty)) st a st' (ConLecheX86.Link.mkFVar2_ok hi).2)

theorem kExtKeep_mkLamH (t b : H) : KExtKeep (mkLamHF2 t b) := by
  unfold mkLamHF2; exact M3c.kExtKeep_mkE _

/-- `mkProjH`: one interned projection node. -/
theorem kExtKeep_mkProjH (S : H) (i : Nat) (e : H) : KExtKeep (mkProjHF2 S i e) := by
  unfold mkProjHF2; exact M3c.kExtKeep_mkE _

/-- `M3c.projNodesH`: CoreC's `projNodesI` at the defeq layer - the `.proj T i b` nodes for the indices,
one interned node each. (M3a has a `projNodesH` of its own; both are needed, under their own names.) -/
theorem kExtKeep_M3cProjNodesH (T b : H) :
    ∀ is : List Nat, KExtKeep (M3c.projNodesHF2 T b is) := by
  intro is
  induction is with
  | nil => rw [M3c.projNodesHF2]; exact kExtKeep_pure _
  | cons i rest ih =>
    rw [M3c.projNodesHF2]
    refine kExtKeep_bind (kExtKeep_mkProjH _ _ _) (fun _ => ?_)
    exact kExtKeep_bind ih (fun _ => kExtKeep_pure _)

/-- `isEquivLsH`: the two level lists read, then M3k's pairwise comparison. -/
theorem kExtKeep_isEquivLsH (us vs : H) : KExtKeep (isEquivLsHF2 us vs) := by
  unfold isEquivLsHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_levelsH us)) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_levelsH vs)) (fun _ => ?_)
  exact Iota.kExtKeep_isEquivListLH _ _

scoped macro "sleaf2" : tactic => `(tactic| with_reducible (first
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

scoped macro "scone2" : tactic => `(tactic|
  (repeat' (first
     | with_reducible refine kStateSame_bind ?_ (fun _ => ?_)
     | sleaf2
     | split)))

/-- `natPredH?`: a literal's predecessor is interned, so this one keeps the numbers and not the store. -/
theorem kExtKeep_natPredH? (fe : EnvV) (e : H) : KExtKeep (natPredH?MkF2 fe e) := by
  unfold natPredH?MkF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · exact kExtKeep_bind (M3c.kExtKeep_mkNatLitHMk _) (fun _ => kExtKeep_pure _)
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

scoped macro "dleaf2" : tactic => `(tactic| with_reducible (first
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
  | exact M3c.kExtKeep_mkAppH _ _
  | exact M3c.kExtKeep_mkNatLitH _
  | exact kExtKeep_closeHF2 _ _ _ _
  | exact M3c.kExtKeep_levelZeroH
  | exact M3c.kExtKeep_Red_mkE _
  | exact M3c.kExtKeep_Red_inst1 _ _ _
  | exact M3c.kExtKeep_Red_instRev _ _ _
  | exact M3a.kExtKeep_Red_strLitH _
  | exact M3a.kExtKeep_Red_strLitToCtor _
  | exact kExtKeep_isEquivLsH _ _
  | exact M3a.kExtKeep_isEquivLH _ _
  | exact Iota.kExtKeep_isEquivListLH _ _
  | exact kExtKeep_natPredH? _ _
  | exact Iota.kExtKeep_projNodesH _ _ _
  | exact M3c.kExtKeep_unfoldDefinitionH _ PropPW.kExtKeep_instLevelParamsH _))

/-- The cone: the combinators first (a `bind`, an `if`, an opened binder), so that no leaf is tried at their nodes; then
the leaves, then the knot's own record (given as the argument, so that no name has to be
guessed through macro hygiene), then `split`. -/
scoped macro "dcone2" h:ident : tactic => `(tactic|
  (repeat' (first
     | with_reducible (refine kExtKeep_bind ?_ (fun _ => ?_))
     | with_reducible (refine kExtKeep_ite ?_ ?_)
     | with_reducible (refine kExtKeep_withOpenF2 (fun _ => ?_))
     | dleaf2
     | with_reducible (first
        | exact KnotKeepsX.whnf $h _ _
        | exact KnotKeepsX.infer $h _ _
        | exact KnotKeepsX.inferIO $h _ _
        | exact KnotKeepsX.defeq $h _ _ _
        | exact KnotKeepsX.whnfCore $h _ _ _
        | exact kExtKeep_defEqListH $h _ _ _ _ _
        | exact M3aShared.kExtKeep_proofIrrelH $h _ _ _ _ _
        | exact M3aShared.kExtKeep_unitLikeLoopH $h _ _ _ _ _
        | exact M3c.kExtKeep_reduceNatH $h _ _ _
        | exact M3a.kExtKeep_reduceProjCoreH _ _ _ _
        | exact Iota.kExtKeep_iotaRecAtH $h _ _ _ _)
     | split)))

set_option maxHeartbeats 1000000 in
/-- `defeqSpineH`: same constant head, same spine length, equivalent levels, arguments last to first. -/
theorem kExtKeep_defeqSpineH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KExtKeep (defeqSpineHF2 eager K fe depth a b) := by
  unfold defeqSpineHF2; dcone2 hK

set_option maxHeartbeats 1000000 in
/-- `structEtaCertWithH`: the structure-η certificate against a known target type. -/
theorem kExtKeep_structEtaCertWithH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b wtb : H) : KExtKeep (structEtaCertWithHF2 eager K fe depth a b wtb) := by
  unfold structEtaCertWithHF2; dcone2 hK

set_option maxHeartbeats 1000000 in
theorem kExtKeep_structEtaFullH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KExtKeep (structEtaFullHF2 eager K fe depth a b) := by
  unfold structEtaFullHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_etaCtorShapeH fe a)) (fun _ => ?_)
  refine kExtKeep_ite ?_ (kExtKeep_pure _)
  refine kExtKeep_bind (hK.inferIO _ _) (fun _ => ?_)
  refine kExtKeep_bind (hK.whnf _ _) (fun _ => ?_)
  exact kExtKeep_structEtaCertWithH hK eager fe depth a b _

set_option maxHeartbeats 1000000 in
/-- `structEtaExpandH`: `n` binders opened, then the full certificate. -/
theorem kExtKeep_structEtaExpandH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV) :
    ∀ (n depth : Nat) (a b t : H), KExtKeep (structEtaExpandHF2 eager K fe n depth a b t) := by
  intro n
  induction n with
  | zero =>
    intro depth a b t
    rw [structEtaExpandHF2]
    exact kExtKeep_structEtaFullH hK eager fe depth a b
  | succ n ih =>
    intro depth a b t
    rw [structEtaExpandHF2]
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE t)) (fun v => ?_)
    split
    · refine kExtKeep_withOpenF2 (fun _ => ?_)
      refine kExtKeep_bind (M3c.kExtKeep_Red_inst1 _ _ _) (fun _ => ?_)
      refine kExtKeep_bind (M3c.kExtKeep_mkAppH _ _) (fun _ => ?_)
      refine kExtKeep_bind (M3c.kExtKeep_mkAppH _ _) (fun _ => ?_)
      exact ih _ _ _ _
    · exact kExtKeep_pure _

set_option maxHeartbeats 1000000 in
/-- `structEtaCertH`: the saturated case, else the partial one through the expansion. -/
theorem kExtKeep_structEtaCertH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KExtKeep (structEtaCertHF2 eager K fe depth a b) := by
  unfold structEtaCertHF2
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
    (depth : Nat) (a b : H) : KExtKeep (structUnitCertHF2 eager K fe depth a b) := by
  unfold structUnitCertHF2; dcone2 hK

set_option maxHeartbeats 1000000 in
/-- `etaCertH`: λ-η with the body type checked. -/
theorem kExtKeep_etaCertH {K : KnotH} (hK : KnotKeepsX K) (depth : Nat) (ty₁ body₁ b : H) :
    KExtKeep (etaCertHF2 K depth ty₁ body₁ b) := by
  unfold etaCertHF2; dcone2 hK

set_option maxHeartbeats 1000000 in
/-- `recEtaTeleH`: the recursor's telescope opened, the ι step taken, the λ rebuilt. -/
theorem kExtKeep_recEtaTeleH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV) :
    ∀ (n depth : Nat) (f T : H), KExtKeep (recEtaTeleHF2 eager K fe n depth f T) := by
  intro n
  induction n with
  | zero =>
    intro depth f T
    rw [recEtaTeleHF2]
    refine kExtKeep_bind (Iota.kExtKeep_iotaRecAtH hK fe eager depth f) (fun o => ?_)
    split
    · refine kExtKeep_bind (hK.infer _ _) (fun _ => ?_)
      refine kExtKeep_bind (hK.defeq _ _ _) (fun _ => ?_)
      split
      · exact kExtKeep_pure _
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _
  | succ n ih =>
    intro depth f T
    rw [recEtaTeleHF2]
    refine kExtKeep_bind (hK.whnf _ _) (fun _ => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE _)) (fun v => ?_)
    split
    · refine kExtKeep_withOpenF2 (fun _ => ?_)
      refine kExtKeep_bind (M3c.kExtKeep_Red_inst1 _ _ _) (fun _ => ?_)
      refine kExtKeep_bind (M3c.kExtKeep_mkAppH _ _) (fun _ => ?_)
      refine kExtKeep_bind (ih _ _ _) (fun o => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_closeHF2 _ _ _ _) (fun _ => ?_)
        exact kExtKeep_bind (kExtKeep_mkLamH _ _) (fun _ => kExtKeep_pure _)
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _

set_option maxHeartbeats 1000000 in
/-- `recEtaCertH`: recursor η on the right side. -/
theorem kExtKeep_recEtaCertH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KExtKeep (recEtaCertHF2 eager K fe depth a b) := by
  unfold recEtaCertHF2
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
    (depth : Nat) (a b : H) : KExtKeep (stuckIrrelHF2 eager K fe depth a b) := by
  unfold stuckIrrelHF2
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
  exact M3aShared.kExtKeep_proofIrrelH hK _ _ _ _ _

set_option maxHeartbeats 1000000 in
/-- `defeqDomainH`: syntactically equal domains pass without opening. -/
theorem kExtKeep_defeqDomainH {K : KnotH} (hK : KnotKeepsX K) (depth : Nat) (fvs : Array H)
    (ty₁ ty₂ dom₂ : H) : KExtKeep (defeqDomainHF2 K depth fvs ty₁ ty₂ dom₂) := by
  unfold defeqDomainHF2; dcone2 hK

set_option maxHeartbeats 1000000 in
theorem kExtKeep_defeqBindersH {K : KnotH} (hK : KnotKeepsX K) (lam : Bool) :
    ∀ (fuel depth : Nat) (fvs : Array H) (ty₁ body₁ ty₂ body₂ : H),
      KExtKeep (defeqBindersHF2 K lam fuel depth fvs ty₁ body₁ ty₂ body₂) := by
  intro fuel
  induction fuel with
  | zero =>
    intro depth fvs ty₁ body₁ ty₂ body₂
    refine kExtKeep_bind (M3c.kExtKeep_Red_instRev _ _ _) (fun _ => ?_)
    refine kExtKeep_bind (kExtKeep_defeqDomainH hK _ _ _ _ _) (fun _ => ?_)
    refine kExtKeep_ite ?_ (kExtKeep_pure _)
    refine kExtKeep_withOpenF2 (fun _ => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_binderPairH? _ _ _)) (fun _ => ?_)
    refine kExtKeep_bind (M3c.kExtKeep_Red_instRev _ _ _) (fun _ => ?_)
    refine kExtKeep_bind (M3c.kExtKeep_Red_instRev _ _ _) (fun _ => ?_)
    exact kExtKeep_defeqBindersInnerH hK _ _ _ _
  | succ n ih =>
    intro depth fvs ty₁ body₁ ty₂ body₂
    delta defeqBindersHF2
    refine kExtKeep_bind (M3c.kExtKeep_Red_instRev _ _ _) (fun _ => ?_)
    refine kExtKeep_bind (kExtKeep_defeqDomainH hK _ _ _ _ _) (fun _ => ?_)
    refine kExtKeep_ite ?_ (kExtKeep_pure _)
    refine kExtKeep_withOpenF2 (fun fv => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_binderPairH? _ _ _)) (fun o => ?_)
    cases o with
    | none =>
      refine kExtKeep_bind (M3c.kExtKeep_Red_instRev _ _ _) (fun _ => ?_)
      refine kExtKeep_bind (M3c.kExtKeep_Red_instRev _ _ _) (fun _ => ?_)
      exact kExtKeep_defeqBindersInnerH hK _ _ _ _
    | some t =>
      obtain ⟨ty₁', body₁', ty₂', body₂'⟩ := t
      have ih' : ∀ (d : Nat) (vs : Array H) (t₁ c₁ t₂ c₂ : H),
          KExtKeep (defeqBindersHF2 K lam n d vs t₁ c₁ t₂ c₂) := ih
      delta defeqBindersHF2 at ih'
      exact ih' (depth + 1) (fvs.push fv) ty₁' body₁' ty₂' body₂'

set_option maxHeartbeats 1000000 in
/-- `quickDefEqH`: the syntactic and binder arms. -/
theorem kExtKeep_quickDefEqH {K : KnotH} (hK : KnotKeepsX K) (depth : Nat) (a b : H) :
    KExtKeep (quickDefEqHF2 K depth a b) := by
  unfold quickDefEqHF2
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE a)) (fun va => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE b)) (fun vb => ?_)
  split
  · refine kExtKeep_bind (M3a.kExtKeep_isEquivLH _ _) (fun _ => ?_)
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
    KExtKeep (defeqOffsetHF2 K fe depth a b) := by
  unfold defeqOffsetHF2; dcone2 hK

set_option maxHeartbeats 1000000 in
/-- `deltaQuickH`. -/
theorem kExtKeep_deltaQuickH {K : KnotH} (hK : KnotKeepsX K) (depth : Nat) (a b : H) :
    KExtKeep (deltaQuickHF2 K depth a b) := by
  unfold deltaQuickHF2
  refine kExtKeep_bind (kExtKeep_quickDefEqH hK depth a b) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_pure _
  · exact kExtKeep_pure _

set_option maxHeartbeats 2000000 in
/-- `defeqStuckH`: the arms in CoreC's order, each failing arm ending in `stuckIrrelH`. -/
theorem kExtKeep_defeqStuckH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KExtKeep (defeqStuckHF2 eager K fe depth a b) := by
  unfold defeqStuckHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE a)) (fun va => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE b)) (fun vb => ?_)
  repeat' (first
    | dleaf2
    | with_reducible (first
       | exact kExtKeep_stuckIrrelH hK _ _ _ _ _
       | exact kExtKeep_etaCertH hK _ _ _ _
       | exact kExtKeep_defEqListH hK _ _ _ _ _
       | exact KnotKeepsX.defeq hK _ _ _)
    | with_reducible (refine kExtKeep_ite ?_ ?_)
    | with_reducible (refine kExtKeep_bind ?_ (fun _ => ?_))
    | split)

end ConLecheX86.F2.Prove.F11.ExtKeep.Defeq
