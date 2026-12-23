import ConLecheX86.Prove.F11.BelowKeep.M3a

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot
open ConLecheX86.Prove.F11.BelowKeep.M3c
open ConLecheX86.Prove.F11.BelowKeep.Infer
open ConLecheX86.Prove.F11.BelowKeep.M3a

namespace ConLecheX86.Prove.F11.BelowKeep.M3aShared

/-- `Red.instLPH`: the level-parameter instantiation. -/
theorem kExtKeep_Red_instLPH (ks us : List Handle) (e : Handle) :
    KExtKeep (Red.instLPH ks us e) := by
  unfold Red.instLPH
  exact kExtKeep_runW (fun _ _ _ hr => Levels.instLPW_ext hr)

/-- `Red.substLH`: one level substituted. -/
theorem kExtKeep_Red_substLH (ks us : List Handle) (u : Handle) :
    KExtKeep (Red.substLH ks us u) := by
  unfold Red.substLH
  exact kExtKeep_runW (fun st a st' hr =>
    Levels.substLW_ext hr)

/-- `Red.substLsH`: a list of levels substituted. -/
theorem kExtKeep_Red_substLsH (ks us ls : List Handle) :
    KExtKeep (Red.substLsH ks us ls) := by
  unfold Red.substLsH
  exact kExtKeep_runW (fun st a st' hr =>
    Levels.substLsW_ext hr)

/-- `Red.instSpineH`: the spine instantiation (part one's `instSpineW_decl`). -/
theorem kExtKeep_Red_instSpineH (args : List Handle) (t : Nat) (e : Handle) :
    KExtKeep (Red.instSpineH args t e) := by
  unfold Red.instSpineH
  exact kExtKeep_runW (fun _ _ _ hr => instSpineW_decl hr)

/-- `Red.piResidualH`: the ∀ residual along a spine (part one's `piResidualW_decl`). -/
theorem kExtKeep_Red_piResidualH (e : Handle) (args : List Handle) :
    KExtKeep (Red.piResidualH e args) := by
  unfold Red.piResidualH
  exact kExtKeep_runW (fun _ _ _ hr => piResidualW_decl hr)

theorem kStateSame_Red_decE (h : Handle) : KStateSame (Red.decE h) := kStateSame_readS _

theorem kStateSame_Red_decL (h : Handle) : KStateSame (Red.decL h) := kStateSame_readS _

theorem kStateSame_Red_decEs (hs : List Handle) : KStateSame (Red.decEs hs) := kStateSame_readS _

theorem kStateSame_Red_decLs (hs : List Handle) : KStateSame (Red.decLs hs) := kStateSame_readS _

theorem kStateSame_Red_decNs (hs : List Handle) : KStateSame (Red.decNs hs) := kStateSame_readS _

theorem kStateSame_Red_decCV (cv : CValH) : KStateSame (Red.decCV cv) := kStateSame_readS _

theorem kStateSame_Red_notProofFastD (fe : EnvV) (m : Handle) :
    KStateSame (Red.notProofFastD fe m) := by
  unfold Red.notProofFastD
  refine kStateSame_bind (kStateSame_Red_decE m) (fun _ => ?_)
  exact kStateSame_bind kStateSame_get (fun _ => kStateSame_pure _)

theorem kStateSame_Red_isProofFastD (fe : EnvV) (m : Handle) :
    KStateSame (Red.isProofFastD fe m) := by
  unfold Red.isProofFastD
  refine kStateSame_bind (kStateSame_Red_decE m) (fun _ => ?_)
  exact kStateSame_bind kStateSame_get (fun _ => kStateSame_pure _)

theorem kStateSame_Red_formerNeverZeroD (cvT : CValH) (us : List Handle) :
    KStateSame (Red.formerNeverZeroD cvT us) := by
  unfold Red.formerNeverZeroD
  refine kStateSame_bind (kStateSame_Red_decCV cvT) (fun _ => ?_)
  exact kStateSame_bind (kStateSame_Red_decLs us) (fun _ => kStateSame_pure _)

theorem kStateSame_Red_zeronessNeverD (s : Handle) : KStateSame (Red.zeronessNeverD s) := by
  unfold Red.zeronessNeverD
  exact kStateSame_bind (kStateSame_Red_decL s) (fun _ => kStateSame_pure _)

theorem kStateSame_Red_fabGuardD (d : Nat) (fab major : Handle) :
    KStateSame (Red.fabGuardD d fab major) := by
  unfold Red.fabGuardD
  refine kStateSame_bind (kStateSame_Red_decE fab) (fun _ => ?_)
  exact kStateSame_bind (kStateSame_Red_decE major) (fun _ => kStateSame_pure _)

/-- `Red.fueled`: an answer, or the level comparison's decline. -/
theorem kStateSame_Red_fueled (o : Option Bool) : KStateSame (Red.fueled o) := by
  unfold Red.fueled
  split
  · exact kStateSame_pure _
  · exact kStateSame_throw _

theorem kExtKeep_Red_fueled (o : Option Bool) : KExtKeep (Red.fueled o) :=
  kExtKeep_of_stateSame (kStateSame_Red_fueled o)

/-- `Red.zeroL`: the level `zero`, interned. -/
theorem kExtKeep_Red_zeroL : KExtKeep Red.zeroL := by
  unfold Red.zeroL
  exact kExtKeep_runW (fun _ _ _ hr => intern_extTop hr)

/-- `defEqListH`: `defeq` pairwise, left to right. -/
theorem kExtKeep_defEqListH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat) :
    ∀ (as bs : List Handle), KExtKeep (defEqListH fe eager K d as bs) := by
  intro as
  induction as with
  | nil =>
    intro bs
    cases bs with
    | nil => unfold defEqListH; exact kExtKeep_pure _
    | cons b bs => unfold defEqListH; exact kExtKeep_pure _
  | cons a as ih =>
    intro bs
    cases bs with
    | nil => unfold defEqListH; exact kExtKeep_pure _
    | cons b bs =>
      unfold defEqListH
      refine kExtKeep_bind (hK.defeq d a b) (fun ok => ?_)
      split
      · exact ih bs
      · exact kExtKeep_pure _

/-- `proofIrrelH`: both sides' io types head-normalized to a sort equivalent to `Prop`. -/
theorem kExtKeep_proofIrrelH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat)
    (a b : Handle) : KExtKeep (proofIrrelH fe eager K d a b) := by
  unfold proofIrrelH
  refine kExtKeep_bind (hK.inferIO d a) (fun ta => ?_)
  refine kExtKeep_bind (hK.inferIO d ta) (fun tta => ?_)
  refine kExtKeep_bind (hK.whnf d tta) (fun wtta => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view wtta)) (fun v => ?_)
  split
  · refine kExtKeep_bind kExtKeep_Red_zeroL (fun z => ?_)
    refine kExtKeep_bind (kExtKeep_isEquivLH _ _) (fun e1 => ?_)
    refine kExtKeep_bind (kExtKeep_Red_fueled _) (fun okA => ?_)
    refine kExtKeep_bind (hK.inferIO d b) (fun tb => ?_)
    refine kExtKeep_bind (hK.inferIO d tb) (fun ttb => ?_)
    refine kExtKeep_bind (hK.whnf d ttb) (fun wttb => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view wttb)) (fun v2 => ?_)
    split
    · refine kExtKeep_bind kExtKeep_Red_zeroL (fun z2 => ?_)
      refine kExtKeep_bind (kExtKeep_isEquivLH _ _) (fun e2 => ?_)
      exact kExtKeep_bind (kExtKeep_Red_fueled _) (fun _ => kExtKeep_pure _)
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

/-- `isPropTypeH`: `T`'s io type head-normalizes to a sort equivalent to `Prop`. -/
theorem kExtKeep_isPropTypeH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat)
    (T : Handle) : KExtKeep (isPropTypeH fe eager K d T) := by
  unfold isPropTypeH
  refine kExtKeep_bind (hK.inferIO d T) (fun tt => ?_)
  refine kExtKeep_bind (hK.whnf d tt) (fun w => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view w)) (fun v => ?_)
  split
  · refine kExtKeep_bind kExtKeep_Red_zeroL (fun z => ?_)
    exact kExtKeep_bind (kExtKeep_isEquivLH _ _) (fun _ => kExtKeep_Red_fueled _)
  · exact kExtKeep_pure _

/-- `unitLikeShapeH`: the η family's constructor telescope at the instance's levels. -/
theorem kExtKeep_unitLikeShapeH (fe : EnvV) (w : Handle) :
    KExtKeep (unitLikeShapeH fe w) := by
  unfold unitLikeShapeH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn w)) (fun hd => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view hd)) (fun hv => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_findC fe _)) (fun ci => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_lsLen _)) (fun nus => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_findTable fe _)) (fun tb => ?_)
        split
        · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appArgs w)) (fun as => ?_)
          split
          · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_findC fe _)) (fun ci2 => ?_)
            split
            · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_lsView _)) (fun usL => ?_)
              refine kExtKeep_bind (kExtKeep_Red_instLPH _ _ _) (fun ty => ?_)
              refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)
              split
              · exact kExtKeep_bind (kExtKeep_Red_instRev _ _ _) (fun _ => kExtKeep_pure _)
              · exact kExtKeep_pure _
            · exact kExtKeep_pure _
          · exact kExtKeep_pure _
        · exact kExtKeep_pure _
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

/-- `unitLikeFieldsH`: each field binder a proposition or unit-like, with the field test given. -/
theorem kExtKeep_unitLikeFieldsH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool)
    {ul : Nat → Handle → RM Bool} (hul : ∀ d x, KExtKeep (ul d x)) :
    ∀ (n d : Nat) (t : Handle), KExtKeep (unitLikeFieldsH fe eager K ul n d t) := by
  intro n
  induction n with
  | zero => intro d t; unfold unitLikeFieldsH; exact kExtKeep_pure _
  | succ n ih =>
    intro d t
    unfold unitLikeFieldsH
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view t)) (fun v => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_isPropTypeH hK fe eager d _) (fun p => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_Red_mkE _) (fun _ => ?_)
        exact kExtKeep_bind (kExtKeep_Red_inst1 _ _ _) (fun _ => ih _ _)
      · refine kExtKeep_bind (hul d _) (fun q => ?_)
        split
        · refine kExtKeep_bind (kExtKeep_Red_mkE _) (fun _ => ?_)
          exact kExtKeep_bind (kExtKeep_Red_inst1 _ _ _) (fun _ => ih _ _)
        · exact kExtKeep_pure _
    · exact kExtKeep_pure _

/-- `unitLikeStructH`: the shape, then the field loop. -/
theorem kExtKeep_unitLikeStructH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool)
    {ul : Nat → Handle → RM Bool} (hul : ∀ d x, KExtKeep (ul d x)) (d : Nat) (w : Handle) :
    KExtKeep (unitLikeStructH fe eager K ul d w) := by
  unfold unitLikeStructH
  refine kExtKeep_bind (kExtKeep_unitLikeShapeH fe w) (fun o => ?_)
  split
  · exact kExtKeep_unitLikeFieldsH hK fe eager hul _ _ _
  · exact kExtKeep_pure _

/-- `unitLikeLoopH`: the η nesting on its own fuel; it passes itself as the field test. -/
theorem kExtKeep_unitLikeLoopH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) :
    ∀ (fuel d : Nat) (T : Handle), KExtKeep (unitLikeLoopH fe eager K fuel d T) := by
  intro fuel
  induction fuel with
  | zero => intro d T; unfold unitLikeLoopH; exact kExtKeep_pure _
  | succ fuel ih =>
    intro d T
    unfold unitLikeLoopH
    refine kExtKeep_bind (hK.whnf d T) (fun w => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view w)) (fun v => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_Red_mkE _) (fun _ => ?_)
      exact kExtKeep_bind (kExtKeep_Red_inst1 _ _ _) (fun _ => ih _ _)
    · exact kExtKeep_unitLikeStructH hK fe eager (fun d x => ih d x) d w

end ConLecheX86.Prove.F11.BelowKeep.M3aShared
