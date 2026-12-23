import ConLecheX86.Prove.F11.KnotKeepM3a

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.KnotKeepM3c
open ConLecheX86.Prove.F11.KnotKeepInfer
open ConLecheX86.Prove.F11.KnotKeepM3a

namespace ConLecheX86.Prove.F11.KnotKeepM3aShared

/-- `Red.instLPH`: the level-parameter instantiation. -/
theorem kDeclKeep_Red_instLPH (ks us : List Handle) (e : Handle) :
    KDeclKeep (Red.instLPH ks us e) := by
  unfold Red.instLPH
  exact kDeclKeep_runW (fun _ _ _ hr => DeclKeepA.instLPW_keepsDecl hr)

/-- `Red.substLH`: one level substituted. -/
theorem kDeclKeep_Red_substLH (ks us : List Handle) (u : Handle) :
    KDeclKeep (Red.substLH ks us u) := by
  unfold Red.substLH
  exact kDeclKeep_runW (fun st a st' hr =>
    DeclKeepA.substLW_keepsDecl ks us u st a st' (DeclKeepA.flags st) hr rfl)

/-- `Red.substLsH`: a list of levels substituted. -/
theorem kDeclKeep_Red_substLsH (ks us ls : List Handle) :
    KDeclKeep (Red.substLsH ks us ls) := by
  unfold Red.substLsH
  exact kDeclKeep_runW (fun st a st' hr =>
    DeclKeepA.substLsW_keepsDecl ks us ls st a st' (DeclKeepA.flags st) hr rfl)

/-- `Red.instSpineH`: the spine instantiation (part one's `instSpineW_decl`). -/
theorem kDeclKeep_Red_instSpineH (args : List Handle) (t : Nat) (e : Handle) :
    KDeclKeep (Red.instSpineH args t e) := by
  unfold Red.instSpineH
  exact kDeclKeep_runW (fun _ _ _ hr => instSpineW_decl hr)

/-- `Red.piResidualH`: the ∀ residual along a spine (part one's `piResidualW_decl`). -/
theorem kDeclKeep_Red_piResidualH (e : Handle) (args : List Handle) :
    KDeclKeep (Red.piResidualH e args) := by
  unfold Red.piResidualH
  exact kDeclKeep_runW (fun _ _ _ hr => piResidualW_decl hr)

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

theorem kDeclKeep_Red_fueled (o : Option Bool) : KDeclKeep (Red.fueled o) :=
  kDeclKeep_of_stateSame (kStateSame_Red_fueled o)

/-- `Red.zeroL`: the level `zero`, interned. -/
theorem kDeclKeep_Red_zeroL : KDeclKeep Red.zeroL := by
  unfold Red.zeroL
  exact kDeclKeep_runW (fun _ _ _ hr => intern_flags hr)

/-- `defEqListH`: `defeq` pairwise, left to right. -/
theorem kDeclKeep_defEqListH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (d : Nat) :
    ∀ (as bs : List Handle), KDeclKeep (defEqListH fe eager K d as bs) := by
  intro as
  induction as with
  | nil =>
    intro bs
    cases bs with
    | nil => unfold defEqListH; exact kDeclKeep_pure _
    | cons b bs => unfold defEqListH; exact kDeclKeep_pure _
  | cons a as ih =>
    intro bs
    cases bs with
    | nil => unfold defEqListH; exact kDeclKeep_pure _
    | cons b bs =>
      unfold defEqListH
      refine kDeclKeep_bind (hK.defeq d a b) (fun ok => ?_)
      split
      · exact ih bs
      · exact kDeclKeep_pure _

/-- `proofIrrelH`: both sides' io types head-normalized to a sort equivalent to `Prop`. -/
theorem kDeclKeep_proofIrrelH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (d : Nat)
    (a b : Handle) : KDeclKeep (proofIrrelH fe eager K d a b) := by
  unfold proofIrrelH
  refine kDeclKeep_bind (hK.inferIO d a) (fun ta => ?_)
  refine kDeclKeep_bind (hK.inferIO d ta) (fun tta => ?_)
  refine kDeclKeep_bind (hK.whnf d tta) (fun wtta => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view wtta)) (fun v => ?_)
  split
  · refine kDeclKeep_bind kDeclKeep_Red_zeroL (fun z => ?_)
    refine kDeclKeep_bind (kDeclKeep_isEquivLH _ _) (fun e1 => ?_)
    refine kDeclKeep_bind (kDeclKeep_Red_fueled _) (fun okA => ?_)
    refine kDeclKeep_bind (hK.inferIO d b) (fun tb => ?_)
    refine kDeclKeep_bind (hK.inferIO d tb) (fun ttb => ?_)
    refine kDeclKeep_bind (hK.whnf d ttb) (fun wttb => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view wttb)) (fun v2 => ?_)
    split
    · refine kDeclKeep_bind kDeclKeep_Red_zeroL (fun z2 => ?_)
      refine kDeclKeep_bind (kDeclKeep_isEquivLH _ _) (fun e2 => ?_)
      exact kDeclKeep_bind (kDeclKeep_Red_fueled _) (fun _ => kDeclKeep_pure _)
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

/-- `isPropTypeH`: `T`'s io type head-normalizes to a sort equivalent to `Prop`. -/
theorem kDeclKeep_isPropTypeH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (d : Nat)
    (T : Handle) : KDeclKeep (isPropTypeH fe eager K d T) := by
  unfold isPropTypeH
  refine kDeclKeep_bind (hK.inferIO d T) (fun tt => ?_)
  refine kDeclKeep_bind (hK.whnf d tt) (fun w => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view w)) (fun v => ?_)
  split
  · refine kDeclKeep_bind kDeclKeep_Red_zeroL (fun z => ?_)
    exact kDeclKeep_bind (kDeclKeep_isEquivLH _ _) (fun _ => kDeclKeep_Red_fueled _)
  · exact kDeclKeep_pure _

/-- `unitLikeShapeH`: the η family's constructor telescope at the instance's levels. -/
theorem kDeclKeep_unitLikeShapeH (fe : EnvV) (w : Handle) :
    KDeclKeep (unitLikeShapeH fe w) := by
  unfold unitLikeShapeH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appFn w)) (fun hd => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view hd)) (fun hv => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_findC fe _)) (fun ci => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_lsLen _)) (fun nus => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_findTable fe _)) (fun tb => ?_)
        split
        · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appArgs w)) (fun as => ?_)
          split
          · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_findC fe _)) (fun ci2 => ?_)
            split
            · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_lsView _)) (fun usL => ?_)
              refine kDeclKeep_bind (kDeclKeep_Red_instLPH _ _ _) (fun ty => ?_)
              refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => ?_)
              split
              · exact kDeclKeep_bind (kDeclKeep_Red_instRev _ _ _) (fun _ => kDeclKeep_pure _)
              · exact kDeclKeep_pure _
            · exact kDeclKeep_pure _
          · exact kDeclKeep_pure _
        · exact kDeclKeep_pure _
      · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

/-- `unitLikeFieldsH`: each field binder a proposition or unit-like, with the field test given. -/
theorem kDeclKeep_unitLikeFieldsH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool)
    {ul : Nat → Handle → RM Bool} (hul : ∀ d x, KDeclKeep (ul d x)) :
    ∀ (n d : Nat) (t : Handle), KDeclKeep (unitLikeFieldsH fe eager K ul n d t) := by
  intro n
  induction n with
  | zero => intro d t; unfold unitLikeFieldsH; exact kDeclKeep_pure _
  | succ n ih =>
    intro d t
    unfold unitLikeFieldsH
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view t)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_isPropTypeH hK fe eager d _) (fun p => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_Red_mkE _) (fun _ => ?_)
        exact kDeclKeep_bind (kDeclKeep_Red_inst1 _ _ _) (fun _ => ih _ _)
      · refine kDeclKeep_bind (hul d _) (fun q => ?_)
        split
        · refine kDeclKeep_bind (kDeclKeep_Red_mkE _) (fun _ => ?_)
          exact kDeclKeep_bind (kDeclKeep_Red_inst1 _ _ _) (fun _ => ih _ _)
        · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _

/-- `unitLikeStructH`: the shape, then the field loop. -/
theorem kDeclKeep_unitLikeStructH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool)
    {ul : Nat → Handle → RM Bool} (hul : ∀ d x, KDeclKeep (ul d x)) (d : Nat) (w : Handle) :
    KDeclKeep (unitLikeStructH fe eager K ul d w) := by
  unfold unitLikeStructH
  refine kDeclKeep_bind (kDeclKeep_unitLikeShapeH fe w) (fun o => ?_)
  split
  · exact kDeclKeep_unitLikeFieldsH hK fe eager hul _ _ _
  · exact kDeclKeep_pure _

/-- `unitLikeLoopH`: the η nesting on its own fuel; it passes itself as the field test. -/
theorem kDeclKeep_unitLikeLoopH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) :
    ∀ (fuel d : Nat) (T : Handle), KDeclKeep (unitLikeLoopH fe eager K fuel d T) := by
  intro fuel
  induction fuel with
  | zero => intro d T; unfold unitLikeLoopH; exact kDeclKeep_pure _
  | succ fuel ih =>
    intro d T
    unfold unitLikeLoopH
    refine kDeclKeep_bind (hK.whnf d T) (fun w => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view w)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_Red_mkE _) (fun _ => ?_)
      exact kDeclKeep_bind (kDeclKeep_Red_inst1 _ _ _) (fun _ => ih _ _)
    · exact kDeclKeep_unitLikeStructH hK fe eager (fun d x => ih d x) d w

end ConLecheX86.Prove.F11.KnotKeepM3aShared
