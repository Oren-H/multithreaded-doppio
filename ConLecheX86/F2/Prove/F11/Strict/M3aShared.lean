import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.Prove.F11.Strict.Record
import ConLecheX86.F2.Prove.F11.Strict.Walks
import ConLecheX86.F2.Prove.F11.Strict.M3a

set_option autoImplicit false

open ConLecheX86.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict.Knot ConLecheX86.F2.Prove.F11.Strict.Walks
open ConLecheX86.Prove.F11.EnvKeepRead (DeclFlags)
open ConLecheX86.Prove.F11.OpenRun (bind_run)
open ConLecheX86.F2.Prove.F11.EnvKeepRead (intern_flags2 internC2_declFlags)
open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.F2.Prove.F11.Strict.M3c
open ConLecheX86.F2.Prove.F11.Strict.Infer
open ConLecheX86.F2.Prove.F11.Strict.M3a

namespace ConLecheX86.F2.Prove.F11.Strict.M3aShared

variable {dd : Nat}

theorem st_Red_instLPH (ks us : List Handle) (e : Handle) :
    St dd (Red.instLPHF2 ks us e) := by
  unfold Red.instLPHF2
  exact st_runW (fun _ _ _ hr => DeclFlags.ctx (instLPW_ext hr))

theorem st_Red_substLH (ks us : List Handle) (u : Handle) :
    St dd (Red.substLHF2 ks us u) := by
  unfold Red.substLHF2
  exact st_runW (fun st a st' hr => DeclFlags.ctx (substLW_ext hr))

theorem st_Red_substLsH (ks us ls : List Handle) :
    St dd (Red.substLsHF2 ks us ls) := by
  unfold Red.substLsHF2
  exact st_runW (fun st a st' hr => DeclFlags.ctx (substLsW_ext hr))

theorem st_Red_instSpineH (args : List Handle) (t : Nat) (e : Handle) :
    St dd (Red.instSpineHF2 args t e) := by
  unfold Red.instSpineHF2
  exact st_runW (fun _ _ _ hr => DeclFlags.ctx (instSpineW_decl hr))

theorem st_Red_piResidualH (e : Handle) (args : List Handle) :
    St dd (Red.piResidualHF2 e args) := by
  unfold Red.piResidualHF2
  exact st_runW (fun _ _ _ hr => DeclFlags.ctx (piResidualW_decl hr))

theorem st_Red_zeroL : St dd Red.zeroLF2 := by
  unfold Red.zeroLF2
  exact st_runW (fun _ _ _ hr => DeclFlags.ctx (intern_flags2 hr))

theorem st_proofIrrelH {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool) (d : Nat)
    (a b : Handle) : St d (proofIrrelHF2 fe eager K d a b) := by
  unfold proofIrrelHF2
  refine st_bind (hK.inferIO d a) (fun ta => ?_)
  refine st_bind (hK.inferIO d ta) (fun tta => ?_)
  refine st_bind (hK.whnf d tta) (fun wtta => ?_)
  refine st_bind (rd_Red_view wtta) (fun v => ?_)
  split
  · refine st_bind st_Red_zeroL (fun z => ?_)
    refine st_bind (st_isEquivLH _ _) (fun e1 => ?_)
    refine st_bind (st_Red_fueled _) (fun okA => ?_)
    refine st_bind (hK.inferIO d b) (fun tb => ?_)
    refine st_bind (hK.inferIO d tb) (fun ttb => ?_)
    refine st_bind (hK.whnf d ttb) (fun wttb => ?_)
    refine st_bind (rd_Red_view wttb) (fun v2 => ?_)
    split
    · refine st_bind st_Red_zeroL (fun z2 => ?_)
      refine st_bind (st_isEquivLH _ _) (fun e2 => ?_)
      exact st_bind (st_Red_fueled _) (fun _ => st_pure _)
    · exact st_pure _
  · exact st_pure _

theorem st_isPropTypeH {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool) (d : Nat)
    (T : Handle) : St d (isPropTypeHF2 fe eager K d T) := by
  unfold isPropTypeHF2
  refine st_bind (hK.inferIO d T) (fun tt => ?_)
  refine st_bind (hK.whnf d tt) (fun w => ?_)
  refine st_bind (rd_Red_view w) (fun v => ?_)
  split
  · refine st_bind st_Red_zeroL (fun z => ?_)
    exact st_bind (st_isEquivLH _ _) (fun _ => st_Red_fueled _)
  · exact st_pure _

theorem st_unitLikeShapeH (fe : EnvV) (w : Handle) :
    St dd (unitLikeShapeHF2 fe w) := by
  unfold unitLikeShapeHF2
  refine st_bind (rd_Red_appFn w) (fun hd => ?_)
  refine st_bind (rd_Red_view hd) (fun hv => ?_)
  split
  · refine st_bind (rd_Red_findC fe _) (fun ciF2 => ?_)
    split
    · refine st_bind (rd_Red_lsLen _) (fun nus => ?_)
      split
      · refine st_bind (rd_Red_findTable fe _) (fun tb => ?_)
        split
        · refine st_bind (rd_Red_appArgs w) (fun as => ?_)
          split
          · refine st_bind (rd_Red_findC fe _) (fun ci2 => ?_)
            split
            · refine st_bind (rd_Red_lsView _) (fun usL => ?_)
              refine st_bind (st_Red_instLPH _ _ _) (fun ty => ?_)
              refine st_get_bind (fun _ => rfl) (fun _ => ?_)
              split
              · exact st_bind (st_Red_instRev _ _ _) (fun _ => st_pure _)
              · exact st_pure _
            · exact st_pure _
          · exact st_pure _
        · exact st_pure _
      · exact st_pure _
    · exact st_pure _
  · exact st_pure _

theorem st_unitLikeFieldsH {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool)
    {ul : Nat → Handle → RM Bool} (hul : ∀ d x, St d (ul d x)) :
    ∀ (n d : Nat) (t : Handle), St d (unitLikeFieldsHF2 fe eager K ul n d t) := by
  intro n
  induction n with
  | zero => intro d t; rw [unitLikeFieldsHF2]; exact st_pure _
  | succ n ih =>
    intro d t
    rw [unitLikeFieldsHF2]
    refine st_bind (rd_Red_view t) (fun v => ?_)
    split
    · refine st_bind (st_isPropTypeH hK fe eager d _) (fun p => ?_)
      split
      · refine Knot.st_withOpen (fun _ => ?_)
        exact st_bind (st_Red_inst1 _ _ _) (fun _ => ih _ _)
      · refine st_bind (hul d _) (fun q => ?_)
        split
        · refine Knot.st_withOpen (fun _ => ?_)
          exact st_bind (st_Red_inst1 _ _ _) (fun _ => ih _ _)
        · exact st_pure _
    · exact st_pure _

theorem st_unitLikeStructH {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool)
    {ul : Nat → Handle → RM Bool} (hul : ∀ d x, St d (ul d x)) (d : Nat) (w : Handle) :
    St d (unitLikeStructHF2 fe eager K ul d w) := by
  unfold unitLikeStructHF2
  refine st_bind (st_unitLikeShapeH fe w) (fun o => ?_)
  split
  · exact st_unitLikeFieldsH hK fe eager hul _ _ _
  · exact st_pure _

theorem st_unitKeptH (fe : EnvV) (eager : Bool) {go : Nat → Handle → RM Bool} (hgo : ∀ d x, St d (go d x)) (d : Nat) (T : Handle) :
    St d (unitKeptH fe eager go d T) := by
  unfold unitKeptH
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  split
  · exact st_pure _
  · exact st_bind (hgo d T) (fun r => st_bind (st_putBM fe eager T T r) (fun _ => st_pure _))

theorem st_unitLikeGoH {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool) :
    ∀ (fuel d : Nat) (T : Handle), St d (unitLikeGoHF2 fe eager K fuel d T) := by
  intro fuel
  induction fuel with
  | zero => intro d T; rw [unitLikeGoHF2]; exact st_throw _
  | succ fuel ih =>
    intro d T
    rw [unitLikeGoHF2]
    refine st_bind (hK.whnf d T) (fun w => ?_)
    refine st_bind (rd_Red_view w) (fun v => ?_)
    split
    · refine Knot.st_withOpen (fun _ => ?_)
      exact st_bind (st_Red_inst1 _ _ _) (fun _ => ih _ _)
    · exact st_unitLikeStructH hK fe eager (st_unitKeptH fe eager ih) d w

theorem st_unitLikeLoopH {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool) (fuel d : Nat) (T : Handle) :
    St d (unitLikeLoopHF2 fe eager K fuel d T) := by
  unfold unitLikeLoopHF2
  exact st_unitKeptH fe eager (st_unitLikeGoH hK fe eager fuel) d T

end ConLecheX86.F2.Prove.F11.Strict.M3aShared
