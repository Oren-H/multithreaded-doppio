import ConLecheX86.Prove.F11.ExtKeep.M3aShared
import ConLecheX86.Prove.F11.ExtKeep.M3a
import ConLecheX86.F2.Prove.F11.ExtKeep.M3a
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
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep.M3c
open ConLecheX86.Prove.F11.ExtKeep.Infer
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep.Infer
open ConLecheX86.Prove.F11.ExtKeep.M3a
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep.M3a

namespace ConLecheX86.F2.Prove.F11.ExtKeep.M3aShared
open_if_ns ConLecheX86.Prove.F11.ExtKeep.M3aShared
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

/-- `Red.instLPH`: the level-parameter instantiation. -/
theorem kExtKeep_Red_instLPH (ks us : List Handle) (e : Handle) :
    KExtKeep (Red.instLPHF2 ks us e) := by
  unfold Red.instLPHF2
  exact kExtKeep_runW (fun _ _ _ hr => Levels.instLPW_ext hr)

/-- `Red.substLH`: one level substituted. -/
theorem kExtKeep_Red_substLH (ks us : List Handle) (u : Handle) :
    KExtKeep (Red.substLHF2 ks us u) := by
  unfold Red.substLHF2
  exact kExtKeep_runW (fun st a st' hr =>
    Levels.substLW_ext hr)

/-- `Red.substLsH`: a list of levels substituted. -/
theorem kExtKeep_Red_substLsH (ks us ls : List Handle) :
    KExtKeep (Red.substLsHF2 ks us ls) := by
  unfold Red.substLsHF2
  exact kExtKeep_runW (fun st a st' hr =>
    Levels.substLsW_ext hr)

/-- `Red.instSpineH`: the spine instantiation (part one's `instSpineW_decl`). -/
theorem kExtKeep_Red_instSpineH (args : List Handle) (t : Nat) (e : Handle) :
    KExtKeep (Red.instSpineHF2 args t e) := by
  unfold Red.instSpineHF2
  exact kExtKeep_runW (fun _ _ _ hr => instSpineW_decl hr)

/-- `Red.piResidualH`: the ∀ residual along a spine (part one's `piResidualW_decl`). -/
theorem kExtKeep_Red_piResidualH (e : Handle) (args : List Handle) :
    KExtKeep (Red.piResidualHF2 e args) := by
  unfold Red.piResidualHF2
  exact kExtKeep_runW (fun _ _ _ hr => piResidualW_decl hr)

/-- `Red.zeroL`: the level `zero`, interned. -/
theorem kExtKeep_Red_zeroL : KExtKeep Red.zeroLF2 := by
  unfold Red.zeroLF2
  exact kExtKeep_runW (fun _ _ _ hr => intern_extTop hr)

/-- `proofIrrelH`: both sides' io types head-normalized to a sort equivalent to `Prop`. -/
theorem kExtKeep_proofIrrelH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat)
    (a b : Handle) : KExtKeep (proofIrrelHF2 fe eager K d a b) := by
  unfold proofIrrelHF2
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
    (T : Handle) : KExtKeep (isPropTypeHF2 fe eager K d T) := by
  unfold isPropTypeHF2
  refine kExtKeep_bind (hK.inferIO d T) (fun tt => ?_)
  refine kExtKeep_bind (hK.whnf d tt) (fun w => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view w)) (fun v => ?_)
  split
  · refine kExtKeep_bind kExtKeep_Red_zeroL (fun z => ?_)
    exact kExtKeep_bind (kExtKeep_isEquivLH _ _) (fun _ => kExtKeep_Red_fueled _)
  · exact kExtKeep_pure _

/-- `unitLikeShapeH`: the η family's constructor telescope at the instance's levels. -/
theorem kExtKeep_unitLikeShapeH (fe : EnvV) (w : Handle) :
    KExtKeep (unitLikeShapeHF2 fe w) := by
  unfold unitLikeShapeHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn w)) (fun hd => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view hd)) (fun hv => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_findC fe _)) (fun ciF2 => ?_)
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
    ∀ (n d : Nat) (t : Handle), KExtKeep (unitLikeFieldsHF2 fe eager K ul n d t) := by
  intro n
  induction n with
  | zero => intro d t; rw [unitLikeFieldsHF2]; exact kExtKeep_pure _
  | succ n ih =>
    intro d t
    rw [unitLikeFieldsHF2]
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view t)) (fun v => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_isPropTypeH hK fe eager d _) (fun p => ?_)
      split
      · refine kExtKeep_withOpenF2 (fun _ => ?_)
        exact kExtKeep_bind (kExtKeep_Red_inst1 _ _ _) (fun _ => ih _ _)
      · refine kExtKeep_bind (hul d _) (fun q => ?_)
        split
        · refine kExtKeep_withOpenF2 (fun _ => ?_)
          exact kExtKeep_bind (kExtKeep_Red_inst1 _ _ _) (fun _ => ih _ _)
        · exact kExtKeep_pure _
    · exact kExtKeep_pure _

/-- `unitLikeStructH`: the shape, then the field loop. -/
theorem kExtKeep_unitLikeStructH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool)
    {ul : Nat → Handle → RM Bool} (hul : ∀ d x, KExtKeep (ul d x)) (d : Nat) (w : Handle) :
    KExtKeep (unitLikeStructHF2 fe eager K ul d w) := by
  unfold unitLikeStructHF2
  refine kExtKeep_bind (kExtKeep_unitLikeShapeH fe w) (fun o => ?_)
  split
  · exact kExtKeep_unitLikeFieldsH hK fe eager hul _ _ _
  · exact kExtKeep_pure _

/-- `unitKeptH`: the kept answer, or the test and the put. -/
theorem kExtKeep_unitKeptH (fe : EnvV) (eager : Bool) {go : Nat → Handle → RM Bool} (hgo : ∀ d x, KExtKeep (go d x)) (d : Nat) (T : Handle) :
    KExtKeep (unitKeptH fe eager go d T) := by
  unfold unitKeptH
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun s => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_bind (hgo d T) (fun r => kExtKeep_bind (kExtKeep_putBM fe eager T T r) (fun _ => kExtKeep_pure _))

/-- `unitLikeGoH`: the η nesting on its own fuel; its field test is itself behind the kept answer. -/
theorem kExtKeep_unitLikeGoH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) :
    ∀ (fuel d : Nat) (T : Handle), KExtKeep (unitLikeGoHF2 fe eager K fuel d T) := by
  intro fuel
  induction fuel with
  | zero => intro d T; rw [unitLikeGoHF2]; exact kExtKeep_throw _
  | succ fuel ih =>
    intro d T
    rw [unitLikeGoHF2]
    refine kExtKeep_bind (hK.whnf d T) (fun w => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view w)) (fun v => ?_)
    split
    · refine kExtKeep_withOpenF2 (fun _ => ?_)
      exact kExtKeep_bind (kExtKeep_Red_inst1 _ _ _) (fun _ => ih _ _)
    · exact kExtKeep_unitLikeStructH hK fe eager (kExtKeep_unitKeptH fe eager ih) d w

/-- `unitLikeLoopH`: the test behind its kept answers. -/
theorem kExtKeep_unitLikeLoopH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (fuel d : Nat) (T : Handle) :
    KExtKeep (unitLikeLoopHF2 fe eager K fuel d T) := by
  unfold unitLikeLoopHF2
  exact kExtKeep_unitKeptH fe eager (kExtKeep_unitLikeGoH hK fe eager fuel) d T

end ConLecheX86.F2.Prove.F11.ExtKeep.M3aShared
