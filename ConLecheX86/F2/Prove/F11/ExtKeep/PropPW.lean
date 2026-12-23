import ConLecheX86.Prove.F11.ExtKeep.PropPW
import ConLecheX86.Prove.F11.ExtKeep.M3aShared
import ConLecheX86.F2.Prove.F11.ExtKeep.M3aShared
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
open ConLecheX86.Prove.F11.ExtKeep.M3aShared
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep.M3aShared

namespace ConLecheX86.F2.Prove.F11.ExtKeep.PropPW
open_if_ns ConLecheX86.Prove.F11.ExtKeep.PropPW
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

/-! ## The decoders of the cone (`get` and a match) -/

/-! ## The peeling helpers -/

/-! ## The datum of the head -/

/-! ## The class step: the only part that interns -/

theorem kExtKeep_substAllLH : ∀ (subs : List (List H × List H)) (u : H),
    KExtKeep (substAllLHF2 subs u) := by
  intro subs
  induction subs with
  | nil => intro u; rw [substAllLHF2]; exact kExtKeep_pure _
  | cons s rest ih =>
    intro u
    rw [substAllLHF2]
    exact kExtKeep_bind (kExtKeep_Red_substLH _ _ _) (fun _ => ih _)

/-- `pwOfDatumH`: the class of the datum, the substitutions run only at class 2. -/
theorem kExtKeep_pwOfDatumH (dt : PWDatum) : KExtKeep (pwOfDatumHF2 dt) := by
  unfold pwOfDatumHF2
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_decLH _)) (fun l => ?_)
    refine kExtKeep_ite ?_ (kExtKeep_pure _)
    refine kExtKeep_bind (kExtKeep_substAllLH _ _) (fun s => ?_)
    exact kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_decLH _)) (fun _ =>
      kExtKeep_pure _)

/-- **`proofPWLH` declares nothing** — the model of the text's `prop_pw`. -/
theorem kExtKeep_proofPWLH (fe : EnvV) (a : H) : KExtKeep (proofPWLHF2 fe a) := by
  unfold proofPWLHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_proofPWGoLH fe a)) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_bind (kExtKeep_pwOfDatumH _) (fun _ => kExtKeep_pure _)

theorem kExtKeep_instLevelParamsH (ks : List Handle) (us e : Handle) :
    KExtKeep (instLevelParamsHF2 ks us e) := by
  unfold instLevelParamsHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_lsView us)) (fun _ => ?_)
  exact kExtKeep_runW (fun _ _ _ hr => Levels.instLPW_ext hr)

end ConLecheX86.F2.Prove.F11.ExtKeep.PropPW
