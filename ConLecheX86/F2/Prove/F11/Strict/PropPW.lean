import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.Prove.F11.Strict.Record
import ConLecheX86.F2.Prove.F11.Strict.Walks
import ConLecheX86.F2.Prove.F11.Strict.M3aShared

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

namespace ConLecheX86.F2.Prove.F11.Strict.PropPW

variable {dd : Nat}

theorem st_substAllLH : ∀ (subs : List (List H × List H)) (u : H),
    St dd (substAllLHF2 subs u) := by
  intro subs
  induction subs with
  | nil => intro u; rw [substAllLHF2]; exact st_pure _
  | cons s rest ih =>
    intro u
    rw [substAllLHF2]
    exact st_bind (st_Red_substLH _ _ _) (fun _ => ih _)

theorem st_pwOfDatumH (dt : PWDatum) : St dd (pwOfDatumHF2 dt) := by
  unfold pwOfDatumHF2
  split
  · exact st_pure _
  · refine st_bind (rd_decLH _) (fun l => ?_)
    refine st_ite ?_ (st_pure _)
    refine st_bind (st_substAllLH _ _) (fun s => ?_)
    exact st_bind (rd_decLH _) (fun _ =>
      st_pure _)

theorem st_proofPWLH (fe : EnvV) (a : H) : St dd (proofPWLHF2 fe a) := by
  unfold proofPWLHF2
  refine st_bind (rd_proofPWGoLH fe a) (fun o => ?_)
  split
  · exact st_pure _
  · exact st_bind (st_pwOfDatumH _) (fun _ => st_pure _)

theorem st_instLevelParamsH (ks : List Handle) (us e : Handle) : St dd (instLevelParamsHF2 ks us e) := by
  unfold instLevelParamsHF2
  refine st_bind (rd_Red_lsView us) (fun _ => ?_)
  exact st_runW (fun _ _ _ hr => DeclFlags.ctx (instLPW_ext hr))

end ConLecheX86.F2.Prove.F11.Strict.PropPW
