import ConLecheX86.Prove.F11.Drv.MissRecs
import ConLecheX86.Prove.F11.Drv.FreshCtorsGrown33

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ConLecheX86.Prove.F11.Drv.MissRecsGrown

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv
open ConLecheX86.Prove.F11.Drv.CheckBlock (cbPost)
open ConLecheX86.Prove.F11.Drv.FreshCtorsGrown33 (MissInX MissInX.of_missIn MissInX.bind_left
  MissInX.bind_right MissInX.bind_right_post MissInX.ite MissInX.fail)
open ConLecheX86.Prove.F11.Drv.MissRecs (cbPost_and checkBlockPass_recs missIn_checkBlockRec)

theorem cbPost_run {σ : Type} [IndCtx σ] {α : Type} (x : AM σ α) :
    cbPost x (fun a => ∃ (t t' : σ), x t = .ok (a, t')) :=
  fun s a s' h => ⟨s, s', h⟩

variable [X86WP.XHost]

end ConLecheX86.Prove.F11.Drv.MissRecsGrown
