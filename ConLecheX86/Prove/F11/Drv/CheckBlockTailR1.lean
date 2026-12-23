import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.F11.Drv.TailModel
import ConLecheX86.Prove.F11.Drv.PassRecG
import ConLecheX86.Prove.F11.Drv.ConsRecsBare
import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86Text.F11G2_1
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F7.KFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.CheckBlockTail

open ConLecheX86.Prove.F11.Drv
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F11.Drv.ConsRecsBare (ro_eq roAcc_rd split8 frame5)

local syntax "xdropB " term : tactic
macro_rules
  | `(tactic| xdropB $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

section Proof

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = indCtxK K I.checkConstantVal false)
  (hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x))

end Proof

end ConLecheX86.Prove.F11.Drv.CheckBlockTail
