import ConLecheX86.Prove.F7.IotaRecA2Model
import ConLecheX86.Prove.F7.IotaRecA2Aux
import ConLecheX86.Prove.F7.KSpine
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.ProofIrrel

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Red ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.Prove.F7.IotaRec

open ConLecheX86.Prove.F7

/-- Pick a factor out of a right-nested `∗` chain. -/
local macro "xpick" : tactic =>
  `(tactic| with_reducible repeat' (first | exact hpick_lhere | exact hpick_rhere | apply hpick_right |
      apply hpick_left))

section Pick

variable [XHost]

end Pick

section Model

end Model

section Region

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (n : Nat)
  (x : KArgs (KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)

end Region

end ConLecheX86.Prove.F7.IotaRec
