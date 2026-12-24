import ConLecheX86.Prove.F11.G2.Bound
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.Nest.EnvKeep
import ConLecheX86.Prove.F11.FamForm

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.G2.Bound

open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

local syntax "xdropE " term : tactic
macro_rules
  | `(tactic| xdropE $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | with_reducible exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

section ProofE

variable [XHost] (T : TierI)

end ProofE

end ConLecheX86.Prove.F11.G2.Bound
