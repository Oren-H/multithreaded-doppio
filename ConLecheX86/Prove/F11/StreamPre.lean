import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F11.StreamRulesCheckCode
import ConLecheX86.Prove.F7.KFacts
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.StreamPre

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-! ## The model's runs -/

/-! ## Small tools -/

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`: every part before `R` dropped into `anyHeap`. -/
syntax "xdrop " term : tactic
macro_rules
  | `(tactic| xdrop $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | with_reducible exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

/-! ## `ib_stream_pre` -/

section Pre

variable [XHost] (T : TierI)

end Pre

/-! ## `ib_rule_agree` -/

section Agree

variable [XHost] (T : TierI)

end Agree

end ConLecheX86.Prove.F11.StreamPre
