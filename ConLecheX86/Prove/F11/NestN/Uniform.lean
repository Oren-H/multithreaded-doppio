import ConLecheX86.Prove.F11.NestN.Forms
import ConLecheX86.Prove.F11.NestN.UniformCode
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.Store.StoreLemmas
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.NestN

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Nest (NctxFix NsRO)
open ConLecheX86.Prove.F11.NestN.UniCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace Uni

/-! ## The model -/

section Model

variable (I : IndCtx RState)

variable {I}

end Model

/-! ## The views, opened -/

section Views

variable [XHost]

end Views

/-! ## The CS array at the cursor -/

section Cs

variable [XHost]

end Cs

/-! ## Small facts -/

section W

variable [XHost]

end W

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ anyHeap ∗ (A₁ ∗ (… ∗ R))`. -/
syntax "udrop " term : tactic
macro_rules
  | `(tactic| udrop $h) => `(tactic|
      (have h0 := $h
       repeat (first | exact h0 | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

/-! ## The cuts -/

variable [XHost] (T : TierI)

end Uni

section Result

variable [XHost] (T : TierI)

end Result

end ConLecheX86.Prove.F11.NestN
