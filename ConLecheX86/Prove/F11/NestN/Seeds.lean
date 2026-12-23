import ConLecheX86.Prove.F11.NestN.Forms
import ConLecheX86Text.F11Nroot1
import ConLecheX86.Prove.F11.Nest.Keeps158
import ConLecheX86.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.RfvPolicy
import X86WP.Loop.Tactic
import X86WP.Heap.Lend

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.NestN.Seeds

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Nest (NctxFix NsCells NsAcc nsOut nsOutR roomSpan_join roomSpan_of_mem KeyRO KeyPRO
  ProgRO HolesNRO)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

/-! ## The model -/

section Model

variable (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)

variable {I mode fe ctx}

end Model

/-! ## Heap facts -/

section Heap

variable [XHost]

end Heap

/-! ## The frame -/

/-! ## The cuts -/

variable [XHost] (T : TierI)

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`. -/
syntax "sdrop " term : tactic
macro_rules
  | `(tactic| sdrop $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

/-! ## The result -/

end ConLecheX86.Prove.F11.NestN.Seeds
