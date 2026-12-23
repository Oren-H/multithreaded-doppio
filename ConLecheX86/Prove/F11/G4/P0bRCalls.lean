import ConLecheX86.Prove.F11.G4.P0bCLFacts
import ConLecheX86.Prove.F11.G4.P0bRofLend
import ConLecheX86.Prove.Store.WordsSub

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P0bRCalls

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P0b ConLecheX86.Prove.F11.G4.P0bCuts
open ConLecheX86.Prove.F11.G4.P0bCode (code code_eq_text)

set_option linter.unusedSectionVars false

/-! ## The model -/

section Model

variable (T : TierI)

end Model

/-! ## The heap -/

section Heap

variable [XHost]

/-! ### Reads of a word list after stores (the frame's locals) -/

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))` (StreamPre's `xdrop`). -/
syntax "xdropC " term : tactic
macro_rules
  | `(tactic| xdropC $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

/-! ### A pure fact taken out of a separating conjunction, at any place (`xpd`) -/

theorem pd_here {φ : Prop} {Q : SepProp} : (⌜φ⌝ ∗ Q) ⊢ ⌜φ⌝ ∗ Q := entails_refl _

theorem pd_self {φ : Prop} : ⌜φ⌝ ⊢ ⌜φ⌝ ∗ emp := by rw [sepConj_emp]; exact entails_refl _

theorem pd_l {φ : Prop} {P P' Q : SepProp} (h : P ⊢ ⌜φ⌝ ∗ P') : (P ∗ Q) ⊢ ⌜φ⌝ ∗ (P' ∗ Q) := by
  rw [← sepConj_assoc]; exact sepConj_mono_left h

theorem pd_r {φ : Prop} {P Q Q' : SepProp} (h : Q ⊢ ⌜φ⌝ ∗ Q') : (P ∗ Q) ⊢ ⌜φ⌝ ∗ (P ∗ Q') := by
  rw [← sepConj_pure_left_comm]; exact sepConj_mono_right h

/-- `P ⊢ ⌜φ⌝ ∗ ?P'`: the first pure fact of `P` (left to right), `?P'` the rest. -/
syntax "xpd" : tactic
macro_rules
  | `(tactic| xpd) => `(tactic| first | exact pd_here | exact pd_self | (apply pd_l; xpd) |
      (apply pd_r; xpd))

end Heap

end ConLecheX86.Prove.F11.G4.P0bRCalls
