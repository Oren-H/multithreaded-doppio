import ConLecheX86.Prove.F7.G7aSpec
import ConLecheX86.Prove.F7.G7aCode
import AsmRead
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F7.IsPropType

/-! ## The model's runs -/

section
variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {T : Handle}
variable {σ σ1 σ2 σ3 : RState} {tt w z u : Handle}

end

/-! ## Machine facts -/

/-- A pick `P ⊢ X ∗ ?F` with an open frame, by the heap layer's pick lemmas. -/
syntax "xpickF" : tactic
macro_rules
  | `(tactic| xpickF) => `(tactic| first
      | with_reducible exact X86WP.Heap.hpick_lhere
      | with_reducible exact X86WP.Heap.hpick_rhere
      | (apply X86WP.Heap.hpick_left; xpickF)
      | (apply X86WP.Heap.hpick_right; xpickF))

/-! ## The region -/

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

end ConLecheX86.Prove.F7.IsPropType
