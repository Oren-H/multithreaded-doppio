import ConLecheX86.Prove.F11.Tier
import ConLecheX86Text.F11Class1
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F11.DgenSpec
import ConLecheX86.Prove.F11.G4.P2Spec
import ConLecheX86.M3b.Runs
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86Text.F11G4_1

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Dgen.RAgf

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

variable (T : TierI)

variable [XHost]

end ConLecheX86.Prove.F11.Dgen.RAgf

namespace ConLecheX86.Prove.F11.Dgen.RAgf
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

/-! ## Helpers: the memory of a cut, opened -/

variable [XHost]

variable (T : TierI)

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`, `R` a variable: the chain re-associated to the left, so
that `R` is its last part, then `F7.any_frame` (no search: a failed `exact` on these terms is costly). -/
syntax "xdropA " ident : tactic
macro_rules
  | `(tactic| xdropA $h:ident) =>
    `(tactic| (simp only [← sepConj_assoc] at $h:ident; exact ConLecheX86.Prove.F7.any_frame $h))

end ConLecheX86.Prove.F11.Dgen.RAgf
