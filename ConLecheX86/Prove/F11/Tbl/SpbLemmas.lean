import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.Tbl.Code
import ConLecheX86.Prove.F11.WalkArena

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Tbl
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)

namespace ConLecheX86.Prove.F11.Tbl.Spb

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`: the factors associated to the left, the frame `R`
last, then `any_frame` (no search over the positions). -/
syntax "xdropL " ident : tactic
macro_rules
  | `(tactic| xdropL $h) => `(tactic| (simp only [← sepConj_assoc] at $h:ident; exact ConLecheX86.Prove.F7.any_frame $h))

variable [XHost]

end ConLecheX86.Prove.F11.Tbl.Spb
