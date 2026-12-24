import ConLecheX86.Prove.F9.IfaceWhole
import ConLecheX86.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.Prove.PinsC16.ReadSpec
import ConLecheX86.Prove.PinsC16.Spec
import ConLecheX86.Compose.Outer

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F9.IfaceWhole (St Outer)

namespace ConLecheX86.Compose.OuterAll.C16

variable [XHost]

/-- **The product of two parts**: the pair of ghosts, the cells side by side, both parts kept. -/
def prod (A B : Outer) : Outer where
  O := A.O × B.O
  cells S B' σ o := A.cells S B' σ o.1 ∗ B.cells S B' σ o.2
  grows σ o σ' o' := A.grows σ o.1 σ' o'.1 ∧ B.grows σ o.2 σ' o'.2
  grows_refl σ o := ⟨A.grows_refl σ o.1, B.grows_refl σ o.2⟩
  grows_trans h1 h2 := ⟨A.grows_trans h1.1 h2.1, B.grows_trans h1.2 h2.2⟩

/-- **The outer areas of the checker**: the pins' part, F11's part, the front's / parser's part. -/
def theOuter (F11 Front : Outer) : Outer :=
  prod ConLecheX86.Compose.OuterPins.C16.outer (prod F11 Front)

end ConLecheX86.Compose.OuterAll.C16
