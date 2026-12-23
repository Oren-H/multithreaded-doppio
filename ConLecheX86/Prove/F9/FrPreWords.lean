import ConLecheX86.Prove.F0.LayoutCells

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout

namespace ConLecheX86.Prove.F9.FrPreWords

/-- The five single words of `frMainC.pre`, in the order it writes them. -/
def Words (S i0 pa pl c0 d0 : BitVec 64) : SepProp :=
  ((S + 1104#64) ↦₆₄ i0) ∗ ((S + 1416#64) ↦₆₄ pa) ∗ ((S + 1424#64) ↦₆₄ pl) ∗
    ((S + 848#64) ↦₆₄ c0) ∗ ((S + 856#64) ↦₆₄ d0)

end ConLecheX86.Prove.F9.FrPreWords
