import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutSpec

open Kraken.X64

open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F0.Layout (at')

namespace ConLecheX86.Hand.Prove.F0.LxLayout

/-- The state word that holds the address of the level memo's entry 0. -/
def S_LX_BASE : Nat := 3632

/-- The level memo's place past `W'` (288 MiB), in both maps. -/
def W_LX : Nat := 301989888

/-- The level memo's 64-bit word that `entry_layout` writes: `S_LX_BASE := W' + W_LX`. -/
def lxWordsM (M : LMap) (W : BitVec 64) (inl : Nat) : List (Nat × BitVec 64) := [(S_LX_BASE, at' W W_LX)]

/-- Its offset. -/
def lxOffs : List Nat := [S_LX_BASE]

end ConLecheX86.Hand.Prove.F0.LxLayout
