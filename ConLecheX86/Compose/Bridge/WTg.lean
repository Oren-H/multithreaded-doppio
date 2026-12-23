import ConLecheX86.Compose.Bridge.B11Makers
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Compose.Bridge.FreshT

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.View

namespace ConLecheX86.Compose.Bridge

variable [XHost]

/-- **`storeT` with the geometry of `i0`** in its predicate. -/
def wTg (i0 : StoreTImg) : Tables where
  Img := StoreTImg
  cells := storeT.cells
  ok st img i := storeT.ok st img i ∧ wTGeom i0 i
  acc := storeT.acc
  noro := storeT.noro

end ConLecheX86.Compose.Bridge
