import ConLecheX86.Compose.Bridge.DeclT
import ConLecheX86.Prove.Pins.ReadSpec
import ConLecheX86.Prove.F1.PaNatVal

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.Compose.Bridge

open ConLecheX86.Prove.Pins (DeclLive)

/-- **`V` with `DeclLive`**: the same image type, cells and access facts. -/
def dlT (V : Tables) : Tables where
  Img := V.Img
  cells := V.cells
  ok st img vi := V.ok st img vi ∧ DeclLive st
  acc := V.acc
  noro := V.noro

variable [XHost]

end ConLecheX86.Compose.Bridge
