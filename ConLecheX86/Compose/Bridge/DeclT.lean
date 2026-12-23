import ConLecheX86.Compose.Bridge.FreshT
import ConLecheX86.Prove.Pins.MkWhole

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.Compose.Bridge

/-- **`V` with the names' declaration words**: the same image type, cells and access facts. -/
def dwT (V : Tables) : Tables where
  Img := V.Img
  cells := V.cells
  ok st img vi := V.ok st img vi ∧ DeclWordOK st img.ws
  acc := V.acc
  noro := V.noro

variable [XHost]

end ConLecheX86.Compose.Bridge
