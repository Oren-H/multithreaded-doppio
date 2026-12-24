import ConLecheX86.Prove.Walk.RangeM
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Compose.Bridge.FreshFromDef
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.Compose.Bridge

open ConLecheX86.Prove.F7 (cacheWords StoreStep)

/-- **`V` with the made nodes' cache words**: `FreshFrom st0` added to the predicate. -/
def freshT (V : Tables) (st0 : Store) : Tables where
  Img := V.Img
  cells := V.cells
  ok st img vi := V.ok st img vi ∧ FreshFrom st0 st img
  acc := V.acc
  noro := V.noro

variable [XHost]

end ConLecheX86.Compose.Bridge
