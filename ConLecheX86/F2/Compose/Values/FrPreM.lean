import ConLecheX86.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.Prove.F10.PartOrder

open Kraken.X64

open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F10.Prep (OrderImg)

namespace ConLecheX86.F2.Compose.Values.FrPreM

def orderGhost (M : LMap) (W : BitVec 64) : OrderImg where
  ob := W + BitVec.ofNat 64 M.order
  m := 0
  cells := List.replicate M.cDecl (0 : BitVec 32)

/-- The ghost has exactly the map's capacity of cells. -/
theorem orderGhost_len (M : LMap) (W : BitVec 64) : (orderGhost M W).cells.length = M.cDecl :=
  List.length_replicate ..

end ConLecheX86.F2.Compose.Values.FrPreM
