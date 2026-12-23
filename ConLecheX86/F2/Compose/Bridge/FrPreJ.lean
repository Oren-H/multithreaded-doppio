import ConLecheX86.Compose.Bridge.FrPreJ
import ConLecheX86.F2.Prove.F0.LayoutMap

open Kraken.X64

open ConLecheX86.Prove.F10.Prep (OrderImg)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Bridge.FrPreJ

def orderGhostJ (M : LMap) (W : BitVec 64) : OrderImg where
  ob := W + BitVec.ofNat 64 M.order
  m := 0
  cells := List.replicate M.cDecl (0 : BitVec 32)

end ConLecheX86.F2.Compose.Bridge.FrPreJ
