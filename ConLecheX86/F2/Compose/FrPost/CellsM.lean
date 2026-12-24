import ConLecheX86.Compose.FrPost.Cells
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Compose.OuterF11
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutMap

open Kraken.X64

open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.FrPost.CellsM

def ibEntryM (M : LMap) (W : BitVec 64) : ConLecheX86.Compose.OuterF11.IbG :=
  ⟨at' W M.ib, at' W M.ib, at' W (M.ib + M.cIb)⟩

end ConLecheX86.F2.Compose.FrPost.CellsM
