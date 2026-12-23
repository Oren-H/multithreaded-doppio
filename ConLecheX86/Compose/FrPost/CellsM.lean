import ConLecheX86.Compose.FrPost.Cells
import ConLecheX86.Compose.FrPost.FrameM
import ConLecheX86.Compose.OuterF11M
import ConLecheX86.Prove.F0.LayoutMap

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at' words64_zero at'_add)
open ConLecheX86.Prove.Env (EnvImg)
open ConLecheX86.Prove.F11 (IbRoomOK)
open ConLecheX86.Prove.F0.LayoutMap (LMap full full_is)

namespace ConLecheX86.Compose.FrPost.CellsM

open ConLecheX86.Compose.FrPost

/-! ## The map's facts the two parts read -/

/-! ## F11's room at the entry, over the map -/

/-- **F11's room at the entry, over the map** (`FrPost.ibEntry` with `M.ib`, `M.cIb` for `W_IB`, `C_IB`): base
and top at `W' + M.ib`, the limit `M.cIb` above. -/
def ibEntryM (M : LMap) (W : BitVec 64) : ConLecheX86.Compose.OuterF11.IbG :=
  ⟨at' W M.ib, at' W M.ib, at' W (M.ib + M.cIb)⟩

/-! ## ENV's cells at the entry, over the map -/

end ConLecheX86.Compose.FrPost.CellsM
