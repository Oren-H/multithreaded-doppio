import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.FrPost.Frame
import ConLecheX86.Prove.F9.ClPartsELJ

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at' nb)
open ConLecheX86.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.Prove.F0.LayoutJoinM (genCell)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)

namespace ConLecheX86.Compose.FrPost.FrameJ

/-- The memo words the frame takes: T15's mask, shift and base (`LCells`) and LBV's base (`LbvImg.cells`), all
four of `memoWordsM`. -/
def memoFrOffs : List Nat := [S_LOCAL_MASK, S_LOCAL_SHIFT, S_LOCAL_BASE, S_LBV_BASE]

def frWordOffsJ : List Nat := FrPost.frWordOffs ++ [S_XREC_LIMIT] ++ memoFrOffs

/-! ## The lists, written out -/

/-! ## The frame -/

variable [XHost]

end ConLecheX86.Compose.FrPost.FrameJ
