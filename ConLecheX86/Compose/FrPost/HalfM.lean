import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.FrPost.Half
import ConLecheX86.Compose.Bridge.FrPreSplitM
import ConLecheX86.Prove.View.EntryCellsM
import ConLecheX86.Prove.F0.LayoutFactsM
import ConLecheX86.Compose.OuterF11
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F9.IfaceWholeM
import ConLecheX86.Compose.Bridge.FrontT
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.Compose.FrPost.PostJ
import ConLecheX86.Compose.OuterCap
import ConLecheX86.Prove.PinsC16.Compose.FrPost.PinsCells
import ConLecheX86.Prove.F1.PgViewC
import ConLecheX86.Compose.FrPost.PinsCellsC16M

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at')
open ConLecheX86.Prove.F0.LayoutMap (LMap full small full_is)
open ConLecheX86.Prove.F0.LayoutM (lgSideM)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3)
open ConLecheX86.Prove.View.EntryCellsM (keptEntry)
open ConLecheX86.Model (Store)
open ConLecheX86.Model.Pins (pnInit pinsOfBuf)
open ConLecheX86.Prove.Store (StoreImg StoreTImg StoreCells)
open ConLecheX86.Prove.F9.IfaceWhole (St DG topW EnvCellsR)

namespace ConLecheX86.Compose.FrPostM

variable [XHost]

/-! ## Part 2: the kept group of the split is the view's kept cells, over the map -/

def keptEntryExtraM (M : LMap) (S : BitVec 64) (l : ConLecheX86.Prove.Kept.LImg)
    (li : ConLecheX86.Prove.F5.Read.LbvImg) : SepProp :=
  (ConLecheX86.Prove.Kept.LCells S l ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 1)) ∗
    ((S + 532#64) ↦₃₂ (0#32 : BitVec 32)) ∗
    ((S + 2152#64) ↦₆₄ BitVec.ofNat 64 M.cXrec) ∗ li.cells S

/-! ## Part 3: the composed outer and the entry ghost, over the map -/

/-! ## Part 4: the entry's kept logs, and the view at the entry ghost, over the map -/

omit [XHost] in
theorem perm_viewC (E1 E2 K I P C D St T Hs L Fu Tw O1 O2 O3 : SepProp) :
    ((E1 ∗ E2) ∗ K ∗ I ∗ P ∗ C ∗ D ∗ St ∗ T ∗ Hs ∗ L ∗ Fu ∗ Tw ∗ O1 ∗ O2 ∗ O3) =
      ((D ∗ E1 ∗ St ∗ T ∗ E2 ∗ Hs ∗ K ∗ (L ∗ Fu ∗ Tw) ∗ ((P ∗ I) ∗ C)) ∗ O1 ∗ O2 ∗ O3) := by
  ac_rfl

end ConLecheX86.Compose.FrPostM
