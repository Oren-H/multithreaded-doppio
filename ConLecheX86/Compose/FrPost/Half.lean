import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.FrPost.Cells
import ConLecheX86.Prove.View.InitEnvOK
import ConLecheX86.Prove.View.EntryInit
import ConLecheX86.Compose.FrPost.Frame
import ConLecheX86.Prove.View.EntryCells
import ConLecheX86.Prove.F9.IfaceWhole
import ConLecheX86.Compose.Outer
import ConLecheX86.Compose.OuterFront
import ConLecheX86.Prove.F10.FrMainC
import ConLecheX86.Prove.F10.BiInit.Whole
import ConLecheX86.Prove.View.EntryLogs
import ConLecheX86.Compose.Bridge.FrontT

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model.Layout
open ConLecheX86.Model.Pins
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at' lgX lgPair lgSide)
open ConLecheX86.Prove.F9.IfaceWhole (St DG VW VRW RestW topW EnvCellsR PureW)

namespace ConLecheX86.Compose.FrPost

variable [XHost]

/-! ## The frame's layout share, in the four parts' own forms -/

/-! ## The entry ghost -/

/-! ## The post's cells -/

omit [XHost] in
private theorem w32_store_heap (a : BitVec 64) (vs : List (BitVec 32)) :
    ConLecheX86.Prove.Store.pointsToWords32 a vs = X86WP.Heap.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih => simp only [X86WP.Heap.pointsToWords32, ConLecheX86.Prove.Store.pointsToWords32, ih]

omit [XHost] in
/-- The float of the three leftovers (the kept tables' `anyHeap`, area PN's two pieces, the post's rest). -/
theorem drop_three (E K A F P J C R : SepProp) :
    ((E ∗ (K ∗ A) ∗ F ∗ (P ∗ J) ∗ C) ∗ R) = ((E ∗ K ∗ F ∗ P ∗ C) ∗ (A ∗ J ∗ R)) := by
  ac_rfl

/-! ## The cells half -/

/-! ## The right side in the parts' forms -/

omit [XHost] in
/-- ORDER of the front at `g.ord`, opened (the `↦₃₂*` of `X86WP.Heap` is the store's). -/
theorem order_open (S ob : BitVec 64) (ord : List Nat) :
    ConLecheX86.Prove.F9.Decl.OrderCells S ob (ord.map (BitVec.ofNat 32)) =
      (((S + 1192#64) ↦₆₄ ob) ∗ ((S + 1200#64) ↦₆₄ BitVec.ofNat 64 ord.length) ∗
        ConLecheX86.Prove.Store.pointsToWords32 ob (ord.map (BitVec.ofNat 32))) := by
  rw [ConLecheX86.Prove.F9.Decl.OrderCells, List.length_map, w32_store_heap]

omit [XHost] in
/-- The frame's tower word is the knot's `TowerCell` at 0. -/
theorem tower_cell (S : BitVec 64) : cellsAt S [(S_EAGER, 0#64)] = ((S + 1240#64) ↦₆₄ 0#64) := by
  simp only [cellsAt, sepConj_emp]
  try rfl

end ConLecheX86.Compose.FrPost
