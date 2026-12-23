import ConLecheX86.Prove.F0.StateBlock
import ConLecheX86.F2.Model.Layout

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at' cellsAt cellsAt_append cellsAt_perm words64_cells words64_zero)

namespace ConLecheX86.F2.Prove.F0.Layout

theorem state_block_cells_of_perm (W : BitVec 64) (a b c : List Nat)
    (h : (a ++ (b ++ c)).Perm ((List.range 512).map (8 * ·))) :
    pointsToBytes (at' W W_S) (List.replicate S_SIZE 0) =
      cellsAt (at' W W_S) (a.map (·, 0#64)) ∗ cellsAt (at' W W_S) (b.map (·, 0#64)) ∗
        cellsAt (at' W W_S) (c.map (·, 0#64)) := by
  rw [← cellsAt_append, ← cellsAt_append, ← List.map_append, ← List.map_append,
    cellsAt_perm _ (h.map _), List.range_eq_range', ← words64_cells, Nat.mul_zero, BitVec.add_zero,
    words64_zero]
  rfl

end ConLecheX86.F2.Prove.F0.Layout
