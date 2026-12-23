import ConLecheX86.Prove.F0.LayoutCells

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout

namespace ConLecheX86.Prove.F0.Layout

set_option maxRecDepth 100000 in
/-- The three offset lists together are every multiple of 8 below `S_SIZE`, each once. -/
theorem stateOffs_perm : (clOffs ++ (offs ++ zeroOffs)).Perm ((List.range 512).map (8 * ·)) := by
  decide

/-- Zero 64-bit words at `S + 8k`, `S + 8(k+1)`, ... are the zero cells at those offsets. -/
theorem words64_cells (S : BitVec 64) (k n : Nat) :
    ((S + BitVec.ofNat 64 (8 * k)) ↦₆₄* List.replicate n (0 : BitVec 64)) =
      cellsAt S (((List.range' k n).map (8 * ·)).map (·, 0#64)) := by
  induction n generalizing k with
  | zero => rw [List.replicate_zero, List.range'_zero, List.map_nil, List.map_nil, cellsAt, pointsToWords64_nil]
  | succ n ih =>
    rw [List.replicate_succ, pointsToWords64_cons, List.range'_succ, List.map_cons, List.map_cons, cellsAt,
      BitVec.add_assoc, BitVec.ofNat_add_ofNat, ← Nat.mul_succ, ih]
    rfl

/-- **The state block**: its `S_SIZE` zero bytes are the zero words at `clOffs`, `offs` and `zeroOffs`. -/
theorem state_block_cells (W : BitVec 64) :
    pointsToBytes (at' W W_S) (List.replicate S_SIZE 0) =
      cellsAt (at' W W_S) (clOffs.map (·, 0#64)) ∗ cellsAt (at' W W_S) (offs.map (·, 0#64)) ∗
        cellsAt (at' W W_S) (zeroOffs.map (·, 0#64)) := by
  rw [← cellsAt_append, ← cellsAt_append, ← List.map_append, ← List.map_append,
    cellsAt_perm _ (stateOffs_perm.map _), List.range_eq_range', ← words64_cells, Nat.mul_zero, BitVec.add_zero,
    words64_zero]
  rfl

end ConLecheX86.Prove.F0.Layout
