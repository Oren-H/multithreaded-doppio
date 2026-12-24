import ConLecheX86.Prove.F0.LayoutCells

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout

namespace ConLecheX86.Prove.F0.Layout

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

end ConLecheX86.Prove.F0.Layout
