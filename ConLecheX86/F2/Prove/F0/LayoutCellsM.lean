import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.Prove.F0.LayoutCells

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at' nb hotLimit cellsAt Fits zeroAreas zeroAreas_append words32_zero words64_zero carve)
open ConLecheX86.F2.Prove.F0.LayoutM (lgT2M lgT1M)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM lgGenM)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.F2.Prove.F0.LayoutCapM
open ConLecheX86.F2.Prove.F0.LayoutJoinM
open ConLecheX86.F2.Prove.F0.TappLimit (tappLimit)

namespace ConLecheX86.F2.Prove.F0.LayoutCellsM

/-- Zero 32-bit words, by the heap's own name, are zero bytes. -/
theorem words32H_zero (a : BitVec 64) (n : Nat) :
    X86WP.Heap.pointsToWords32 a (List.replicate n 0#32) = zeroAreas a [(0, 4 * n)] := by
  have e : ∀ (vs : List (BitVec 32)) (a : BitVec 64),
      X86WP.Heap.pointsToWords32 a vs = ConLecheX86.Prove.Store.pointsToWords32 a vs := by
    intro vs
    induction vs with
    | nil => intro a; rfl
    | cons v vs ih =>
      intro a; rw [X86WP.Heap.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_cons, ih]
  rw [e]
  simp only [zeroAreas, sepConj_emp, at', BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  exact words32_zero a n

end ConLecheX86.F2.Prove.F0.LayoutCellsM
