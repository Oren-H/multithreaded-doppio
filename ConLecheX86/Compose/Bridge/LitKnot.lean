import ConLecheX86.Compose.Bridge.RefineRes
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Prove.F7.LitK
import ConLecheX86.Prove.View.LitView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.Compose.Bridge.LitKnot

/-- The fourth factor of a right-nested `∗` chain to the front (three `sepConj_left_comm`, no AC search):
`keptCellsW` has `LGCells` third, so `LitCell` is fourth. -/
theorem sep_fourth_front (A B C D E : SepProp) : (A ∗ (B ∗ (C ∗ (D ∗ E)))) = (D ∗ (A ∗ (B ∗ (C ∗ E)))) := by
  rw [sepConj_left_comm C D, sepConj_left_comm B D, sepConj_left_comm A D]

/-- The store layer's list of 32-bit cells and the rule library's are the same cells. -/
theorem words32_eq (a : BitVec 64) (hs : List (BitVec 32)) :
    ConLecheX86.Prove.Store.pointsToWords32 a hs = X86WP.Heap.pointsToWords32 a hs := by
  induction hs generalizing a with
  | nil => rfl
  | cons v vs ih => simp only [X86WP.Heap.pointsToWords32, ConLecheX86.Prove.Store.pointsToWords32, ih]

/-- The ten factors of the knot's memory at a call of `lit_ok`, reassociated: the store `A`, the other tables `T`, the
environment `E`, the H area `H`, the literal word `Lit` and the other kept cells `KR`; the limit word `LM`, the fuel `F`,
the tower word `TW`; the stack area `M`. -/
theorem ac_eq (A T E H Lit KR LM F TW M : SepProp) :
    (A ∗ T ∗ E ∗ H ∗ (Lit ∗ KR)) ∗ ((LM ∗ F ∗ TW) ∗ emp ∗ M)
      = ((A ∗ E ∗ F ∗ Lit ∗ H) ∗ M) ∗ ((T ∗ KR) ∗ (LM ∗ TW)) := by
  simp only [emp_sepConj, sepConj_assoc]
  simp only [sepConj_comm, sepConj_left_comm]

end ConLecheX86.Compose.Bridge.LitKnot
