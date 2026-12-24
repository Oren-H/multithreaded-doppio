import ConLecheX86.Prove.F1.IdMaps

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Masks (packs)
open ConLecheX86.Prove.F1.Apply (IdImg IdCells MaskCells xmB lmB)

namespace ConLecheX86.F2.Compose.FrPost.IdCellsN

/-- The cells of the id maps. -/
def IdCellsN (S : BitVec 64) (m : IdImg) : SepProp :=
  ((S + 1024#64) ↦₆₄ m.nm.base) ∗ ((S + 1032#64) ↦₆₄ m.lv.base) ∗ ((S + 1040#64) ↦₆₄ m.ex.base) ∗
    ((S + 1048#64) ↦₆₄ BitVec.ofNat 64 m.nn) ∗ ((S + 1056#64) ↦₆₄ BitVec.ofNat 64 m.nl) ∗
    ((S + 1064#64) ↦₆₄ BitVec.ofNat 64 m.ne) ∗ ((S + 1072#64) ↦₆₄ BitVec.ofNat 64 m.cap) ∗
    (m.nm.base ↦₃₂* m.nm.cells) ∗ (m.lv.base ↦₃₂* m.lv.cells) ∗ (m.ex.base ↦₃₂* m.ex.cells) ∗
    ((xmB m.ex.base ↦₃₂* m.exm) ∗ (lmB S ↦₃₂* m.lvm) ∗ ((S + 4036#64) ↦₃₂ BitVec.ofNat 32 m.tab.n) ∗ ((S + 3133440#64) ↦₆₄* packs m.tab.keys m.tab.bits) ∗
      ((S + 4048#64) ↦₆₄ BitVec.ofNat 64 m.xl))

example : True := by have := @IdCellsN.eq_1; trivial

/-- **The id maps' cells, written out.** -/
theorem idCells_eq (S : BitVec 64) (m : IdImg) : IdCells S m = IdCellsN S m := by
  rw [IdCells, MaskCells, IdCellsN]

end ConLecheX86.F2.Compose.FrPost.IdCellsN
