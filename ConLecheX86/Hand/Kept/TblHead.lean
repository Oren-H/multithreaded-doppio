import ConLecheX86.Hand.Kept.ImView

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Prove.Kept.MemoTable (TblImg tblCells tblRest tblAll frCells)

namespace ConLecheX86.Hand.Kept.TblHead

/-- **The kept memo field's cells less the free range's tenants**: the memo code's cells and the zero side's mask
word. -/
def tblHead (S : BitVec 64) (m : TblImg) : SepProp :=
  tblCells S m ∗ ((S + 640#64) ↦₆₄ m.zmask)

/-- **The field's cells are the head and the tenants' cells.** -/
theorem tblAll_eq_head (S : BitVec 64) (m : TblImg) : tblAll S m = tblHead S m ∗ frCells S m.fr := by
  unfold tblAll tblRest tblHead
  rw [sepConj_assoc]

end ConLecheX86.Hand.Kept.TblHead
