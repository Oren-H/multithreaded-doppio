import ConLecheX86.Hand.Kept.ImView

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Prove.Kept.MemoTable (TblImg tblCells tbl1Cells tbl2Cells tbl3Cells tagCells tblRest tblAll frCells frCellsNS frCells_eq_stk)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumCells numW numW_zero numEntry oWn)

namespace ConLecheX86.Hand.Kept.TblHead

/-- The numbered walk's words in the state block: the number, the older one, the step of a depth. -/
def numHead (S : BitVec 64) (c : NumSt) : SepProp :=
  ((S + 3640#64) ↦₃₂ numW c.num) ∗ ((S + 3644#64) ↦₃₂ numW c.old) ∗ ((S + 3648#64) ↦₆₄ 4294967296#64)

/-- At the entry they are a zero word and the constant `2 ^ 32`. -/
theorem numHead_entry (S : BitVec 64) : numHead S numEntry.1 = ((S + 3640#64) ↦₆₄ 0#64) ∗ ((S + 3648#64) ↦₆₄ 4294967296#64) := by
  have e : S + 3640#64 + 4#64 = S + 3644#64 := by rw [BitVec.add_assoc]; rfl
  show ((S + 3640#64) ↦₃₂ numW 0) ∗ (((S + 3644#64) ↦₃₂ numW 0) ∗ ((S + 3648#64) ↦₆₄ 4294967296#64)) = _
  rw [numW_zero, pointsTo64_halves (S + 3640#64) 0#64, e]
  show _ = (((S + 3640#64) ↦₃₂ 0#32) ∗ ((S + 3644#64) ↦₃₂ 0#32)) ∗ ((S + 3648#64) ↦₆₄ 4294967296#64)
  ac_rfl

/-- **The first two tables and the words of the state block**, with the zero side's mask word: the tables' own words, and
the two index masks of the tags, and the numbered walk's counter. -/
def tblHead (S : BitVec 64) (m : TblImg) : SepProp :=
  (tbl1Cells S m ∗ tbl2Cells S m) ∗
    (((S + 3616#64) ↦₆₄ (m.mask >>> 5)) ∗ ((S + 3624#64) ↦₆₄ (m.mask2 >>> 6))) ∗ ((S + 640#64) ↦₆₄ m.zmask) ∗ numHead S m.num.1

/-- **The field's cells at fixed places outside the state block**: the third table, the tags' bytes and the numbered walk's table. -/
def tblLow (S : BitVec 64) (m : TblImg) : SepProp :=
  tbl3Cells S m ∗ memRegion (S + 276828160#64) 524288 ∗ memRegion (S + 277352448#64) 262144 ∗ ((S + oWn) ↦₆₄* m.num.1.wn)

/-- **The field's cells are the head, the low part and the tenants' cells.** -/
theorem tblAll_eq_head (S : BitVec 64) (m : TblImg) :
    tblAll S m = tblHead S m ∗ (tblLow S m ∗ frCells S m.fr) := by
  unfold tblAll tblRest tblHead tblCells tblLow tagCells NumCells numHead
  ac_rfl

/-- Words held are bytes held. -/
theorem words_memRegion (a : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  rw [memRegion_cells a _ h]
  clear h
  induction ws generalizing a with
  | nil => exact entails_refl _
  | cons w ws ih =>
    rw [pointsToWords64_cons, List.length_cons, cells_succ]
    refine entails_trans (sepConj_mono_right (ih (a + 8#64))) ?_
    exact sepExists_intro (P := fun v => (a ↦₆₄ v) ∗ cells (a + 8#64) ws.length) w

/-- **The low part at the entry**: the third table's zero words, the tags' and the numbered walk's are the low part of an image whose
third table is zero and whose counter is the entry's. -/
theorem tblLow_entry (S : BitVec 64) (m : TblImg)
    (hz3 : m.ws3 = List.replicate ConLecheX86.F2.Prove.Kept.MemoTable.LONG_WORDS 0) (hzn : m.num = numEntry) :
    ((S + 2490368#64) ↦₆₄* List.replicate 18432 0#64) ∗ ConLecheX86.Hand.Kept.FrLpu.tagWords S ⊢ tblLow S m := by
  unfold tblLow tbl3Cells ConLecheX86.Hand.Kept.FrLpu.tagWords
  rw [hz3, hzn, ConLecheX86.F2.Prove.Kept.MemoTable.LONG_WORDS_eq]
  have h1 := words_memRegion (S + 276828160#64) (List.replicate 65536 0#64) (by rw [List.length_replicate]; decide)
  have h2 := words_memRegion (S + 277352448#64) (List.replicate 32768 0#64) (by rw [List.length_replicate]; decide)
  rw [List.length_replicate] at h1 h2
  exact sepConj_mono_right (sepConj_mono h1 (sepConj_mono_left h2))

/-- **The kept memo field's cells without the explicit stack's.** -/
def tblNS (S : BitVec 64) (m : TblImg) : SepProp := tblHead S m ∗ (tblLow S m ∗ frCellsNS S m.fr)

/-- **The field's cells are the explicit stack's beside the rest.** -/
theorem tblAll_eq_stk (S : BitVec 64) (m : TblImg) : tblAll S m = tblNS S m ∗ FrXs.stkCells S m.fr.xs := by
  rw [tblAll_eq_head, frCells_eq_stk, tblNS]
  ac_rfl

end ConLecheX86.Hand.Kept.TblHead
