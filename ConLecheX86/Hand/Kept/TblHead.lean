import ConLecheX86.Hand.Kept.ImView

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Prove.Kept.MemoTable (TblImg tblCells tbl1Cells tbl2Cells tbl3Cells tagCells tblRest tblAll frCells frCellsNS frCells_eq_stk)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumCells numW numW_zero numEntry oWn)
open ConLecheX86.Hand.Kept.WkTab (WkCells wkHints WkAcc oWk oWk1 oNd wkFront wkArea wkWords wkNodes)

namespace ConLecheX86.Hand.Kept.TblHead

def numHead (S : BitVec 64) (c : NumSt) : SepProp :=
  ((S + 3640#64) ↦₃₂ numW c.num) ∗ ((S + 3644#64) ↦₃₂ numW c.old) ∗ ((S + 3648#64) ↦₆₄ wnStep) ∗ ((S + 3896#64) ↦₃₂ c.wk.tree) ∗ ((S + 3900#64) ↦₃₂ c.wk.turn) ∗ ((S + 96#64) ↦₆₄ c.wk.mark) ∗
    ((S + 3904#64) ↦₃₂ c.wk.ser) ∗ ((S + 3908#64) ↦₃₂ c.wk.ents) ∗ ((S + 3936#64) ↦₆₄ c.wk.acct) ∗ ((S + 3944#64) ↦₆₄ c.wk.took) ∗ ((S + 3912#64) ↦₃₂ c.wk.kept)

theorem numHead_entry (S mk : BitVec 64) : numHead S (numEntry mk).1 = ((S + 3640#64) ↦₆₄ 0#64) ∗ ((S + 3648#64) ↦₆₄ wnStep) ∗ ((S + 3896#64) ↦₆₄ 0#64) ∗ ((S + 96#64) ↦₆₄ mk) ∗ ((S + 3904#64) ↦₆₄ 0#64) ∗ ((S + 3936#64) ↦₆₄ 0#64) ∗ ((S + 3944#64) ↦₆₄ 0#64) ∗ ((S + 3912#64) ↦₃₂ 0#32) := by
  have e : S + 3640#64 + 4#64 = S + 3644#64 := by rw [BitVec.add_assoc]; rfl
  have e2 : S + 3896#64 + 4#64 = S + 3900#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : S + 3904#64 + 4#64 = S + 3908#64 := by rw [BitVec.add_assoc]; rfl
  show ((S + 3640#64) ↦₃₂ numW 0) ∗ (((S + 3644#64) ↦₃₂ numW 0) ∗ (((S + 3648#64) ↦₆₄ wnStep) ∗ (((S + 3896#64) ↦₃₂ 0#32) ∗ (((S + 3900#64) ↦₃₂ 0#32) ∗ (((S + 96#64) ↦₆₄ mk) ∗ (((S + 3904#64) ↦₃₂ 0#32) ∗ (((S + 3908#64) ↦₃₂ 0#32) ∗ (((S + 3936#64) ↦₆₄ 0#64) ∗ (((S + 3944#64) ↦₆₄ 0#64) ∗ ((S + 3912#64) ↦₃₂ 0#32)))))))))) = _
  rw [numW_zero, pointsTo64_halves (S + 3640#64) 0#64, e, pointsTo64_halves (S + 3896#64) 0#64, e2, pointsTo64_halves (S + 3904#64) 0#64, e3]
  show _ = (((S + 3640#64) ↦₃₂ 0#32) ∗ ((S + 3644#64) ↦₃₂ 0#32)) ∗ (((S + 3648#64) ↦₆₄ wnStep) ∗ ((((S + 3896#64) ↦₃₂ 0#32) ∗ ((S + 3900#64) ↦₃₂ 0#32)) ∗ (((S + 96#64) ↦₆₄ mk) ∗ ((((S + 3904#64) ↦₃₂ 0#32) ∗ ((S + 3908#64) ↦₃₂ 0#32)) ∗ (((S + 3936#64) ↦₆₄ 0#64) ∗ (((S + 3944#64) ↦₆₄ 0#64) ∗ ((S + 3912#64) ↦₃₂ 0#32)))))))
  ac_rfl

def tblHead (S : BitVec 64) (m : TblImg) : SepProp :=
  (tbl1Cells S m ∗ tbl2Cells S m) ∗
    (((S + 3616#64) ↦₆₄ (m.mask >>> 5)) ∗ ((S + 3624#64) ↦₆₄ (m.mask2 >>> 6))) ∗ ((S + 640#64) ↦₆₄ m.zmask) ∗ numHead S m.num.1 ∗ ConLecheX86.Hand.Kept.WkTab.doorCells S

def tblLow (S : BitVec 64) (m : TblImg) : SepProp :=
  tbl3Cells S m ∗ memRegion (S + 276828160#64) 524288 ∗ memRegion (S + 277352448#64) 262144 ∗ ((S + oWn) ↦₆₄* m.num.1.wn) ∗
    ((S + oWk1) ↦₆₄* m.num.1.wk.tab.take (2 * wkFront)) ∗ ((S + oWk) ↦₆₄* m.num.1.wk.tab.drop (2 * wkFront)) ∗ ((S + oNd) ↦₆₄* m.num.1.wk.nodes)

/-- **The field's cells are the head, the low part and the tenants' cells.** -/
theorem tblAll_eq_head (S : BitVec 64) (m : TblImg) :
    tblAll S m = tblHead S m ∗ (tblLow S m ∗ frCells S m.fr) := by
  unfold tblAll tblRest tblHead tblCells tblLow tagCells NumCells WkCells wkHints numHead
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

theorem tblLow_entry (S : BitVec 64) (m : TblImg)
    (hz3 : m.ws3 = List.replicate ConLecheX86.F2.Prove.Kept.MemoTable.LONG_WORDS 0) {mk : BitVec 64} (hzn : m.num = numEntry mk) :
    (((S + 2490368#64) ↦₆₄* List.replicate 18432 0#64) ∗ ConLecheX86.Hand.Kept.FrLpu.tagWords S) ∗
      (((S + oWk1) ↦₆₄* List.replicate (2 * wkFront) 0#64) ∗ ((S + oWk) ↦₆₄* List.replicate (2 * wkArea) 0#64) ∗ ((S + oNd) ↦₆₄* List.replicate wkNodes 0#64)) ⊢ tblLow S m := by
  unfold tblLow tbl3Cells ConLecheX86.Hand.Kept.FrLpu.tagWords
  rw [hz3, hzn, ConLecheX86.F2.Prove.Kept.MemoTable.LONG_WORDS_eq]
  have h1 := words_memRegion (S + 276828160#64) (List.replicate 65536 0#64) (by rw [List.length_replicate]; decide)
  have h2 := words_memRegion (S + 277352448#64) (List.replicate 32768 0#64) (by rw [List.length_replicate]; decide)
  rw [List.length_replicate] at h1 h2
  refine entails_trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right ?_)
  refine entails_trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono h1 ?_)
  refine entails_trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono h2 (sepConj_mono_right (Entails.of_eq ?_)))
  show _ = ((S + oWk1) ↦₆₄* (List.replicate wkWords 0#64).take (2 * wkFront)) ∗ ((S + oWk) ↦₆₄* (List.replicate wkWords 0#64).drop (2 * wkFront)) ∗ ((S + oNd) ↦₆₄* List.replicate wkNodes 0#64)
  rw [List.take_replicate, List.drop_replicate, Nat.min_eq_left (by decide), show wkWords - 2 * wkFront = 2 * wkArea by decide]

theorem wkAcc_nums [XHost] {S : BitVec 64} (h1 : WrOK (S + BitVec.ofNat 64 58265728) 262144) (h2 : WrOK (S + BitVec.ofNat 64 7248805888) 134217728) (h3 : WrOK (S + BitVec.ofNat 64 7114061824) 134742016) :
    WkAcc S := by
  have e1 : 8 * (2 * wkFront) = 262144 := by decide
  have e2 : 8 * (2 * wkArea) = 134217728 := by decide
  have e3 : 8 * wkNodes = 134742016 := by decide
  unfold WkAcc
  rw [e1, e2, e3]
  exact ⟨h1, h2, h3⟩

/-- **The kept memo field's cells without the explicit stack's.** -/
def tblNS (S : BitVec 64) (m : TblImg) : SepProp := tblHead S m ∗ (tblLow S m ∗ frCellsNS S m.fr)

/-- **The field's cells are the explicit stack's beside the rest.** -/
theorem tblAll_eq_stk (S : BitVec 64) (m : TblImg) : tblAll S m = tblNS S m ∗ FrXs.stkCells S m.fr.xs := by
  rw [tblAll_eq_head, frCells_eq_stk, tblNS]
  ac_rfl

end ConLecheX86.Hand.Kept.TblHead
