import ConLecheX86.Prove.View.Whole

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept

namespace ConLecheX86.Prove.View

/-- The store's u32 cells (`ConLecheX86.Prove.Store.pointsToWords32`, the hot slots and the H area). -/
theorem storeWords32_noRO (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => exact SepProp.NoRO.emp
  | cons v vs ih => exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

theorem x2Held_noRO (S b : BitVec 64) {off : Bool} (m : ConLecheX86.Model.FormSets.Sets) : SepProp.NoRO (ConLecheX86.F2.Prove.Kept.SecondX.X2HeldIs S b off m) := by
  unfold ConLecheX86.F2.Prove.Kept.SecondX.X2HeldIs ConLecheX86.F2.Prove.Kept.SecondX.X2Cells
  exact SepProp.NoRO.sepExists fun _ => (SepProp.NoRO.pure _).sepConj ((SepProp.NoRO.pointsTo32 _ _).sepConj ((SepProp.NoRO.pointsTo32 _ _).sepConj
    ((SepProp.NoRO.pointsTo64 _ _).sepConj (SepProp.NoRO.pointsToWords64 _ _))))

theorem xCells_noRO (S : BitVec 64) (t : XImg) : SepProp.NoRO (XCells S t) := by
  unfold XCells
  repeat (first | exact x2Held_noRO _ _ _ |
    refine SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) ?_ |
    refine SepProp.NoRO.sepConj (SepProp.NoRO.pointsToWords64 _ _) ?_)

theorem pairCells_noRO (S : BitVec 64) (p : PairImg) : SepProp.NoRO (PairCells S p) := by
  unfold PairCells
  exact (SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    ((SepProp.NoRO.pointsToWords64 _ _).sepConj (SepProp.NoRO.pointsTo64 _ _)))

theorem dCells_noRO (S oB oM oS : BitVec 64) (t : DImg) : SepProp.NoRO (DCells S oB oM oS t) := by
  unfold DCells
  exact (SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    ((SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsToWords64 _ _).sepConj (SepProp.NoRO.pointsToWords64 _ _))))

/-- T15's cells in the kept tables (`LGCells`: `LCells` and the u32 generation word at `S + 528`). -/
theorem lgCells_noRO (S : BitVec 64) (l : LImg) : SepProp.NoRO (LGCells S l) := by
  unfold LGCells LCells
  exact ((SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    ((SepProp.NoRO.pointsToWords64 _ _).sepConj (SepProp.NoRO.pointsTo64 _ _)))).sepConj
    (SepProp.NoRO.pointsTo32 _ _)

variable [XHost]

end ConLecheX86.Prove.View
