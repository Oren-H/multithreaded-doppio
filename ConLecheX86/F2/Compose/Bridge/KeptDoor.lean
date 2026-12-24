import ConLecheX86.F2.Compose.Bridge.KeptNum

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.F2.Compose.Bridge.KeptNum

open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (KeptW)
open ConLecheX86.F2.Compose.Bridge.RangeTabK (keptOthersW walkW)
open ConLecheX86.Hand.Kept.WkTab (doorCells doorReg doorReg_eq)

def doorRest (S : BitVec 64) : SepProp :=
  (memRegion (S + 3928#64) 4 ∗ (memRegion (S + 3992#64) 8 ∗ (memRegion (S + 4008#64) 8 ∗ (memRegion (S + 4016#64) 4 ∗ memRegion (S + 4024#64) 8)))) ∗ memRegion (S + 4020#64) 4

theorem doorCells_split (S : BitVec 64) : doorCells S = (memRegion (S + 3920#64) 8 ∗ doorRest S) := by
  unfold doorCells doorRest; rw [doorReg_eq, sepConj_assoc]

def othersD (M : LMap) (S : BitVec 64) (k : KeptW) : SepProp :=
  keptOthersW M S k ∗ ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest S k.mem ∗ (doorRest S ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblCellsD S k.mem) ∗ walkW S k

theorem others_split (M : LMap) (S : BitVec 64) (k : KeptW) : others M S k = (memRegion (S + 3920#64) 8 ∗ othersD M S k) := by
  unfold others othersD ConLecheX86.F2.Prove.Kept.MemoTable.tblCells0
  rw [doorCells_split]
  simp only [sepConj_assoc, sepConj_left_comm]

theorem cells_numOfD (M : LMap) (S B : BitVec 64) (k : KeptW) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k = ((memRegion (S + 3920#64) 8 ∗ othersD M S k) ∗ ConLecheX86.F2.Prove.Walk.Wn.NumCells S (numOf k)) := by
  rw [cells_numOf, others_split]

theorem cells_setNumD (M : LMap) (S B : BitVec 64) (k : KeptW) (c : ConLecheX86.F2.Prove.Walk.Wn.NumSt) (h : ConLecheX86.F2.Prove.Walk.Wn.NumOK c) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B (setNum k c h) = ((memRegion (S + 3920#64) 8 ∗ othersD M S k) ∗ ConLecheX86.F2.Prove.Walk.Wn.NumCells S c) := cells_numOfD M S B (setNum k c h)

end ConLecheX86.F2.Compose.Bridge.KeptNum
