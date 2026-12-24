import ConLecheX86.F2.Compose.Bridge.KeptNum

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Prove.View (KeptW irTailW)
open ConLecheX86.F2.Prove.Walk.Wn (NumCells)

namespace ConLecheX86.F2.Compose.Bridge.IrTailNum

def irTail0 (S : BitVec 64) (k : KeptW) : SepProp :=
  ((S + 3840#64) ↦₆₄ k.irK48) ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblCells0 S k.mem ∗ ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest S k.mem

theorem irTail_num (S : BitVec 64) (k : KeptW) : irTailW S k = (irTail0 S k ∗ NumCells S (KeptNum.numOf k)) := by
  unfold irTailW irTail0
  rw [ConLecheX86.F2.Compose.Bridge.KeptTblB.tblAll_split, ConLecheX86.F2.Prove.Kept.MemoTable.tblCells_split]
  generalize ConLecheX86.F2.Prove.Kept.MemoTable.tblCells0 S k.mem = T0
  generalize ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest S k.mem = M0
  generalize NumCells S k.mem.num.1 = N0
  ac_rfl

def irTailD (S : BitVec 64) (k : KeptW) : SepProp :=
  ((S + 3840#64) ↦₆₄ k.irK48) ∗ (ConLecheX86.Hand.Kept.WkTab.doorLeft S ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblCellsD S k.mem) ∗ ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest S k.mem

theorem irTail0_slot (S : BitVec 64) (k : KeptW) : irTail0 S k = (irTailD S k ∗ memRegion (S + 3920#64) 8) := by
  unfold irTail0 irTailD ConLecheX86.F2.Prove.Kept.MemoTable.tblCells0
  rw [ConLecheX86.Hand.Kept.WkTab.doorCells_slot]
  generalize ConLecheX86.F2.Prove.Kept.MemoTable.tblCellsD S k.mem = T0
  generalize ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest S k.mem = M0
  ac_rfl

end ConLecheX86.F2.Compose.Bridge.IrTailNum
