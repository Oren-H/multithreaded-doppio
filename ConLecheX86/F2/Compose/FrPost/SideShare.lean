import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.F2.Prove.F0.LayoutCellsM
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at')
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F0.LayoutM (lgT1M lgT2M)

namespace ConLecheX86.F2.Compose.FrPost

/-- The eight words the layout writes for the two side tables: T2M's four at `lgT2M M inl`, then T1M's four at
`lgT1M M inl` (the tail of `EntryCellsM.keptWords`). -/
def sideWordsT (M : LMap) (W : BitVec 64) (inl : Nat) : List (Nat × BitVec 64) :=
  ConLecheX86.F2.Prove.F0.LayoutJoinM.sideWords S_T2M_BASE S_T2M_MASK S_T2M_SHIFT S_T2M_LIMIT (at' W M.t2m)
    (lgT2M M inl) ++
  ConLecheX86.F2.Prove.F0.LayoutJoinM.sideWords S_T1M_BASE S_T1M_MASK S_T1M_SHIFT S_T1M_LIMIT (at' W M.t1m)
    (lgT1M M inl)

def sideZerosT : List Nat := [S_T2M_COUNT, S_T1M_COUNT, S_IR_K48]

/-- The two side tables' used prefixes, `2 ^ lg` zero words each, and T1M's bits right below the arena. -/
def sideAreasT (M : LMap) (inl : Nat) : List (Nat × Nat) :=
  [(M.t2m, 8 * 2 ^ lgT2M M inl), (M.t1m, 8 * 2 ^ lgT1M M inl),
   (M.arena - ConLecheX86.F2.Prove.F0.LayoutMap.T1B_BYTES, ConLecheX86.F2.Prove.F0.LayoutMap.T1B_BYTES)]

/-- **The side tables' share of the stage-5 frame.** -/
def SideLay (M : LMap) (W : BitVec 64) (inl : Nat) : SepProp :=
  cellsAt W (sideWordsT M W inl) ∗ cellsAt W (sideZerosT.map (·, 0#64)) ∗ zeroAreas W (sideAreasT M inl)

/-- The used prefixes as zero words, the form `EntryCellsM.keptCells_entry` takes. -/
theorem sideAreasT_words (M : LMap) (W : BitVec 64) (inl : Nat) :
    zeroAreas W (sideAreasT M inl) =
      ((at' W M.t2m ↦₆₄* List.replicate (2 ^ lgT2M M inl) 0) ∗
        (at' W M.t1m ↦₆₄* List.replicate (2 ^ lgT1M M inl) 0) ∗
        X86WP.Heap.pointsToWords32 (at' W (M.arena - ConLecheX86.F2.Prove.F0.LayoutMap.T1B_BYTES))
          (List.replicate ConLecheX86.Prove.Store.bitWords 0#32)) := by
  rw [ConLecheX86.Prove.F0.Layout.words64_zero, ConLecheX86.Prove.F0.Layout.words64_zero,
    ConLecheX86.F2.Prove.F0.LayoutCellsM.words32H_zero]
  simp only [sideAreasT, zeroAreas, sepConj_emp, at', BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  rfl

end ConLecheX86.F2.Compose.FrPost

/-! ## The axioms of what this file adds -/
