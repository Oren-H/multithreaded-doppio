import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.View.WholeNoRO

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.Kept

namespace ConLecheX86.F2.Prove.View
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.View

/-- The arena's u32 cells. -/
theorem heapWords32_noRO (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => exact SepProp.NoRO.emp
  | cons v vs ih => exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

theorem hotCellsApp2_noRO (S : BitVec 64) (t : HotImg) : SepProp.NoRO (HotCellsApp2 S t) := by
  unfold HotCellsApp2
  exact (ConLecheX86.Prove.View.hotCells_noRO _ _ _ _ _ _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    ((SepProp.NoRO.pointsTo64 _ _).sepConj (SepProp.NoRO.pointsTo32 _ _)))

theorem storeCells_noRO (B S : BitVec 64) (img : StoreImg2) : SepProp.NoRO (StoreCells2 B S img) := by
  unfold StoreCells2
  refine SepProp.NoRO.sepConj (heapWords32_noRO _ _) ?_
  refine SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) ?_
  refine SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) ?_
  refine SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) ?_
  exact (hotCellsApp2_noRO _ _).sepConj (((ConLecheX86.Prove.View.hotCells_noRO _ _ _ _ _ _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj (SepProp.NoRO.pointsTo64 _ _))).sepConj
    ((ConLecheX86.Prove.View.hotCells_noRO _ _ _ _ _ _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj (SepProp.NoRO.pointsTo64 _ _))))

theorem keptCellsW_noRO (S B : BitVec 64) (k : KeptW) : SepProp.NoRO (keptCellsW S B k) := by
  unfold keptCellsW LitCell ConLecheX86.Prove.Nat.Node.LimbCells ConLecheX86.Prove.Nat.Node.BoolCells
    ConLecheX86.F2.Prove.View.KeptW.lbvI ConLecheX86.Prove.F5.Read.LbvImg.cells T1MCells T2MCells SideCells
  refine (ConLecheX86.Prove.View.xCells_noRO _ _).sepConj ((ConLecheX86.Prove.View.pairCells_noRO _ _).sepConj
    ((ConLecheX86.Prove.View.lgCells_noRO _ _).sepConj
    ((SepProp.NoRO.pointsTo64 _ _).sepConj ((ConLecheX86.Prove.View.dCells_noRO _ _ _ _ _).sepConj
      ((ConLecheX86.Prove.View.dCells_noRO _ _ _ _ _).sepConj
      ((SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsTo32 _ _).sepConj
        ((SepProp.NoRO.pointsToWords64 _ _).sepConj ?_))))))))
  repeat (first
    | with_reducible exact ConLecheX86.F2.Prove.Kept.MemoTable.tblAll_noro _ _
    | refine (SepProp.NoRO.pointsTo64 _ _).sepConj ?_
    | refine (SepProp.NoRO.pointsTo32 _ _).sepConj ?_
    | refine (SepProp.NoRO.pointsToWords64 _ _).sepConj ?_
    | exact SepProp.NoRO.pointsTo64 _ _
    | exact SepProp.NoRO.pointsTo32 _ _
    | exact SepProp.NoRO.pointsToWords64 _ _
    | refine SepProp.NoRO.sepConj ?_ ?_)

variable [XHost]

end ConLecheX86.F2.Prove.View
