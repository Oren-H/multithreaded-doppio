import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Flush.Below.KeptNoRO2
import ConLecheX86.Compose.TierNoRO

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.Tier

/-- The engine's 32-bit word array (the second form's arena, `B ↦₃₂* img.us`) holds no read-only cell. -/
theorem noro_heapWords32 (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons]
    exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

/-- **The store's cells (second form) and its three hot tables hold no read-only cell.** -/
theorem storeCells_noRO (B S : BitVec 64) (img : ConLecheX86.Prove.Store.StoreImg2) :
    SepProp.NoRO (ConLecheX86.Prove.Store.StoreCells2 B S img) := by
  simp only [ConLecheX86.Prove.Store.StoreCells2, ConLecheX86.Prove.Store.HotCellsApp2,
    ConLecheX86.Prove.Store.HotCells]
  repeat (first
    | exact SepProp.NoRO.pointsTo64 _ _
    | exact SepProp.NoRO.pointsTo32 _ _
    | exact SepProp.NoRO.pointsToWords64 _ _
    | exact ConLecheX86.Compose.Tier.noro_words32 _ _
    | exact noro_heapWords32 _ _
    | exact SepProp.NoRO.memRegion _ _
    | exact SepProp.NoRO.emp
    | exact SepProp.NoRO.pure _
    | apply SepProp.NoRO.sepConj)

variable [X86WP.XHost]

theorem kcells_noRO {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (S B : BitVec 64)
    (x : ConLecheX86.F2.Prove.F7.KImg
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.wholeKView L))) :
    SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.wholeKView L)) S B x) := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.F2.Prove.F7.KView.withEnv,
    ConLecheX86.F2.Prove.View.wholeKView]
  exact (storeCells_noRO _ _ _).sepConj ((ConLecheX86.F2.Prove.View.wT.noro _ _).sepConj
    ((ConLecheX86.Compose.Tier.envCells_noRO _ _).sepConj ((ConLecheX86.Compose.Tier.noro_words32 _ _).sepConj
      (keptCellsW_noRO _ _ _))))

end ConLecheX86.F2.Compose.Tier
