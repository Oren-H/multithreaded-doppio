import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.F11.TierLend
import ConLecheX86.Prove.View.WholeNoRO

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F7 ConLecheX86.Prove.View

namespace ConLecheX86.Compose.Tier

/-- A 32-bit word array holds no read-only cell. -/
theorem noro_words32 (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [ConLecheX86.Prove.Store.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons]
    exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

/-- The store's cells and its three hot tables hold no read-only cell. -/
theorem storeCells_noRO (B S : BitVec 64) (img : ConLecheX86.Prove.Store.StoreImg) :
    SepProp.NoRO (ConLecheX86.Prove.Store.StoreCells B S img) := by
  simp only [ConLecheX86.Prove.Store.StoreCells, ConLecheX86.Prove.Store.HotCells]
  repeat (first
    | exact SepProp.NoRO.pointsTo64 _ _
    | exact SepProp.NoRO.pointsTo32 _ _
    | exact SepProp.NoRO.pointsToWords64 _ _
    | exact noro_words32 _ _
    | exact SepProp.NoRO.memRegion _ _
    | exact SepProp.NoRO.emp
    | exact SepProp.NoRO.pure _
    | apply SepProp.NoRO.sepConj)

/-- The environment's cells (the ones `KView.withEnv` installs) hold no read-only cell. -/
theorem envCells_noRO (S : BitVec 64) (e : ConLecheX86.Prove.Env.EnvImg) :
    SepProp.NoRO (ConLecheX86.Prove.Env.EnvCells S e) := by
  simp only [ConLecheX86.Prove.Env.EnvCells]
  repeat (first
    | exact SepProp.NoRO.pointsTo64 _ _
    | exact SepProp.NoRO.pointsTo32 _ _
    | exact SepProp.NoRO.pointsToWords64 _ _
    | exact noro_words32 _ _
    | exact SepProp.NoRO.memRegion _ _
    | exact SepProp.NoRO.emp
    | exact SepProp.NoRO.pure _
    | apply SepProp.NoRO.sepConj)

/-- The kept tables' cells hold no read-only cell. -/
theorem keptCellsW_noRO (S B : BitVec 64) (k : ConLecheX86.Prove.View.KeptW) :
    SepProp.NoRO (keptCellsW S B k) := by
  simp only [keptCellsW, ConLecheX86.Prove.Kept.XCells, ConLecheX86.Prove.Kept.PairCells,
    ConLecheX86.Prove.Kept.DCells]
  repeat (first
    | exact ConLecheX86.Prove.View.x2Held_noRO _ _ _
    | exact SepProp.NoRO.pointsTo64 _ _
    | exact SepProp.NoRO.pointsTo32 _ _
    | exact SepProp.NoRO.pointsToWords64 _ _
    | exact noro_words32 _ _
    | exact SepProp.NoRO.memRegion _ _
    | exact SepProp.NoRO.emp
    | exact SepProp.NoRO.pure _
    | apply SepProp.NoRO.sepConj)

variable [X86WP.XHost]

/-- **`TierI`'s field `cells_noRO` at the composition's view.** Every knot image at
`KView.withEnv (wholeKView L)` has cells that hold no read-only cell. -/
theorem kcells_noRO (L : WholeLaws) (S B : BitVec 64)
    (x : ConLecheX86.Prove.F7.KImg (ConLecheX86.Prove.F7.KView.withEnv (wholeKView L))) :
    SepProp.NoRO (ConLecheX86.Prove.F7.KCells
      (ConLecheX86.Prove.F7.KView.withEnv (wholeKView L)) S B x) := by
  simp only [ConLecheX86.Prove.F7.KCells, ConLecheX86.Prove.F7.KView.withEnv, wholeKView]
  exact (storeCells_noRO _ _ _).sepConj ((wT.noro _ _).sepConj ((envCells_noRO _ _).sepConj
    ((noro_words32 _ _).sepConj (keptCellsW_noRO _ _ _))))

end ConLecheX86.Compose.Tier
