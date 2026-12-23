import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Compose.TierF11
import ConLecheX86.Prove.View.WholeM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.TierM

/-- **The kept tables' cells over the map hold no read-only cell**: `keptCellsW_noRO`'s proof at
`WholeM.keptCellsW M`, whose only change is the limb space's base `limbW M S`. -/
theorem keptCellsWM_noRO (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64)
    (k : ConLecheX86.F2.Prove.View.KeptW) :
    SepProp.NoRO (ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k) := by
  simp only [ConLecheX86.F2.Prove.View.WholeM.keptCellsW, ConLecheX86.Prove.Kept.XCells,
    ConLecheX86.Prove.Kept.PairCells, ConLecheX86.Prove.Kept.DCells, ConLecheX86.Prove.Store.T1MCells,
    ConLecheX86.Prove.Store.T2MCells, ConLecheX86.Prove.Store.SideCells]
  repeat (first
    | with_reducible exact ConLecheX86.F2.Prove.Kept.MemoTable.tblAll_noro _ _
    | exact SepProp.NoRO.pointsTo64 _ _
    | exact SepProp.NoRO.pointsTo32 _ _
    | exact SepProp.NoRO.pointsToWords64 _ _
    | exact ConLecheX86.Compose.Tier.noro_words32 _ _
    | exact SepProp.NoRO.memRegion _ _
    | exact SepProp.NoRO.emp
    | exact SepProp.NoRO.pure _
    | apply SepProp.NoRO.sepConj)

variable [X86WP.XHost]

/-- **`TierI`'s field `cells_noRO` at the map's kept view**. Every knot image at
`KView.withEnv (WholeM.wholeKView M L)` has cells that hold no read-only cell. -/
theorem kcellsM_noRO (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (S B : BitVec 64)
    (x : ConLecheX86.F2.Prove.F7.KImg
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))) :
    SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) S B x) := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.F2.Prove.F7.KView.withEnv,
    ConLecheX86.F2.Prove.View.WholeM.wholeKView]
  exact (ConLecheX86.F2.Compose.Tier.storeCells_noRO _ _ _).sepConj
    ((ConLecheX86.F2.Prove.View.wT.noro _ _).sepConj
      ((ConLecheX86.Compose.Tier.envCells_noRO _ _).sepConj ((ConLecheX86.Compose.Tier.noro_words32 _ _).sepConj
        (keptCellsWM_noRO _ _ _ _))))

noncomputable def theTierM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) : ConLecheX86.F2.Prove.F11.TierI where
  V := ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
  K := ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)
  I := ConLecheX86.Model.Arms.indCtx (ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2))
    (ConLecheX86.F2.Compose.Tier.theColdM3 L2)
  I_eq := (ConLecheX86.F2.Prove.F11.indCtxK_model L2 (ConLecheX86.Model.knotBodiesF2 L2)
    (ConLecheX86.F2.Compose.Tier.theColdM3 L2)).symm
  cells_noRO := kcellsM_noRO M L

@[simp] theorem theTierM_V (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    (theTierM M L).V =
      ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) := rfl

/-- The knot family does not move with the map. -/
@[simp] theorem theTierM_K (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    (theTierM M L).K = (ConLecheX86.F2.Compose.Tier.theTier L).K := rfl

/-- The context does not move with the map. -/
@[simp] theorem theTierM_I (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    (theTierM M L).I = (ConLecheX86.F2.Compose.Tier.theTier L).I := rfl

/-- The tier of the composition's views at a map. -/
noncomputable def tierOfM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Prove.F11.TierI :=
  theTierM M V.WL

theorem theTierM_V_whole (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    (theTierM M L).V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L := rfl

end ConLecheX86.F2.Compose.TierM

/-! Axiom prints (guarded). -/
