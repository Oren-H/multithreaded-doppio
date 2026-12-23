import ConLecheX86.Compose.FrPost.HalfM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at')
open ConLecheX86.Prove.F0.LayoutMap (LMap full small full_is)
open ConLecheX86.Prove.F0.LayoutM (lgXM lgPairM lgSideM)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3)
open ConLecheX86.Prove.View.EntryCellsM (keptWords keptAreas keptEntry keptCells_entry)
open ConLecheX86.Model (Store)
open ConLecheX86.Model.Pins (pnInit pinsOfBuf)
open ConLecheX86.Prove.Store (StoreImg StoreTImg StoreCells)
open ConLecheX86.Prove.F9.IfaceWhole (St DG topW EnvCellsR)
open ConLecheX86.Compose.FrPost.FrameM (envEntryM)
open ConLecheX86.Compose.FrPost.CellsM (ibEntryM)

namespace ConLecheX86.Compose.FrPostM.HalfMT

variable [XHost]

/-- **What `cells_halfT` keeps of the post**: the id maps' three u32 arrays at their image's bases (`IdCells`'
last three factors, written with `pointsToWords32` as `IdCells` is) and the hoist view's cells at `S`. -/
def XT (H : ConLecheX86.Prove.F10.Prep.HoistSpec) (S : BitVec 64) (ids : ConLecheX86.Prove.F1.Apply.IdImg)
    (hi : H.Img) : SepProp :=
  ConLecheX86.Prove.Store.pointsToWords32 ids.nm.base ids.nm.cells ∗
    ConLecheX86.Prove.Store.pointsToWords32 ids.lv.base ids.lv.cells ∗
    ConLecheX86.Prove.Store.pointsToWords32 ids.ex.base ids.ex.cells ∗ H.cells S hi

omit [XHost] in
/-- The rearrangement `keep_ids` needs, over ABSTRACT atoms (as `perm_frf5` and `perm_viewC` are): `IdCells`'
ten factors are `w1 .. w7` (the state words) and `a1 a2 a3` (the arrays); the arrays and `Hc` come out beside
`V`, everything else goes together. -/
theorem keep_perm (V A J Ro w1 w2 w3 w4 w5 w6 w7 a1 a2 a3 Fx Cc Hc R : SepProp) :
    (V ∗ (A ∗ J ∗ (Ro ∗ (w1 ∗ w2 ∗ w3 ∗ w4 ∗ w5 ∗ w6 ∗ w7 ∗ a1 ∗ a2 ∗ a3) ∗ Fx ∗ Cc ∗ Hc ∗ R))) =
      ((V ∗ (a1 ∗ a2 ∗ a3 ∗ Hc)) ∗ (A ∗ J ∗ Ro ∗ w1 ∗ w2 ∗ w3 ∗ w4 ∗ w5 ∗ w6 ∗ w7 ∗ Fx ∗ Cc ∗ R)) := by
  ac_rfl

omit [XHost] in
theorem keep_ids {V A J Ro Fx Cc Hc R : SepProp} (S : BitVec 64) (m : ConLecheX86.Prove.F1.Apply.IdImg) :
    V ∗ (A ∗ J ∗ (Ro ∗ ConLecheX86.Prove.F1.Apply.IdCells S m ∗ Fx ∗ Cc ∗ Hc ∗ R)) ⊢
      (V ∗ (ConLecheX86.Prove.Store.pointsToWords32 m.nm.base m.nm.cells ∗
        ConLecheX86.Prove.Store.pointsToWords32 m.lv.base m.lv.cells ∗
        ConLecheX86.Prove.Store.pointsToWords32 m.ex.base m.ex.cells ∗ Hc)) ∗ anyHeap := by
  unfold ConLecheX86.Prove.F1.Apply.IdCells
  refine entails_trans (Entails.of_eq (keep_perm V A J Ro _ _ _ _ _ _ _ _ _ _ Fx Cc Hc R)) ?_
  exact sepConj_mono_right (entails_anyHeap _)

end ConLecheX86.Compose.FrPostM.HalfMT
