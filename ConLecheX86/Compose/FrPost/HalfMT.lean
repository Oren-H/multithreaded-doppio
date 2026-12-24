import ConLecheX86.F2.Compose.FrPost.IdCellsN
import ConLecheX86.Compose.FrPost.HalfM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at')
open ConLecheX86.Prove.F0.LayoutMap (LMap full small full_is)
open ConLecheX86.Prove.F0.LayoutM (lgSideM)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3)
open ConLecheX86.Prove.View.EntryCellsM (keptEntry)
open ConLecheX86.Model (Store)
open ConLecheX86.Model.Pins (pnInit pinsOfBuf)
open ConLecheX86.Prove.Store (StoreImg StoreTImg StoreCells)
open ConLecheX86.Prove.F9.IfaceWhole (St DG topW EnvCellsR)

namespace ConLecheX86.Compose.FrPostM.HalfMT

variable [XHost]

omit [XHost] in
theorem keep_perm (V A J Ro w1 w2 w3 w4 w5 w6 w7 a1 a2 a3 x m Fx Cc Hc R : SepProp) :
    (V ∗ (A ∗ J ∗ (Ro ∗ (w1 ∗ w2 ∗ w3 ∗ w4 ∗ w5 ∗ w6 ∗ w7 ∗ a1 ∗ a2 ∗ a3 ∗ (x ∗ m)) ∗ Fx ∗ Cc ∗ Hc ∗ R))) =
      ((V ∗ (a1 ∗ a2 ∗ a3 ∗ x ∗ Hc)) ∗ (A ∗ J ∗ Ro ∗ w1 ∗ w2 ∗ w3 ∗ w4 ∗ w5 ∗ w6 ∗ w7 ∗ m ∗ Fx ∗ Cc ∗ R)) := by
  ac_rfl

omit [XHost] in
theorem keep_ids {V A J Ro Fx Cc Hc R : SepProp} (S : BitVec 64) (m : ConLecheX86.Prove.F1.Apply.IdImg) :
    V ∗ (A ∗ J ∗ (Ro ∗ ConLecheX86.F2.Compose.FrPost.IdCellsN.IdCellsN S m ∗ Fx ∗ Cc ∗ Hc ∗ R)) ⊢
      (V ∗ (ConLecheX86.Prove.Store.pointsToWords32 m.nm.base m.nm.cells ∗
        ConLecheX86.Prove.Store.pointsToWords32 m.lv.base m.lv.cells ∗
        ConLecheX86.Prove.Store.pointsToWords32 m.ex.base m.ex.cells ∗
        ConLecheX86.Prove.Store.pointsToWords32 (ConLecheX86.Prove.F1.Apply.xmB m.ex.base) m.exm ∗ Hc)) ∗ anyHeap := by
  unfold ConLecheX86.F2.Compose.FrPost.IdCellsN.IdCellsN
  refine entails_trans (Entails.of_eq (keep_perm V A J Ro _ _ _ _ _ _ _ _ _ _ _ _ Fx Cc Hc R)) ?_
  exact sepConj_mono_right (entails_anyHeap _)

end ConLecheX86.Compose.FrPostM.HalfMT
