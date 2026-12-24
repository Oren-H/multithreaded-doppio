import ConLecheX86.F2.Compose.FrPost.HalfM
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.OuterF11
import ConLecheX86.F2.Compose.OuterF11M
import ConLecheX86.F2.Compose.OuterFront
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutCellsM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutMapInit
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ClPartsELJ
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelInit
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.Compose.Outer
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Store.Views2
import ConLecheX86.Compose.FrPost.HalfMT
import ConLecheX86.F2.Compose.FrPost.CellsM
import ConLecheX86.F2.Compose.FrPost.FrameM
import ConLecheX86.F2.Prove.View.EntryCellsM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at')
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full small full_is)
open ConLecheX86.Prove.F0.LayoutM (lgSideM)
open ConLecheX86.F2.Prove.F0.LayoutM (lgXM lgPairM)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3)
open ConLecheX86.F2.Prove.View.EntryCellsM (keptWords keptAreas keptEntry keptCells_entry)
open ConLecheX86.Model (Store)
open ConLecheX86.Model.Pins (pnInit pinsOfBuf)
open ConLecheX86.Prove.Store (StoreImg2 StoreTImg StoreCells2)
open ConLecheX86.Prove.F9.IfaceWhole (EnvCellsR)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St DG topW)
open ConLecheX86.F2.Compose.FrPost.FrameM (envEntryM)
open ConLecheX86.F2.Compose.FrPost.CellsM (ibEntryM)

namespace ConLecheX86.F2.Compose.FrPostM.HalfMT
open_if_ns ConLecheX86.Compose.FrPostM.HalfMT
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPostM

variable {L2 : ConLecheX86.Model.Lim2}
variable [XHost]

/-- The id maps' three u32 arrays at their image's bases and the hoist view's cells: the kept group where the levels' map is whole (`whole`). -/
def XTo (H : F2.Prove.F10.Prep.HoistSpec) (S : BitVec 64) (ids : ConLecheX86.Prove.F1.Apply.IdImg)
    (hi : H.Img) : SepProp :=
  ConLecheX86.Prove.Store.pointsToWords32 ids.nm.base ids.nm.cells ∗
    ConLecheX86.Prove.Store.pointsToWords32 ids.lv.base ids.lv.cells ∗
    ConLecheX86.Prove.Store.pointsToWords32 ids.ex.base ids.ex.cells ∗ H.cells S hi

/-- **What `cells_halfT` keeps of the post**: the id maps' three u32 arrays at their image's bases, the masks of the expressions, which stand in front of the expressions' map, on the
place that the levels' map has given away (written with `pointsToWords32` as `IdCells` is), and the hoist view's cells at `S`. -/
def XT (H : F2.Prove.F10.Prep.HoistSpec) (S : BitVec 64) (ids : ConLecheX86.Prove.F1.Apply.IdImg)
    (hi : H.Img) : SepProp :=
  ConLecheX86.Prove.Store.pointsToWords32 ids.nm.base ids.nm.cells ∗
    ConLecheX86.Prove.Store.pointsToWords32 ids.lv.base ids.lv.cells ∗
    ConLecheX86.Prove.Store.pointsToWords32 ids.ex.base ids.ex.cells ∗
    ConLecheX86.Prove.Store.pointsToWords32 (ConLecheX86.Prove.F1.Apply.xmB ids.ex.base) ids.exm ∗ H.cells S hi

/-- The image with the levels' map whole: the masks' words are its tail. -/
def whole (ids : ConLecheX86.Prove.F1.Apply.IdImg) : ConLecheX86.Prove.F1.Apply.IdImg := { ids with lv := { ids.lv with cells := ids.lv.cells ++ ids.exm } }

omit [XHost] in
/-- **The way back**: behind the reading the masks of the expressions are the tail of the levels' map again. -/
theorem xt_whole {H : F2.Prove.F10.Prep.HoistSpec} {S : BitVec 64} {ids : ConLecheX86.Prove.F1.Apply.IdImg} {hi : H.Img} (hl : ids.lv.cells.length = ids.cap)
    (hx : ids.exm.length = ids.xl) (hat : ids.xl ≠ 0 → ConLecheX86.Prove.F1.Apply.xmB ids.ex.base = ids.lv.base + BitVec.ofNat 64 (4 * ids.cap)) :
    XT H S ids hi = XTo H S (whole ids) hi := by
  have h : ConLecheX86.Prove.Store.pointsToWords32 ids.lv.base (ids.lv.cells ++ ids.exm) =
      (ConLecheX86.Prove.Store.pointsToWords32 ids.lv.base ids.lv.cells ∗ ConLecheX86.Prove.Store.pointsToWords32 (ConLecheX86.Prove.F1.Apply.xmB ids.ex.base) ids.exm) := by
    rw [ConLecheX86.Prove.Store.pointsToWords32_append, hl]
    by_cases h0 : ids.xl = 0
    · rw [List.eq_nil_of_length_eq_zero (hx.trans h0)]; rfl
    · rw [hat h0]
  show _ = (_ ∗ ConLecheX86.Prove.Store.pointsToWords32 ids.lv.base (ids.lv.cells ++ ids.exm) ∗ _ ∗ _)
  rw [h]; unfold XT; ac_rfl

end ConLecheX86.F2.Compose.FrPostM.HalfMT
