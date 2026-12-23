import ConLecheX86.Compose.FrPost.Half
import ConLecheX86.Prove.View.EntryCellsM
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Compose.FrPost.PureWM
import ConLecheX86.Compose.FrPost.CellsM
import ConLecheX86.F2.Compose.OuterF11M
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.F2.Compose.FrPost.PostJ
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.Prove.PinsC16.Compose.FrPost.PinsCells
import ConLecheX86.Prove.F1.PgViewC
import ConLecheX86.Compose.FrPost.PinsCellsC16M
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterF11
import ConLecheX86.F2.Compose.OuterFront
import ConLecheX86.F2.Compose.OuterPins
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
import ConLecheX86.Compose.FrPost.HalfM
import ConLecheX86.F2.Compose.FrPost.CellsM
import ConLecheX86.F2.Compose.FrPost.FrameM
import ConLecheX86.F2.Prove.View.EntryCellsM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at')
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full small full_is)
open ConLecheX86.Prove.F0.LayoutM (lgPairM lgSideM)
open ConLecheX86.F2.Prove.F0.LayoutM (lgXM)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3)
open ConLecheX86.F2.Prove.View.EntryCellsM (keptWords keptAreas keptEntry keptCells_entry)
open ConLecheX86.Model (Store)
open ConLecheX86.Model.Pins (pnInit pinsOfBuf)
open ConLecheX86.Prove.Store (StoreImg2 StoreTImg StoreCells2)
open ConLecheX86.Prove.F9.IfaceWhole (EnvCellsR)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St DG topW)
open ConLecheX86.F2.Compose.FrPost.FrameM (envEntryM)
open ConLecheX86.F2.Compose.FrPost.CellsM (ibEntryM)

namespace ConLecheX86.F2.Compose.FrPostM
open_if_ns ConLecheX86.Compose.FrPostM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPostM

variable {L2 : ConLecheX86.Model.Lim2}
variable [XHost]

/-! ## Part 2: the kept group of the split is the view's kept cells, over the map -/

/-! ## Part 3: the composed outer and the entry ghost, over the map -/

def outerM (M : LMap) : F2.Prove.F9.IfaceWhole.Outer L2 where
  O := ConLecheX86.Compose.OuterF11.IbG
  cells := F2.Compose.OuterF11M.cells M
  grows := F2.Compose.OuterF11.grows
  grows_refl := F2.Compose.OuterF11.grows_refl
  grows_trans h1 h2 := F2.Compose.OuterF11.grows_trans h1 h2

abbrev OFM (M : LMap) (L : Nat) : F2.Prove.F9.IfaceWhole.Outer L2 :=
  F2.Compose.OuterAll.prod
    (F2.Compose.OuterAll.C16.theOuter (outerM M) F2.Compose.OuterFront.outer)
    (F2.Compose.OuterCap.capOuterM M L)

def g0OfM (M : LMap) (L : Nat) (S : BitVec 64) (inl : Nat) (st : ConLecheX86.Model.Store)
    (img : ConLecheX86.Prove.Store.StoreImg2) (tv : ConLecheX86.Prove.Store.StoreTImg)
    (lsp : List (BitVec 64)) (hs : List (BitVec 32))
    (wi : ConLecheX86.Prove.F1.PgView.LImg)
    (pins : BitVec 64) (l : ConLecheX86.Prove.Kept.LImg)
    (li : ConLecheX86.Prove.F5.Read.LbvImg) (mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg)
    (cg : ConLecheX86.Compose.OuterCap.CapG) :
    F2.Prove.F9.IfaceWhole.DG (OFM (L2 := L2) M L) :=
  ⟨wEntryM M S img tv hs st inl (ConLecheX86.Prove.F10.BiInit.boolW hs 67)
      (ConLecheX86.Prove.F10.BiInit.boolW hs 68) lsp l li mi,
    wi.c.slim, wi.c.fuel.toNat,
    ((ConLecheX86.Compose.FrPost.C16.pinsEntry S pins wi.sbase wi.sbuf M.cStrbuf,
      (ConLecheX86.F2.Compose.FrPost.CellsM.ibEntryM M S, emp)),
      cg)⟩

/-! ## Part 4: the entry's kept logs, and the view at the entry ghost, over the map -/

end ConLecheX86.F2.Compose.FrPostM
