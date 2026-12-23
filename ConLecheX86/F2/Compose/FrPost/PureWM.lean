import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutMapInit
import ConLecheX86.Prove.View.InitEnvOK
import ConLecheX86.Prove.View.EntryInit
import ConLecheX86.Compose.FrPost.Frame
import ConLecheX86.Prove.View.EntryCells
import ConLecheX86.Prove.F9.IfaceWhole
import ConLecheX86.Compose.FrPost.FrameM
import ConLecheX86.Prove.F9.ClEnvGeomM
import ConLecheX86.Prove.View.EntryCellsM
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutCellsM
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelInit
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Model2.Memo2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Core2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F0.LayoutFacts
import ConLecheX86.Prove.F0.LayoutFactsM
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutMapInit
import ConLecheX86.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Compose.FrPost.FrameM
import ConLecheX86.F2.Prove.View.EntryCellsM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Model (RState Store EnvV EnvT Wk WkOK EnvOK Handle Slot MemoSet Memo)
open ConLeche (Env)
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.View
open_if_ns ConLecheX86.F2.Prove.View
open ConLecheX86.Prove.F0.Layout
open_if_ns ConLecheX86.F2.Prove.F0.Layout
open ConLecheX86.Prove.F0.LayoutMap
open_if_ns ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.F2.Prove.F0.LayoutM (wr_areaM)
open ConLecheX86.F2.Compose.FrPost.FrameM (envEntryM)
open ConLecheX86.Prove.F9.ClEnvGeomM (eb_geom_le_of_layout ob_geom_of_layout rb_geom_of_layout)

namespace ConLecheX86.F2.Compose.FrPostM
open_if_ns ConLecheX86.Compose.FrPostM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPostM

/-! ## The two geometric facts over the map -/

/-! ## The entry's environment image over the map -/

variable [XHost]

/-! ## The whole image at the entry, over the map -/

def wEntryM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (W : BitVec 64) (img : StoreImg2) (tv : StoreTImg) (hs : List (BitVec 32))
    (st : Store) (inl : Nat) (bt bf : BitVec 64) (lsp : List (BitVec 64))
    (l : ConLecheX86.Prove.Kept.LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) (mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    F2.Prove.View.WholeImg where
  img := img
  tv := tv
  env := envEntryM M W
  kept := ConLecheX86.F2.Prove.View.EntryCellsM.keptEntry M W (initAt M st inl).xLog (initAt M st inl).pairLog
    (initAt M st inl).sideLog (ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M inl) (ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M inl)
    bt bf lsp l li mi
  hs := hs

/-! ## The whole image's access facts at the entry, over the map -/

/-! ## The whole image's representation fact at the entry, over the map -/

/-! ## `PureW` at the entry ghost, over the map -/

/-! ## `KeptMore M` discharged from the entry store's facts, over the map -/

end ConLecheX86.F2.Compose.FrPostM
