import ConLecheX86.Prove.Env.Halves
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.F9.ClCheckCapSmall
import ConLecheX86.Prove.F1.IdMaps
import ConLecheX86.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.FrPost.HalfMT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.OuterF11
import ConLecheX86.F2.Compose.OuterF11M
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
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ClCheckCapSmall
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
import ConLecheX86.Compose.Supply.PartCarve
import ConLecheX86.F2.Compose.Supply.TopRoom

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.FrPostM.HalfMT (XT)
open ConLecheX86.Prove.F10.HoistC16 (HImg HCells depsA depsBytes)
open ConLecheX86.F2.Prove.F10.HoistRoom (hoistV)

namespace ConLecheX86.F2.Compose.Supply.PartCarve
open_if_ns ConLecheX86.Compose.Supply.PartCarve
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Supply

variable [XHost]

theorem carve_of_kept (M : LMap) (S B : BitVec 64)
    (ids : ConLecheX86.Prove.F1.Apply.IdImg) (hi : HImg)
    (hnm : ids.nm.base = B + BitVec.ofNat 64 (4 * M.arenaLimit))
    (hlv : ids.lv.base = ids.nm.base + BitVec.ofNat 64 (4 * ids.nm.cells.length))
    (hex : ids.ex.base =
      ids.nm.base + BitVec.ofNat 64 (4 * ids.nm.cells.length + 4 * ids.lv.cells.length))
    (hhb : hi.hb = ids.nm.base +
      BitVec.ofNat 64 (4 * ids.nm.cells.length + 4 * ids.lv.cells.length + 4 * ids.ex.cells.length))
    (nb : Nat) (hb : hi.area.length = 4 * nb)
    (hsum : ids.nm.cells.length + (ids.lv.cells.length + (ids.ex.cells.length + nb)) =
      M.arenaWords - M.arenaLimit) :
    XT hoistV S ids hi ⊢ F2.Prove.F9.ClCheckCap.topRoom M S B ∗ anyHeap := by
  have hx : XT hoistV S ids hi =
      ((ids.nm.base ↦₃₂* ids.nm.cells) ∗ ((ids.lv.base ↦₃₂* ids.lv.cells) ∗
        ((ids.ex.base ↦₃₂* ids.ex.cells) ∗ (((S + 1608#64) ↦₆₄ hi.hb) ∗
          (((S + 2160#64) ↦₆₄ BitVec.ofNat 64 hi.hx) ∗
            ((hi.hb ↦ₛ hi.area) ∗ (depsA ↦ᵣ depsBytes))))))) := by
    unfold XT
    simp only [ConLecheX86.Compose.Supply.PartCarve.ptw32_eq]
    rfl
  rw [hx]
  refine entails_trans (Entails.of_eq (ConLecheX86.Compose.Supply.PartCarve.carve_perm _ _ _ _ _ _ _)) ?_
  exact sepConj_mono
    (ConLecheX86.F2.Compose.Supply.TopRoom.topRoom_of_kept M S B ids hi hnm hlv hex hhb nb hb hsum)
    (entails_anyHeap _)

end ConLecheX86.F2.Compose.Supply.PartCarve
