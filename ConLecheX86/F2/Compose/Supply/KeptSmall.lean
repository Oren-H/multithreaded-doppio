import ConLecheX86.F2.Compose.Supply.PartCarve
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.Bridge.FrPreIdsImg
import ConLecheX86.F2.Compose.Bridge.FrPreHcellsC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.Prove.F0.LayoutCells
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
import ConLecheX86.F2.Compose.FrPost.HalfMT

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap small smArenaWords smArenaLimit smIdmap smHoistRoom smHoist_end)
open ConLecheX86.Prove.F1.Apply (IdImg)
open ConLecheX86.Prove.F10.HoistC16 (HImg)
open ConLecheX86.F2.Prove.F10.HoistRoom (hoistV)
open ConLecheX86.F2.Compose.FrPostM.HalfMT (XT XTo whole xt_whole)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf)

namespace ConLecheX86.F2.Compose.Supply.KeptSmall
open_if_ns ConLecheX86.Compose.Supply.KeptSmall
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Supply

variable [XHost]

set_option maxRecDepth 100000 in
theorem kept_small (a : CallArgs) (L : Nat) (hM : mapOf a = small L) (hL : W_SMALL_MIN ≤ L)
    (ids : IdImg) (hi : HImg)
    (hk : ConLecheX86.Prove.Twin.IdKeepW
      (ConLecheX86.F2.Compose.Bridge.FrPreIdsM.idsImg0 (mapOf a) (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM (mapOf a) a.b.size)) ids)
    (hh : F2.Prove.F10.PrepTwinC16.hiKeep16
      (ConLecheX86.F2.Compose.Bridge.FrPreHcellsC16.hiOf a) hi)
    (ln : ids.nm.cells.length = ids.cap + ids.xl) (ll : ids.lv.cells.length = ids.cap)
    (le : ids.ex.cells.length = ids.cap + ids.xl) (lx : ids.exm.length = ids.xl)
    (h0 : (ConLecheX86.F2.Compose.Bridge.FrPreIdsM.idsImg0 (mapOf a) (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM (mapOf a) a.b.size)).cap +
      (ConLecheX86.F2.Compose.Bridge.FrPreIdsM.idsImg0 (mapOf a) (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM (mapOf a) a.b.size)).xl = (mapOf a).cIdmap)
    (ho : ConLecheX86.Prove.F1.Apply.OffAcc ids) :
    XT hoistV (Wof a) ids hi ⊢
      F2.Prove.F9.ClCheckCap.topRoom (mapOf a) (Wof a)
        (F2.Prove.F9.ClCheck.ELM.B a) ∗ anyHeap := by
  have hend := (smHoist_end hL).1
  have hcap : ids.cap + ids.xl = smIdmap L := by
    rw [hk.places, h0, hM]; rfl
  have hn : ids.nm.cells.length = smIdmap L := by rw [ln, hcap]
  have hl : (whole ids).lv.cells.length = smIdmap L := by
    show (ids.lv.cells ++ ids.exm).length = _
    rw [List.length_append, ll, lx, hcap]
  have he : ids.ex.cells.length = smIdmap L := by rw [le, hcap]
  have bnm : ids.nm.base = at' (Wof a) (W_ARENA_SM + 4 * smArenaLimit L) := by
    rw [hk.nm]; show at' (Wof a) (mapOf a).nmap = _; rw [hM]; rfl
  have blv : ids.lv.base = at' (Wof a) (W_ARENA_SM + 4 * smArenaLimit L + 4 * smIdmap L) := by
    rw [hk.lv]; show at' (Wof a) (mapOf a).lmap = _; rw [hM]; rfl
  have bex : ids.ex.base = at' (Wof a) (W_ARENA_SM + 4 * smArenaLimit L + 8 * smIdmap L) := by
    rw [hk.ex]; show at' (Wof a) (mapOf a).emap = _; rw [hM]; rfl
  have bhb : hi.hb = at' (Wof a) (W_ARENA_SM + 4 * smArenaLimit L + 12 * smIdmap L) := by
    rw [hh.1]; show at' (Wof a) (mapOf a).hoistix = _; rw [hM]; rfl
  have barea : hi.area.length = smHoistRoom L := by
    rw [hh.2.1]
    show (List.replicate (mapOf a).cHoistix (0#8)).length = _
    rw [List.length_replicate, hM]; rfl
  have h4 : smHoistRoom L = 4 * (smHoistRoom L / 4) := by omega
  have hdiff : (mapOf a).arenaWords - (mapOf a).arenaLimit = smArenaWords L - smArenaLimit L := by rw [hM]; rfl
  rw [show XT hoistV (Wof a) ids hi = XTo hoistV (Wof a) (whole ids) hi from xt_whole ll lx fun h => (ho h).1]
  refine PartCarve.carve_of_kept (mapOf a) (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) (whole ids) hi
    ?_ ?_ ?_ ?_ (smHoistRoom L / 4) ?_ ?_
  ·
    show ids.nm.base = _
    rw [bnm]
    show _ = (Wof a + BitVec.ofNat 64 (mapOf a).arena) + BitVec.ofNat 64 (4 * (mapOf a).arenaLimit)
    rw [hM]
    show _ = (Wof a + BitVec.ofNat 64 W_ARENA_SM) + BitVec.ofNat 64 (4 * smArenaLimit L)
    rw [ConLecheX86.Prove.F0.Layout.at'_add]
  · show ids.lv.base = ids.nm.base + BitVec.ofNat 64 (4 * ids.nm.cells.length)
    rw [blv, bnm, hn, ConLecheX86.Prove.F0.Layout.at'_add]
  · show ids.ex.base = ids.nm.base + BitVec.ofNat 64 (4 * ids.nm.cells.length + 4 * (whole ids).lv.cells.length)
    rw [bex, bnm, hn, hl, ConLecheX86.Prove.F0.Layout.at'_add,
      show 4 * smIdmap L + 4 * smIdmap L = 8 * smIdmap L by omega]
  · show hi.hb = ids.nm.base + BitVec.ofNat 64 (4 * ids.nm.cells.length + 4 * (whole ids).lv.cells.length + 4 * ids.ex.cells.length)
    rw [bhb, bnm, hn, hl, he, ConLecheX86.Prove.F0.Layout.at'_add,
      show 4 * smIdmap L + 4 * smIdmap L + 4 * smIdmap L = 12 * smIdmap L by omega]
  · rw [barea]; exact h4
  · show ids.nm.cells.length + ((whole ids).lv.cells.length + (ids.ex.cells.length + smHoistRoom L / 4)) = _
    rw [hn, hl, he, hdiff]; omega

theorem kept_full (M : LMap) (S B : BitVec 64) (ids : IdImg) (hi : HImg)
    (h : M.arenaWords = M.arenaLimit) :
    XT hoistV S ids hi ⊢ F2.Prove.F9.ClCheckCap.topRoom M S B ∗ anyHeap := by
  refine entails_trans (Entails.of_eq (emp_sepConj (XT hoistV S ids hi)).symm) ?_
  exact sepConj_mono (TopRoom.topRoom_of_emp M S B h) (entails_anyHeap _)

/-- **The carve at a call whose map is the full one.** -/
theorem kept_full_of (a : CallArgs) (hM : mapOf a = F2.Prove.F0.LayoutMap.full)
    (ids : IdImg) (hi : HImg) :
    XT hoistV (Wof a) ids hi ⊢
      F2.Prove.F9.ClCheckCap.topRoom (mapOf a) (Wof a)
        (F2.Prove.F9.ClCheck.ELM.B a) ∗ anyHeap := by
  refine kept_full (mapOf a) (Wof a) (F2.Prove.F9.ClCheck.ELM.B a) ids hi ?_
  rw [hM]
  rfl

end ConLecheX86.F2.Compose.Supply.KeptSmall
