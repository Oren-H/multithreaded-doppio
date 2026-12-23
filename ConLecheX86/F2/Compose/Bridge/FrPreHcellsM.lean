import ConLecheX86.Compose.Bridge.FrPreHcellsM
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.Prove.F10.FrMainPure
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.ClPartsEL
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Compose.Bridge.FrPreHcells
import ConLecheX86.M1.Layout
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Model.Prep ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.Prove.F1.Decl
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F10.Hoist (HImg HCells HAcc depsA depsBytes)
open ConLecheX86.F2.Prove.F10.Hoist (hoistV)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK GrantAcc zbytes padOf padOf_lt wr_from wr_at)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is mapOf_full)
open ConLecheX86.Model.Layout (W_S S_HOISTIX_BASE)
open ConLecheX86.F2.Model.Layout (W_END W_SMALL_MIN)
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas zeroAreas_single at')
open_if_ns ConLecheX86.F2.Prove.F0.LayoutMap

namespace ConLecheX86.F2.Compose.Bridge.FrPreHcellsM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge
open ConLecheX86.Compose.Bridge.FrPreHcellsM (hiW)

/-! ## The ghost and the facts over the map -/

/-- **The ghost of the hoist area of a call**, over the map the layout chose: `hiW (mapOf a) (Wof a)`. -/
def hiOf (a : CallArgs) : HImg := hiW (mapOf a).toLMap (Wof a)

variable [XHost]

/-- **The access facts of the hoist view, for the ghost `hiOf a`**, over the map: from the work region's write
grant, `BootOK a`, `ELM.ElOK a` and `RdOK depsA 120`. -/
theorem hacc_of (a : CallArgs) (hb : BootOK a) (hok : ElOK a)
    (hw : WrOK a.work a.wlen) (hdeps : RdOK depsA 120) : hoistV.acc (Wof a) (hiOf a) := by
  have hM := mapOf_is hok
  have hle := hM.ok.endB_le
  have hH : (mapOf a).hoistix + (mapOf a).cHoistix ≤ (mapOf a).endB :=
    hM.ok.inside ((mapOf a).hoistix, (mapOf a).cHoistix)
      (by simp only [areas, topAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have hok' : W_SMALL_MIN ≤ a.wlen - (padOf a.work).toNat := hok
  have h0 : 0 < W_SMALL_MIN := by decide
  have hwF : WrOK (Wof a) (Lof a) := wr_from a.work hw (by omega)
  refine ⟨?_, hdeps⟩
  show WrOK (Wof a + BitVec.ofNat 64 (mapOf a).hoistix) (List.replicate (mapOf a).cHoistix 0#8).length
  rw [List.length_replicate]
  exact wr_at hwF (mapOf a).hoistix (mapOf a).cHoistix (by omega) rfl

/-- **`hacc_of` from the premises `FrSide.fr_acc` gives**, over the map (`BootOK a`, `ELM.ElOK a`,
`GrantAcc code ro k0 k1 a`); `RdOK depsA 120` stays an input. -/
theorem hacc_of_grant {code ro : Program} {k0 k1 : Nat} (a : CallArgs) (hb : BootOK a)
    (hok : ElOK a) (hg : GrantAcc code ro k0 k1 a) (hdeps : RdOK depsA 120) :
    hoistV.acc (Wof a) (hiOf a) :=
  hacc_of a hb hok hg.2.2.2.1 hdeps

/-- **`hacc_of_grant` in `fr_acc`'s premise order, for any ghost equal to `hiOf a`**, over the map. -/
theorem hacc_of_eq {code ro : Program} {k0 k1 : Nat} (a : CallArgs) (hok : ElOK a) (hb : BootOK a)
    (_hs : SliceOk a.work a.wlen) (hg : GrantAcc code ro k0 k1 a) {hi : hoistV.Img} (hhi : hi = hiOf a)
    (hdeps : RdOK depsA 120) : hoistV.acc (Wof a) hi :=
  hhi ▸ hacc_of_grant a hb hok hg hdeps

end ConLecheX86.F2.Compose.Bridge.FrPreHcellsM
