import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.F2.Prove.F10.BiInit.Defs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.F2.Prove.F10.FrMainC16.Keep

open ConLecheX86.F2.Prove.F10.BiInit (BiTabs)

/-- **`T` with `P` added to its view's predicate** (same image type, cells and access facts; FLAG's keep from
`T`'s, the image of the other tables being unchanged). -/
def tabsWithOk (T : BiTabs) (P : T.V.Img → Prop) : BiTabs where
  V := { T.V with ok := fun st img vi => T.V.ok st img vi ∧ P vi }
  flag := fun hn hok hv => ⟨T.flag hn hok hv.1, hv.2⟩

variable [XHost]

/-- The geometry of the store's other tables, kept from `i0` (`wTGeom`: the bvar table's base, T_GEN's base and log
size). -/
def geoP (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) :
    (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img →
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img → Prop :=
  fun i0 v => ConLecheX86.F2.Prove.View.wTGeom i0.1 v.1

theorem geoP_refl (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (v : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img) : geoP M v v :=
  ⟨rfl, rfl, rfl⟩

end ConLecheX86.F2.Prove.F10.FrMainC16.Keep
