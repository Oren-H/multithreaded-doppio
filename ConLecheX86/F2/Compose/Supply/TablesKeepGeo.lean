import ConLecheX86.F2.Compose.Supply.TablesKeepFrV
import ConLecheX86.F2.Compose.Bridge.LimbT
import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.F2.Prove.F10.TabsGeo
import ConLecheX86.F2.Prove.Store.StoreTables

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Supply.TablesKeepGeo

variable [X86WP.XHost]

theorem tablesKeep_front (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) :
    TablesKeep2 (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V :=
  ConLecheX86.F2.Compose.Bridge.limbT_keep storeT2_keep _ _

/-- **The hot makers keep `T.V`** at `T := tabsWithOk (frontT M) (geoP M i0)`: the front's tables by `tablesKeep_front`, the places
unchanged. -/
theorem tablesKeep_geoV (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img) :
    TablesKeep2 (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M) (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)).V where
  app := fun hmk hok hok' hgr hv => ⟨(tablesKeep_front M).app hmk hok hok' hgr hv.1, hv.2⟩
  lam := fun hmk hok hok' hgr hv => ⟨(tablesKeep_front M).lam hmk hok hok' hgr hv.1, hv.2⟩
  pi := fun hmk hok hok' hgr hv => ⟨(tablesKeep_front M).pi hmk hok hok' hgr hv.1, hv.2⟩

theorem tablesKeep_geo (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img) :
    TablesKeep2 (ConLecheX86.F2.Prove.F10.FrMain.frV (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M) (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0))) :=
  ConLecheX86.F2.Compose.Supply.TK.tablesKeep_frV_of (tablesKeep_geoV M i0)

end ConLecheX86.F2.Compose.Supply.TablesKeepGeo
