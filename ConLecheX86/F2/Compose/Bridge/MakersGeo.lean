import ConLecheX86.F2.Compose.Bridge.GenPartGeo
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.B11Makers

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge.GeoLift

variable [XHost]

theorem mkLIMaxVC_geo (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img)
    (h : ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax")) (d : Nat) :
    (ConLecheX86.F2.Prove.Store.mkLIMaxVC
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
        (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)).V).Meets d (Kraken.Labels.label! "st_mk_limax") :=
  ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native (genPart_geo M i0) h

theorem mkNNumVC_geo (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img)
    (h : ConLecheX86.F2.Prove.Store.MkNNum.mkNNumC.Meets 0 (Kraken.Labels.label! "st_mk_nnum")) (d : Nat) :
    (ConLecheX86.F2.Prove.Store.mkNNumVC
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
        (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)).V).Meets d (Kraken.Labels.label! "st_mk_nnum") :=
  ConLecheX86.F2.Compose.Bridge.B11.mkNNumVC_of_native (genPart_geo M i0) h

theorem mkLetVC_geo (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img)
    (h : ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let")) (d : Nat) :
    (ConLecheX86.F2.Prove.Store.mkLetVC
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
        (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)).V).Meets d (Kraken.Labels.label! "st_mk_let") :=
  ConLecheX86.F2.Compose.Bridge.B11.mkLetVC_of_native (genPart_geo M i0) h

theorem mkProjVC_geo (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (i0 : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img)
    (h : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj")) (d : Nat) :
    (ConLecheX86.F2.Prove.Store.mkProjVC
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
        (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)).V).Meets d (Kraken.Labels.label! "st_mk_proj") :=
  ConLecheX86.F2.Compose.Bridge.B11.mkProjVC_of_native (genPart_geo M i0) h

end ConLecheX86.F2.Compose.Bridge.GeoLift
