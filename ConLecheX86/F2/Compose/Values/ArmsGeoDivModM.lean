import ConLecheX86.F2.Compose.Values.ArmsGeo
import ConLecheX86.F2.Compose.Values.ArmsGeoM
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Compose.Values.ArmsGeoR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR

open Kraken.X64

namespace ConLecheX86.F2.Compose.Values.ArmsGeoDivModM

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.PinsC (divModXC divModXCR defeqDC defeqDCR inferDC inferDCR)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Compose.Values.ArmsGeo (divMod_restrict divMod_restrictR)

export ConLecheX86.F2.Compose.Values.ArmsGeoM
  (GeoAtM geoAt_growsM armsGeoM armsGeoM_lo geo_allM)

variable [XHost]

section GeoM

variable (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader}
  {room : Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

/-- **`div_mod_pin` at `armsWhole M O L`** from its values at every geometry `i0`. -/
theorem divMod_geoM {d : Nat} {e : Int64}
    (h : ∀ i0, (divModXCR (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0)).Meets d e) :
    (divModXCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets d e :=
  divMod_restrictR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)
    (ConLecheX86.F2.Compose.Values.ArmsGeoM.GeoAtM M O L)
    (ConLecheX86.F2.Compose.Values.ArmsGeoM.geoAt_growsM M O L)
    (ConLecheX86.F2.Compose.Values.ArmsGeoM.geo_allM M O L) h

theorem defeqDC_geoM (i0 : StoreTImg) {d : Nat} {e : Int64}
    (h : (defeqDCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets d e) :
    (defeqDCR (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0)).Meets d e :=
  ConLecheX86.F2.Compose.Values.ArmsGeoM.defeqDC_geo M O L i0 h

theorem inferDC_geoM (i0 : StoreTImg) {d : Nat} {e : Int64}
    (h : (inferDCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets d e) :
    (inferDCR (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0)).Meets d e :=
  ConLecheX86.F2.Compose.Values.ArmsGeoM.inferDC_geo M O L i0 h

end GeoM

end ConLecheX86.F2.Compose.Values.ArmsGeoDivModM
