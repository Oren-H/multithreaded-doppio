import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Values.ArmsGeo
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.Hand.F2.Compose.Values.ArmsGeoR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR

open Kraken.X64

open ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Values.ArmsGeoM

variable [X86WP.XHost]

abbrev TG (i0 : StoreTImg) : Tables2 := ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)

section GeoM

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.Arms (ArmsI ArmsIR reducePinC reducePinCR)
open ConLecheX86.F2.Prove.F9.PinsC (natOpXC natOpXCR divModXC divModXCR defeqDC defeqDCR inferDC inferDCR)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer IfaceWholeLaws IfaceWholeLawsR DG GrowsW LoOKW)
open ConLecheX86.F2.Prove.View (wTGeom)
open ConLecheX86.F2.Compose.Values.ArmsGeo (restrictLo restrictLoR natOp_restrict natOp_restrictR reducePin_restrict reducePin_restrictR defeqDC_restrict defeqDC_restrictR
  inferDC_restrictR wTGeom_trans wTGeom_refl)

variable (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader}
  {room : Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

/-- The geometry `i0` of the other tables holds of a layout. -/
def GeoAtM (i0 : StoreTImg) (g : (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).G) : Prop :=
  wTGeom i0 (show DG O from g).w.tv

theorem geoAt_growsM (i0 : StoreTImg) :
    ∀ σ g σ' g', (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).Grows σ g σ' g' → GeoAtM M O L i0 g →
      GeoAtM M O L i0 g' := by
  intro σ g σ' g' hg h
  change GrowsW O σ g σ' g' at hg
  exact wTGeom_trans h hg.2.2.2.2.2.2.2.2.1

/-- **The per-map arms view with the geometry `i0` of the store's other tables in its `LoOK`**. -/
noncomputable abbrev armsGeoM (i0 : StoreTImg) : ArmsIR :=
  restrictLoR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) (GeoAtM M O L i0) (geoAt_growsM M O L i0)

theorem armsGeoM_lo (i0 : StoreTImg) (g : DG O) (lo : BitVec 64) :
    (armsGeoM M O L i0).LoOK g lo = (LoOKW O g lo ∧ wTGeom i0 g.w.tv) := rfl

theorem geo_allM (g : (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).G) : ∃ i0, GeoAtM M O L i0 g :=
  ⟨(show DG O from g).w.tv, wTGeom_refl _⟩

/-- **`nat_op_certify` at the per-map `armsWhole`** from its values at every `armsGeo`. -/
theorem natOp_geo {d : Nat} {e : Int64} (h : ∀ i0, (natOpXCR (armsGeoM M O L i0)).Meets d e) :
    (natOpXCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets d e :=
  natOp_restrictR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) (GeoAtM M O L) (geoAt_growsM M O L)
    (geo_allM M O L) h

/-- **`reduce_pin` at the per-map `armsWhole`** from its values at every `armsGeo`. -/
theorem reducePin_geo {d : Nat} {e : Int64} (h : ∀ i0, (reducePinCR (armsGeoM M O L i0)).Meets d e) :
    (reducePinCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets d e :=
  reducePin_restrictR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) (GeoAtM M O L) (geoAt_growsM M O L)
    (geo_allM M O L) h

/-- **`defeq` at `armsGeo`** from its value at the per-map `armsWhole`. -/
theorem defeqDC_geo (i0 : StoreTImg) {d : Nat} {e : Int64}
    (h : (defeqDCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets d e) :
    (defeqDCR (armsGeoM M O L i0)).Meets d e :=
  defeqDC_restrictR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) (GeoAtM M O L i0) (geoAt_growsM M O L i0) h

/-- **`infer` at `armsGeo`** from its value at the per-map `armsWhole`. -/
theorem inferDC_geo (i0 : StoreTImg) {d : Nat} {e : Int64}
    (h : (inferDCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets d e) :
    (inferDCR (armsGeoM M O L i0)).Meets d e :=
  inferDC_restrictR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) (GeoAtM M O L i0) (geoAt_growsM M O L i0) h

end GeoM

end ConLecheX86.F2.Compose.Values.ArmsGeoM
