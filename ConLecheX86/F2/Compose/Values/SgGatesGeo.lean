import ConLecheX86.F2.Compose.Values.F9PinsCompM
import ConLecheX86.F2.Prove.F9.Sg.GatesIface

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms (ArmsIR AArgsR RecK)
open ConLecheX86.F2.Prove.F9.Sg (strCertPinA ofListGateA)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer IfaceWholeLawsR DG)
open ConLecheX86.Compose.Values.ArmsGeo (meets_of_family)
open ConLecheX86.F2.Compose.Values.ArmsGeo (restrictLoR toRR)
open ConLecheX86.F2.Compose.Values.ArmsGeoM (armsGeoM)
open ConLecheX86.F2.Compose.Values.F9PinsCompM.C16 (AtAreaM atAreaM_grows atAreaM_all AAM)

namespace ConLecheX86.F2.Compose.Values.SgGatesGeo

variable [XHost]

section Restrict

variable (A : ArmsIR) {ι : Type} (Gk : ι → A.G → Prop)
  (hk : ∀ i σ g σ' g', A.Grows σ g σ' g' → Gk i g → Gk i g') (hall : ∀ g, ∃ i, Gk i g)

include hall in
/-- **`of_list_gate` at `A`** from its values at every restriction. -/
theorem ofListGate_restrict {d : Nat} {e : Int64} (h : ∀ i, (ofListGateA (restrictLoR A (Gk i) (hk i))).Meets d e) :
    (ofListGateA A).Meets d e :=
  meets_of_family (fun i => ofListGateA (restrictLoR A (Gk i) (hk i))) (fun i => toRR A (Gk i) (hk i))
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ hs => hs)
    (fun x t hx => by
      obtain ⟨i, hi⟩ := hall x.g
      exact ⟨i, hx.1, hx.2.1, hx.2.2.1, ⟨hx.2.2.2.1, hi⟩, hx.2.2.2.2⟩)
    (fun _ _ _ hs => hs) h

end Restrict

section Whole

variable (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader}
  {room : Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (area : DG O → BitVec 64)
  (hkeep : ∀ i0 σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
    area (show DG O from g) = area (show DG O from g'))

/-- **`of_list_gate` at the composition's view** from its values at every geometry and pins area. -/
theorem ofListGate_whole {d : Nat} {e : Int64}
    (h : ∀ i0 W, (ofListGateA (AAM M O L area i0 W (hkeep i0))).Meets d e) :
    (ofListGateA (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets d e :=
  ofListGate_restrict (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)
    (ConLecheX86.F2.Compose.Values.ArmsGeoM.GeoAtM M O L)
    (ConLecheX86.F2.Compose.Values.ArmsGeoM.geoAt_growsM M O L)
    (ConLecheX86.F2.Compose.Values.ArmsGeoM.geo_allM M O L) fun i0 =>
      ofListGate_restrict (armsGeoM M O L i0) (fun W => AtAreaM M O L area i0 W)
        (fun W => atAreaM_grows M O L area i0 W (hkeep i0)) (atAreaM_all M O L area i0) (h i0)

end Whole

end ConLecheX86.F2.Compose.Values.SgGatesGeo
