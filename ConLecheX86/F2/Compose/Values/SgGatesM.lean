import ConLecheX86.F2.Compose.Values.SgLoopM
import ConLecheX86.F2.Compose.Values.SgGatesOf
import ConLecheX86.F2.Compose.Values.SgRestrict
import ConLecheX86.F2.Compose.Values.SgTopKeep
import ConLecheX86.F2.Compose.Values.SgLitByteLaw
import ConLecheX86.F2.Prove.F9.Sg.DeclGateModel

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.PinsC (PinsCIR defeqDCR inferDCR)
open ConLecheX86.F2.Prove.F9.PinsC.C16 (PinsVIR)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer IfaceWholeLawsR DG)
open ConLecheX86.F2.Prove.F9.Sg
open ConLecheX86.F2.Compose.Values.ArmsGeoM (armsGeoM)
open ConLecheX86.F2.Compose.Values.F9PinsCompM.C16
open ConLecheX86.Prove.F9.ArmX (kindXC gateXC)

namespace ConLecheX86.F2.Compose.Values.SgGatesOf

variable [XHost]

/-- **The places of the gates' own code in the host.** -/
structure GatePlaces : Prop where
  strEnv : ∃ k, XInfixAt ConLecheX86.F2.Prove.F9.Sg.StrEnv.code k
  strCertPin : ∃ k, XInfixAt ConLecheX86.F2.Prove.F9.Sg.StrPin.code k
  ofList : ∃ k, XInfixAt ConLecheX86.F2.Prove.F9.Sg.OfList.code k
  declStores : ∃ k, XInfixAt ConLecheX86.F2.Prove.F9.Sg.DeclStores.code k
  declGate : ∃ k, XInfixAt ConLecheX86.F2.Prove.F9.Sg.DeclGate.code k
  natShape : ∃ k, XInfixAt ConLecheX86.Text.F2.fn.nat_shape k

section Whole

variable (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader}
  {room : Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

variable {M O L}

section Pins

variable (hPl : LoopPlaces) (hG : GatePlaces) (hCa : LoopCallees M O L) (hE : GateTests) (area : DG O → BitVec 64)
  (hkeep : ∀ i0 σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
    area (show DG O from g) = area (show DG O from g'))
  (hPC : ∀ (i0 : StoreTImg) (W : BitVec 64),
    PinsCIR (AAM M O L area i0 W (hkeep i0)) (ConLecheX86.F2.Compose.Values.F9PinsComp.C16.TC i0))
  (hPVI : ∀ (i0 : StoreTImg) (W : BitVec 64),
    PinsVIR (AAM M O L area i0 W (hkeep i0)) (ConLecheX86.F2.Compose.Values.F9PinsComp.C16.TC i0) W)

include hG hCa hE hPC in
/-- `sg_str_env` at every restriction. -/
theorem strEnv_AAM (i0 : StoreTImg) (W : BitVec 64) :
    (strEnvA (AAM M O L area i0 W (hkeep i0))).Meets 0 (Kraken.Labels.label! "sg_str_env") := by
  obtain ⟨_, h1⟩ := hG.strEnv
  obtain ⟨_, h2⟩ := hG.natShape
  exact strEnv_of h1 h2 (hPC i0 W) (laws_AAM M O L area i0 W (hkeep i0)) (atDecl_AAM M O L area i0 W (hkeep i0)) hE
    hCa.envFind

include hPl hG hCa hE hPC hPVI in
/-- `str_cert_pin` at every restriction. -/
theorem strCertPin_AAM (i0 : StoreTImg) (W : BitVec 64) :
    (strCertPinA (AAM M O L area i0 W (hkeep i0))).Meets 0 (Kraken.Labels.label! "str_cert_pin") := by
  obtain ⟨_, h1⟩ := hG.strCertPin
  exact strCertPin_of h1 (hPC i0 W) (laws_AAM M O L area i0 W (hkeep i0)) (atDecl_AAM M O L area i0 W (hkeep i0))
    (strEnv_AAM hG hCa hE area hkeep hPC i0 W) (loop_AAM hPl hCa area hkeep hPC hPVI i0 W)

include hPl hG hCa hE hPC hPVI in
/-- `of_list_gate` at every restriction. -/
theorem ofListGate_AAM (i0 : StoreTImg) (W : BitVec 64) :
    (ofListGateA (AAM M O L area i0 W (hkeep i0))).Meets 0 (Kraken.Labels.label! "of_list_gate") := by
  obtain ⟨_, h1⟩ := hG.ofList
  obtain ⟨_, h2⟩ := hG.natShape
  obtain ⟨_, h3⟩ := hPl.subst0
  exact ofListGate_of h1 h2 (hPC i0 W) (laws_AAM M O L area i0 W (hkeep i0))
    (atDecl_AAM M O L area i0 W (hkeep i0)) (fun _ _ _ _ hg => hg.1) hE hCa.envFind
    (substA_of (hPC i0 W) (laws_AAM M O L area i0 W (hkeep i0))
      (ConLecheX86.F2.Compose.Values.F9Pins.C16.substConst0_val (ConLecheX86.F2.Compose.Values.F9PinsComp.C16.TC i0) h3
        (ConLecheX86.F2.Compose.Bridge.dwT_keep (ConLecheX86.F2.Compose.Bridge.wTg_keep i0)) (fun _ _ _ h => h.2)
        (ConLecheX86.F2.Compose.Bridge.mkVC_dw (fun _ _ _ _ hm => ConLecheX86.F2.Compose.Bridge.dw_internE hm)
          (projOfNative_closed (ConLecheX86.F2.Compose.Bridge.genPartG i0) hCa.proj 0)) hCa.app))
    (defeqDC_AAM M O L area i0 W (hkeep i0) hCa.defeq) (strEnv_AAM hG hCa hE area hkeep hPC i0 W)
    (loop_AAM hPl hCa area hkeep hPC hPVI i0 W)

include hPl hG hCa hE hPC hPVI in
/-- **`of_list_gate` at the composition's arms view.** -/
theorem ofListGate_whole_of :
    (ofListGateA (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0
      (Kraken.Labels.label! "of_list_gate") :=
  ConLecheX86.F2.Compose.Values.SgGatesGeo.ofListGate_whole M O L area hkeep
    (ofListGate_AAM hPl hG hCa hE area hkeep hPC hPVI)

include hPl hG hCa hE hPC hPVI in
/-- **`decl_gate` at the interface of the composition's arms view.** -/
theorem declGate_whole_of (hM : GateModel (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L))
    (hK : (kindXC (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).toIface none).Meets 0
      (Kraken.Labels.label! "decl_kind")) :
    (gateXC (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).toIface).Meets 0
      (Kraken.Labels.label! "decl_gate") := by
  obtain ⟨_, h1⟩ := hG.declStores
  obtain ⟨_, h2⟩ := hG.declGate
  refine ConLecheX86.F2.Compose.Values.SgRestrict.gate_restrict (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)
    (ConLecheX86.F2.Compose.Values.ArmsGeoM.GeoAtM M O L)
    (ConLecheX86.F2.Compose.Values.ArmsGeoM.geoAt_growsM M O L)
    (ConLecheX86.F2.Compose.Values.ArmsGeoM.geo_allM M O L) fun i0 =>
      ConLecheX86.F2.Compose.Values.SgRestrict.gate_restrict (armsGeoM M O L i0) (fun W => AtAreaM M O L area i0 W)
        (fun W => atAreaM_grows M O L area i0 W (hkeep i0)) (atAreaM_all M O L area i0) fun W => ?_
  exact declGate_of (A := AAM M O L area i0 W (hkeep i0)) h1 h2 (hPC i0 W) (atDecl_AAM M O L area i0 W (hkeep i0))
    (fun _ _ _ _ hg => hg.1) (ConLecheX86.F2.Compose.Values.SgTopKeep.topKeep_whole M O L)
    (ConLecheX86.F2.Compose.Values.SgLitByte.litByte_whole M O L) ⟨hM.1, hM.2, hM.3, hM.4⟩ hE hCa.envFind
    (strCertPin_AAM hPl hG hCa hE area hkeep hPC hPVI i0 W)
    (ConLecheX86.F2.Compose.Values.SgRestrict.kind_restrict (armsGeoM M O L i0) _ _
      (ConLecheX86.F2.Compose.Values.SgRestrict.kind_restrict
        (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) _ _ hK))

end Pins

end Whole

end ConLecheX86.F2.Compose.Values.SgGatesOf
