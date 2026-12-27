import ConLecheX86.F2.Compose.Values.SgGatesOf
import ConLecheX86.F2.Compose.Values.SgRestrict
import ConLecheX86.F2.Compose.Values.SgTopKeep
import ConLecheX86.F2.Compose.Values.SgLitByteLaw
import ConLecheX86.F2.Compose.Values.ArmsGeoM
import ConLecheX86.F2.Prove.F9.Sg.DeclGateModel
import DoppioParAsm.Whole

/-!
# `rg_decl_gate` of a worker, at the release's view

The release proves its string gates at restrictions of the view: one for every geometry of the store's tables and every
place of the pinned constants' area. Here `rg_decl_gate` with the counter, beside the release's text, from the contracts of
the same callees at the same restrictions: this is `hgate` of `drvFold_whole`. The release proves those contracts
(`strCertPin_AAM` in `SgGatesM.lean`, and what `gateTests_at` and `loopCallees_at` in `SgGatesAt.lean` hold); here they are
hypotheses.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.PinsC (PinsCIR defeqDCR inferDCR)
open ConLecheX86.F2.Prove.F9.PinsC.C16 (PinsVIR)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer IfaceWholeLawsR DG)
open ConLecheX86.F2.Prove.F9.Sg
open ConLecheX86.F2.Compose.Values.ArmsGeoM (armsGeoM)
open ConLecheX86.Prove.F9.ArmX (kindXC gateXC)
open ConLecheX86.F2.Compose.Values.SgGatesOf
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.F2.Prove.F9.Arms ConLecheX86.F2.Prove.F9.Arms.WholeM
open ConLecheX86.F2.Prove.F9.IfaceWholeAt (ifaceWholeMapAtR initOf)
open ConLecheX86.F2.Prove.F9.IfaceWholeM (ifaceWholeR)
open ConLecheX86.F2.Prove.F9.FlushInst
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.ArmX (withTbl)
open ConLecheX86.F2.Prove.F9.FlushR (flushCR)

namespace Doppio.Par

section
variable [h : XHost] (E : Std.Rco Int64 → Prop) (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader}
  {room : Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

/-- The view with the geometry `i0` and the pinned constants' area at `W` (the release's `AAM`). -/
noncomputable def areaArms (area : DG O → BitVec 64) (i0 : StoreTImg) (W : BitVec 64)
    (hkeep : ∀ σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
      area (show DG O from g) = area (show DG O from g')) : ArmsIR :=
  ConLecheX86.F2.Compose.Values.ArmsGeo.restrictLoR (armsGeoM M O L i0) (fun g => area (show DG O from g) = W)
    (fun σ g σ' g' hg hw => (hkeep σ g σ' g' hg).symm.trans hw)

variable {M O L}

/-- **`rg_decl_gate` with the counter, beside the release's text, at the release's view.** -/
theorem declGate_wholeBeside
    -- the text
    {k : Nat} (hk : @XInfixAt (moreCode h E) GateR.code k)
    {T : StoreTImg → Tables2}
    -- the place of the pinned constants' area, and the release's view there
    (area : DG O → BitVec 64)
    (hkeep : ∀ i0 σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
      area (show DG O from g) = area (show DG O from g'))
    (hPC : ∀ (i0 : StoreTImg) (W : BitVec 64),
      PinsCIR (areaArms M O L area i0 W (hkeep i0)) (T i0))
    -- the release's contracts, at the release's host
    (hS : ∀ (i0 : StoreTImg) (W : BitVec 64), @Contract.Meets _ h (storesA (areaArms M O L area i0 W (hkeep i0))) 0
      (Kraken.Labels.label! "decl_stores_string"))
    (hC : ∀ (i0 : StoreTImg) (W : BitVec 64), @Contract.Meets _ h (strCertPinA (areaArms M O L area i0 W (hkeep i0))) 0
      (Kraken.Labels.label! "str_cert_pin"))
    (hT : @Contract.Meets _ h ConLecheX86.F2.Prove.Env.Tests.strTableC 0 (Kraken.Labels.label! "str_table_ok"))
    (hF : @Contract.Meets _ h ConLecheX86.F2.Prove.Env.envFindC 0 (Kraken.Labels.label! "env_find"))
    {f : ByteArray → ByteArray → Except Exit (DS (armsWhole M O L).C × List DeclH)}
    {hb : BasisStable (@ArmsIR.toIface (moreCode h E) (lift h E (armsWhole M O L) f)) (recordM3R L2)}
    (hK : @Contract.Meets _ (moreCode h E) (@kindXC (moreCode h E)
      (cntI (@ArmsIR.toIface (moreCode h E) (lift h E (armsWhole M O L) f)) (recordM3R L2) hb) none) 0
      (Kraken.Labels.label! "rg_decl_kind")) :
    @Contract.Meets _ (moreCode h E) (@gateXC (moreCode h E)
      (cntI (@ArmsIR.toIface (moreCode h E) (lift h E (armsWhole M O L) f)) (recordM3R L2) hb)) 0
      (Kraken.Labels.label! "rg_decl_gate") := by
  have hM : GateModel (armsWhole M O L) := gateModel_of (fun _ _ => rfl) (fun _ _ => rfl)
  refine @gateLift_restrict h E (armsWhole M O L) f (recordM3R L2) hb _
    (ConLecheX86.F2.Compose.Values.ArmsGeoM.GeoAtM M O L) (ConLecheX86.F2.Compose.Values.ArmsGeoM.geoAt_growsM M O L)
    (ConLecheX86.F2.Compose.Values.ArmsGeoM.geo_allM M O L) _ _ fun i0 =>
      @gateLift_restrict h E (armsGeoM M O L i0) f (recordM3R L2) hb _ (fun W g => area (show DG O from g) = W)
        (fun W σ g σ' g' hg hw => (hkeep i0 σ g σ' g' hg).symm.trans hw) (fun _ => ⟨_, rfl⟩) _ _ fun W => ?_
  exact @declGate_beside h E (areaArms M O L area i0 W (hkeep i0)) f (recordM3R L2) hb _ _ hk (hPC i0 W)
    (fun _ _ => rfl) (fun _ _ _ _ hg => hg.1)
    (ConLecheX86.F2.Compose.Values.SgTopKeep.topKeep_whole M O L)
    (ConLecheX86.F2.Compose.Values.SgLitByte.litByte_whole M O L) ⟨hM.1, hM.2, hM.3, hM.4⟩
    (ConLecheX86.Prove.F9.Pin.gN_wk .stringName) (ConLecheX86.Prove.F9.Pin.gN_wk .stringOfByteArrayName)
    (hS i0 W) (hC i0 W)
    (strTableA_of (hPC i0 W) hT) (findA_of (hPC i0 W) hF)
    (@kindLift_restrict h E (armsGeoM M O L i0) f (recordM3R L2) hb _ _ _ _ _
      (@kindLift_restrict h E (armsWhole M O L) f (recordM3R L2) hb _ _ _ _ _ hK))

end

/-- **`rg_drv_fold` with `lo` in the counter runs a worker's fold**: `drvFold_whole` with `rg_decl_gate` proved too. What is
left are the places of the four texts and what the release proves. -/
theorem drvFold_beside [h : XHost] (E : Std.Rco Int64 → Prop) (M : LMap) {L2 : Lim2} (F11 Front : @Outer h L2)
    (Lw : Nat) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) (DFA : DeclFacts2At M L2) (hGb : GateBelow L2)
    (hO : @OuterKeep h L2 (@theOuterCM h L2 F11 Front M Lw)) (hOw : @OuterWords h L2 (@theOuterCM h L2 F11 Front M Lw))
    -- the texts
    {k1 k2 k3 k4 : Nat} (hk1 : @XInfixAt (moreCode h E) kindCode k1)
    (hk2 : @XInfixAt (moreCode h E) GateR.code k2) (hk3 : @XInfixAt (moreCode h E) StepR.code k3)
    (hk4 : @XInfixAt (moreCode h E) FoldR.codeR k4)
    -- the release's contracts, at the release's host
    (ha : @Kind.ArmsX h (@ArmsIR.toIface h (armsWhole M (theOuterCM F11 Front M Lw) L)) 0)
    (hI2 : @Contract.Meets _ h (installCR (armsWhole M (theOuterCM F11 Front M Lw) L) 2) 0
      (Kraken.Labels.label! "env_install_defn"))
    (hI3 : @Contract.Meets _ h (installCR (armsWhole M (theOuterCM F11 Front M Lw) L) 3) 0
      (Kraken.Labels.label! "env_install_thm"))
    (hI4 : @Contract.Meets _ h (installCR (armsWhole M (theOuterCM F11 Front M Lw) L) 4) 0
      (Kraken.Labels.label! "env_install_opaque"))
    -- the callees of `rg_decl_gate`
    {T : StoreTImg → Tables2} (area : DG (theOuterCM F11 Front M Lw) → BitVec 64)
    (hkeep : ∀ i0 σ g σ' g', (armsGeoM M (theOuterCM F11 Front M Lw) L i0).Grows σ g σ' g' →
      area (show DG (theOuterCM F11 Front M Lw) from g) = area (show DG (theOuterCM F11 Front M Lw) from g'))
    (hPC : ∀ (i0 : StoreTImg) (W : BitVec 64), PinsCIR (areaArms M (theOuterCM F11 Front M Lw) L area i0 W (hkeep i0)) (T i0))
    (hS : ∀ (i0 : StoreTImg) (W : BitVec 64), @Contract.Meets _ h (storesA (areaArms M (theOuterCM F11 Front M Lw) L area i0 W (hkeep i0))) 0
      (Kraken.Labels.label! "decl_stores_string"))
    (hC : ∀ (i0 : StoreTImg) (W : BitVec 64), @Contract.Meets _ h (strCertPinA (areaArms M (theOuterCM F11 Front M Lw) L area i0 W (hkeep i0)))
      0 (Kraken.Labels.label! "str_cert_pin"))
    (hT : @Contract.Meets _ h ConLecheX86.F2.Prove.Env.Tests.strTableC 0 (Kraken.Labels.label! "str_table_ok"))
    (hF : @Contract.Meets _ h ConLecheX86.F2.Prove.Env.envFindC 0 (Kraken.Labels.label! "env_find"))
    (hbasis : @Contract.Meets _ h (basisC (ifaceWholeR M (theOuterCM F11 Front M Lw) L)) 0
      (Kraken.Labels.label! "basis_names_ok"))
    (hfacts : @Contract.Meets _ h ConLecheX86.F2.Prove.Env.FactsOk.factsOkC 0 (Kraken.Labels.label! "env_facts_ok"))
    (hflush : @Contract.Meets _ h (flushCR (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L)
      (theFlushCMAt M F11 Front Lw L DFA)) 0 (Kraken.Labels.label! "cap_flush")) :
    @Contract.Meets _ (moreCode h E) (@withTbl _ (moreCode h E)
      (@rangeFoldC (moreCode h E) (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L) (recordM3R L2)
        (theFlushCMAt M F11 Front Lw L DFA))) 0 (Kraken.Labels.label! "rg_drv_fold") :=
  drvFold_whole h E M F11 Front Lw L DFA hGb hO hOw hk1 hk3 hk4 ha hI2 hI3 hI4
    (fun _ hK => declGate_wholeBeside E hk2 area hkeep hPC hS hC hT hF hK) hbasis hfacts hflush

end Doppio.Par

#print axioms Doppio.Par.declGate_wholeBeside
#print axioms Doppio.Par.drvFold_beside
