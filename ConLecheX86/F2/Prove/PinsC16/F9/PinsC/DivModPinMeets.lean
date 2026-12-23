import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinCompose
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinEntry
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinVariant
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinSubst
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinGuardsW
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinAttemptX
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinRoundsB
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinGuards
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinStmt
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F9.Arms

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

variable [XHost] (A : ArmsIR)

/-- **DMV's `RoundHits` holds** (it was a named hypothesis of `r_variant`): DMM's `round_some` at the round's state,
with `PinsDSOK`'s pin list, invariants, inline handles and `WF`, and `Keep`'s name (`fN`) and frame (`same`: the pin
list and the inline handles are the entry's). -/
theorem roundHits_of (hL : CoreLaws A.C) (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint) :
    ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinV.RoundHits (A := A) x cv v hh := by
  intro N f σ g stS k q st' ps' hK hds hpv
  obtain ⟨hpb, hI, hin, hwf⟩ := hds
  have hpins : σ.pins = x.σ.pins := congrArg (·.pins) hK.same
  have hinl : σ.inl = x.σ.inl := congrArg (·.inl) hK.same
  rw [hinl] at hin hpv
  exact ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinModel.round_some hL (mdOf A x cv v N stS) (s := σ.core) hwf.toWF hin hI
    (hpins.symm.trans hpb) hK.fN hpv

theorem div_mod_pin_meets_code {k : Nat} (hk : XInfixAt code k)
    (T : Tables2) (W : BitVec 64) (hP : PinsCIR A T) (hV : PinsVIR A T W)
    (hK : ∀ pins pst inl wk V ciF2, A.K.divModPinH pins pst inl wk V ciF2 =
      NatPins.checkDivModPinHF2 A.C pins pst inl V ciF2 ciF2.cv.name)
    (dPV : Nat) (hdPV : dPV ≤ 1024)
    (hTno : ∀ S vi, SepProp.NoRO (T.cells S vi))
    (hL : CoreLaws A.C) (hGS : ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinModel.GuardSpec A.C T)
    (hVal : ∀ x : AArgsR A RecK, RecOKR A x.d x.σ x.a → ∀ cv v hh, x.a.r = .defnDecl cv v hh →
      ((stOR A x.σ).decodeE v).isSome)
    (hGE : GrowsExt A) (hFL : FvLift A)
    (hG : (natOpGuardC T).Meets 0 (Kraken.Labels.label! "nat_op_guard"))
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hNS : (natShapeC T).Meets 0 (Kraken.Labels.label! "nat_shape"))
    (hS0 : (substConst0C T).Meets 0 (Kraken.Labels.label! "subst_const0"))
    (hPV : F2.Prove.PinsC16.pnVariantEC.Meets dPV (Kraken.Labels.label! "pn_variant"))
    (hWW : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hSA : (substConstAllC T).Meets 0 (Kraken.Labels.label! "subst_const_all"))
    (hTG : (termGuardC T).Meets 0 (Kraken.Labels.label! "pin_term_guard"))
    (hDTG : (dmTpGuardC T).Meets 0 (Kraken.Labels.label! "dm_tp_guard"))
    (hDCG : (dmCertGuardC T).Meets 0 (Kraken.Labels.label! "dm_cert_guard"))
    (hDTC : (dmTpCheckCR A W).Meets 0 (Kraken.Labels.label! "dm_tp_check"))
    (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq"))
    (hDCC : (dmCertCheckCR A).Meets 0 (Kraken.Labels.label! "dm_cert_check")) :
    (divModXCR A).Meets 0 (Kraken.Labels.label! "div_mod_pin") := by
  refine divModPinX_meets_of_regions A T W (fun x cv v hh R ra t hrec hargs hacc htr hal c => ?_)
  cases c with
  | entry =>
    exact r_entry (hk := hk) (hP := hP) (hG := hG) (hEF := hEF) (hNS := hNS) (hL := hL)
      (hGS := hGS) (hVal := hVal) (x := x) (cv := cv) (v := v) (hh := hh) (hrec := hrec) (R := R) (ra := ra)
      (t := t) (hargs := hargs) (hacc := hacc) (hal := hal) (htr := htr)
  | stmt N f σ g s done stw spw np vw =>
    refine region_mono (post := (divModCR A).Outcome 0 x (NatOpTblCells ∗ R) ra t) ?_ (fun _ h => amXC_outcomeR A h)
    exact ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG.r_stmt (hk := hk) (x := x) (cv := cv) (v := v) (hh := hh)
      (R := NatOpTblCells ∗ R) (ra := ra) (t := t) (hargs := hargs) (hacc := hacc) (hal := hal) hP hL hGE hS0
      N f σ g s done stw spw np vw
  | variant N f σ g stS r stw spw np =>
    refine region_mono (post := (divModCR A).Outcome 0 x (NatOpTblCells ∗ R) ra t) ?_ (fun _ h => amXC_outcomeR A h)
    exact ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinV.r_variant hk x cv v hh (NatOpTblCells ∗ R) ra t N f σ g stS r stw spw np
      hargs hacc hV hPV hdPV hal hWW (roundHits_of A hL x cv v hh) hGE
  | subst N f σ g stS r q x0 xq recs F i sps stw spw =>
    refine region_mono (post := (divModCR A).Outcome 0 x (NatOpTblCells ∗ R) ra t) ?_ (fun _ h => amXC_outcomeR A h)
    exact ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinV.r_subst hk x cv v hh (NatOpTblCells ∗ R) ra t N f σ g stS r q x0 xq recs F i
      sps stw spw hargs hacc hV hGE hL hal hSA
  | guards N f σ g stS kr q sps stw spw =>
    refine region_mono (post := (divModCR A).Outcome 0 x (NatOpTblCells ∗ R) ra t) ?_ (fun _ h => amXC_outcomeR A h)
    exact ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG.r_guards (hk := hk) (x := x) (cv := cv) (v := v) (hh := hh)
      (R := NatOpTblCells ∗ R) (ra := ra) (t := t) (hargs := hargs) (hacc := hacc) (hal := hal) (hP := hP) (hV := hV)
      (hTno := hTno) (hGE := hGE) hTG hDTG N f σ g stS kr q sps stw spw
  | cg N f σ g stS kr q sps stw spw i =>
    refine region_mono (post := (divModCR A).Outcome 0 x (NatOpTblCells ∗ R) ra t) ?_ (fun _ h => amXC_outcomeR A h)
    exact ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinRoundsB.r_cg (hk := hk) (x := x) (cv := cv) (v := v) (hh := hh)
      (R := NatOpTblCells ∗ R) (ra := ra) (t := t) (hargs := hargs) (hacc := hacc) (hal := hal) hP hV hGE hTno hDCG
      N f σ g stS kr q sps stw spw i
  | attempt N f σ g stS kr q sps stw spw =>
    refine region_mono (post := (divModCR A).Outcome 0 x (NatOpTblCells ∗ R) ra t) ?_ (fun _ h => amXC_outcomeR A h)
    exact ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG.r_attempt_x (hk := hk) (x := x) (cv := cv) (v := v) (hh := hh)
      (R := NatOpTblCells ∗ R) (ra := ra) (t := t) (hargs := hargs) (hacc := hacc) (hal := hal) hP hV hFL hGE hDTC hD
      N f σ g stS kr q sps stw spw
  | cc N f σ g stS kr q sps stw spw i =>
    refine region_mono (post := (divModCR A).Outcome 0 x (NatOpTblCells ∗ R) ra t) ?_ (fun _ h => amXC_outcomeR A h)
    exact ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinRoundsB.r_cc (hk := hk) (x := x) (cv := cv) (v := v) (hh := hh)
      (R := NatOpTblCells ∗ R) (ra := ra) (t := t) (hargs := hargs) (hacc := hacc) (hal := hal) hP hV hFL hGE ConLecheX86.Prove.F9.PinsC.C16.dmNeed
      (by decide)
      (by rw [ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinRoundsB.dmCertCheckCn_need]; exact hDCC) N f σ g stS kr q sps stw spw i
  | len N f σ g stS kr q sps stw spw =>
    refine region_mono (post := (divModCR A).Outcome 0 x (NatOpTblCells ∗ R) ra t) ?_ (fun _ h => amXC_outcomeR A h)
    exact ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG.r_len (hk := hk) (x := x) (cv := cv) (v := v) (hh := hh)
      (R := NatOpTblCells ∗ R) (ra := ra) (t := t) (hargs := hargs) (hacc := hacc) (hK := hK) N f σ g stS kr q sps stw spw
  | next N f σ g stS kr stw spw np =>
    refine region_mono (post := (divModCR A).Outcome 0 x (NatOpTblCells ∗ R) ra t) ?_ (fun _ h => amXC_outcomeR A h)
    exact ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG.r_next (hk := hk) (x := x) (cv := cv) (v := v) (hh := hh)
      (R := NatOpTblCells ∗ R) (ra := ra) (t := t) (hargs := hargs) (hacc := hacc) N f σ g stS kr stw spw np

theorem div_mod_pin_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.div_mod_pin k)
    (T : Tables2) (W : BitVec 64) (hP : PinsCIR A T) (hV : PinsVIR A T W)
    (hTno : ∀ S vi, SepProp.NoRO (T.cells S vi))
    (hK : ∀ pins pst inl wk V ciF2, A.K.divModPinH pins pst inl wk V ciF2 =
      NatPins.checkDivModPinHF2 A.C pins pst inl V ciF2 ciF2.cv.name)
    (dPV : Nat) (hdPV : dPV ≤ 1024)
    (hG : (natOpGuardC T).Meets 0 (Kraken.Labels.label! "nat_op_guard"))
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hNS : (natShapeC T).Meets 0 (Kraken.Labels.label! "nat_shape"))
    (hS0 : (substConst0C T).Meets 0 (Kraken.Labels.label! "subst_const0"))
    (hPV : F2.Prove.PinsC16.pnVariantEC.Meets dPV (Kraken.Labels.label! "pn_variant"))
    (hWW : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hSA : (substConstAllC T).Meets 0 (Kraken.Labels.label! "subst_const_all"))
    (hTG : (termGuardC T).Meets 0 (Kraken.Labels.label! "pin_term_guard"))
    (hDTG : (dmTpGuardC T).Meets 0 (Kraken.Labels.label! "dm_tp_guard"))
    (hDCG : (dmCertGuardC T).Meets 0 (Kraken.Labels.label! "dm_cert_guard"))
    (hDTC : (dmTpCheckCR A W).Meets 0 (Kraken.Labels.label! "dm_tp_check"))
    (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq"))
    (hDCC : (dmCertCheckCR A).Meets 0 (Kraken.Labels.label! "dm_cert_check"))
    (hL : CoreLaws A.C) (hGS : ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinModel.GuardSpec A.C T)
    (hVal : ∀ x : AArgsR A RecK, RecOKR A x.d x.σ x.a → ∀ cv v hh, x.a.r = .defnDecl cv v hh →
      ((stOR A x.σ).decodeE v).isSome)
    (hGE : GrowsExt A) (hFL : FvLift A) :
    (divModXCR A).Meets 0 (Kraken.Labels.label! "div_mod_pin") :=
  div_mod_pin_meets_code A (code_eq_text ▸ hk) T W hP hV hK dPV hdPV hTno hL hGS hVal hGE hFL
    hG hEF hNS hS0 hPV hWW hSA hTG hDTG hDCG hDTC hD hDCC

end

end ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin
