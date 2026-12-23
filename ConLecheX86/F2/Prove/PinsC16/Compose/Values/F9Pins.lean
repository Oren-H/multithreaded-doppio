import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinMeets
import ConLecheX86.F2.Prove.F9.PinsC.ReducePinMeets
import ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify
import ConLecheX86.F2.Prove.F9.PinsC.NatOpGuardSt
import ConLecheX86.F2.Prove.F9.PinsC.NatOpGuardModel
import ConLecheX86.F2.Prove.F9.PinsC.NatShape
import ConLecheX86.F2.Prove.F9.PinsC.SubstConst0
import ConLecheX86.F2.Prove.F9.PinsC.DmTpGuard
import ConLecheX86.F2.Prove.F9.PinsC.DmCertGuard
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DmTpCheckMeets
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DmCertCheck
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.MkQAll
import ConLecheX86.F2.Compose.Bridge.CrC
import ConLecheX86.F2.Compose.Bridge.ScaHyps
import ConLecheX86.F2.Prove.PinsC16.Compose.Bridge.ScaHypsDw
import ConLecheX86.F2.Compose.Bridge.MkFQStore
import ConLecheX86.Hand.F2.Prove.F9.CcvTierR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F9.PinsC hiding DCOwn PVAcc PVCells PVOK PinRecsOK PinsDSOK PinsVI TCArgs blkAddr dmCertCheckC dmCertCheckM dmNeed dmTpCheckC flOf pvAfter pvCells_pre pvCells_preE tpsOf withPin
open_if_ns ConLecheX86.F2.Prove.F9.PinsC
open_if_ns ConLecheX86.Prove.F9.Arms
open ConLecheX86.Prove.F9.PinsC.C16
open_if_ns ConLecheX86.F2.Prove.F9.Arms ConLecheX86.F2.Prove.F9.PinsC.C16

namespace ConLecheX86.F2.Compose.Values.F9Pins.C16

variable [XHost]

/-! ## The core's laws in each theorem's form -/

/-- The core's three store laws (`ConLecheX86.Prove.F9.PinsC.C16.DivModPin.CoreLaws`, the one with the third law). -/
abbrev Laws (C : CoreI) : Prop := F2.Prove.F9.PinsC.C16.DivModPin.CoreLaws C

theorem laws_dc {C : CoreI} (h : Laws C) : ConLecheX86.Prove.F9.PinsC.C16.DmCertCheck.CoreLaws C := ⟨h.ws, h.sw⟩
theorem laws_rp {C : CoreI} (h : Laws C) : ReducePin.CoreLaws C := ⟨h.ws, h.sw⟩
theorem laws_no {C : CoreI} (h : Laws C) : ConLecheX86.Prove.F9.PinsC.NatOpCertify.CoreLaws C := ⟨h.ws, h.sw⟩

theorem guardSpec_no {C : CoreI} {T : Tables2} (h : Laws C) : ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify.GuardSpec C T :=
  fun x a s N hst hrep hnm hty hN hm => ConLecheX86.F2.Prove.F9.PinsC.natOpGuardM_spec_true C T h.ws x a s N hst hrep hnm hty hN hm

theorem guardSpec_dm {C : CoreI} {T : Tables2} (h : Laws C) : F2.Prove.F9.PinsC.C16.DivModPinModel.GuardSpec C T :=
  fun x a s N hst hrep hnm hty hN hm => ConLecheX86.F2.Prove.F9.PinsC.natOpGuardM_spec_true C T h.ws x a s N hst hrep hnm hty hN hm

/-! ## The helpers of the chain -/

section Helpers

variable (T : Tables2)

theorem crC_val (hCR : F2.Prove.F9.Cr.crTopC.Meets 0 (Kraken.Labels.label! "consts_resolve")) :
    (crC T).Meets 0 (Kraken.Labels.label! "consts_resolve") :=
  F2.Compose.Bridge.CrC.crC_of_crTopC T hCR

theorem natShape_val {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_shape k)
    (hEF : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    (natShapeC T).Meets 0 (Kraken.Labels.label! "nat_shape") :=
  ConLecheX86.F2.Prove.F9.PinsC.NatShape.nat_shape_meets_f2 T hk hEF

theorem natOpGuard_val {kG kS : Nat} (hkG : XInfixAt ConLecheX86.Text.F2.fn.nat_op_guard kG)
    (hkS : XInfixAt ConLecheX86.Text.F2.fn.nat_shape kS)
    (hEF : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    (natOpGuardC T).Meets 0 (Kraken.Labels.label! "nat_op_guard") :=
  ConLecheX86.F2.Prove.F9.PinsC.NatOpGuard.nat_op_guard_meets hkG T (natShape_val T hkS hEF) hEF

theorem termGuard_val {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pin_term_guard k)
    (hCR : F2.Prove.F9.Cr.crTopC.Meets 0 (Kraken.Labels.label! "consts_resolve")) :
    (termGuardC T).Meets 0 (Kraken.Labels.label! "pin_term_guard") :=
  ConLecheX86.F2.Prove.F9.PinsC.PinTermGuard.pin_term_guard_meets hk T (crC_val T hCR)

theorem dmTpGuard_val {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.dm_tp_guard k)
    (hEF : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hCR : F2.Prove.F9.Cr.crTopC.Meets 0 (Kraken.Labels.label! "consts_resolve")) :
    (dmTpGuardC T).Meets 0 (Kraken.Labels.label! "dm_tp_guard") :=
  ConLecheX86.F2.Prove.F9.PinsC.DmTpGuard.dm_tp_guard_meets hk T hEF (crC_val T hCR)

theorem dmCertGuard_val {k kTG : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.dm_cert_guard k)
    (hkTG : XInfixAt ConLecheX86.Text.F2.fn.pin_term_guard kTG)
    (hCR : F2.Prove.F9.Cr.crTopC.Meets 0 (Kraken.Labels.label! "consts_resolve")) :
    (dmCertGuardC T).Meets 0 (Kraken.Labels.label! "dm_cert_guard") :=
  ConLecheX86.F2.Prove.F9.PinsC.DmCertGuard.dm_cert_guard_meets hk T (termGuard_val T hkTG hCR) (crC_val T hCR)

theorem substConst0_val {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.subst_const0 k)
    (hTK : TablesKeep2 T) (hdw : ∀ st img vi, T.ok st img vi → DeclWordOK2 st img.us)
    (hpj : (ConLecheX86.F2.Prove.F9.PinsC.SCA.mkProjVC2 T).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hM : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")) :
    (substConst0C T).Meets 0 (Kraken.Labels.label! "subst_const0") :=
  ConLecheX86.F2.Prove.F9.PinsC.SC0.subst_const0_meets hk T hTK hdw hpj hM

end Helpers

/-! ## The pins -/

section Pins

variable {A : ConLecheX86.F2.Prove.F9.Arms.ArmsIR} (T : Tables2)

/-- **`dm_tp_check`** at the arms' view `A`, the tables view `T` and the pinned table's word `W`. -/
theorem dmTpCheck_val {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.dm_tp_check k) (W : BitVec 64)
    (hP : PinsCIR A T) (hV : ConLecheX86.F2.Prove.F9.PinsC.C16.PinsVIR A T W) (hAt : AtDeclR A)
    (hEF : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq")) :
    (ConLecheX86.F2.Prove.F9.PinsC.C16.dmTpCheckCR A W).Meets 0 (Kraken.Labels.label! "dm_tp_check") :=
  F2.Prove.F9.PinsC.C16.DmTpCheck.dm_tp_check_meets A hk T W hP hV (F2.Prove.F9.PinsC.C16.DmTpCheck.coreKeepsFv_of_atDecl (A := A) hAt) hEF hD

/-- **`dm_cert_check`** at the arms' view `A` and a tables view `T₂` of its own. -/
theorem dmCertCheck_val {k kDG kTG : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.dm_cert_check k)
    (hkDG : XInfixAt ConLecheX86.Text.F2.fn.dm_cert_guard kDG)
    (hkTG : XInfixAt ConLecheX86.Text.F2.fn.pin_term_guard kTG)
    (T₂ : Tables2) (hP₂ : PinsCIR A T₂) (hTK₂ : TablesKeep2 T₂) (hMF₂ : F2.Prove.F9.PinsC.C16.DmCertCheck.MkFQ T₂)
    (hL : Laws A.C) (hAt : AtDeclR A)
    (hCR : F2.Prove.F9.Cr.crTopC.Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hFV : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hM : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hI : (inferDCR A).Meets 0 (Kraken.Labels.label! "infer"))
    (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq")) :
    (ConLecheX86.F2.Prove.F9.PinsC.C16.dmCertCheckCR A).Meets 0 (Kraken.Labels.label! "dm_cert_check") :=
  ConLecheX86.F2.Prove.F9.PinsC.C16.DmCertCheck.dm_cert_check_meets (A := A) hk T₂ hP₂ (T₂.noro) (laws_dc hL) (fvLift_of_atDeclR (A := A) hAt) hTK₂
    (F2.Prove.F9.PinsC.C16.DmCertCheck.mkQ_all T₂) hMF₂ (dmCertGuard_val T₂ hkDG hkTG hCR) hFV hM hI hD

theorem natOp_of {k kG kS kS0 : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_op_certify k)
    (hkG : XInfixAt ConLecheX86.Text.F2.fn.nat_op_guard kG)
    (hkS : XInfixAt ConLecheX86.Text.F2.fn.nat_shape kS)
    (hkS0 : XInfixAt ConLecheX86.Text.Version14.fn.subst_const0 kS0)
    (hK : ∀ wk V ciF2, A.K.natOpArmH wk V ciF2 = NatPins.natOpArmHF2 A.C V ciF2 ciF2.cv.name)
    (hP : PinsCIR A T) (hTK : TablesKeep2 T) (hdw : ∀ st img vi, T.ok st img vi → DeclWordOK2 st img.us)
    (hpj : (ConLecheX86.F2.Prove.F9.PinsC.SCA.mkProjVC2 T).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hL : Laws A.C) (hAt : AtDeclR A)
    (hVal : ∀ x : ConLecheX86.F2.Prove.F9.Arms.AArgsR A ConLecheX86.F2.Prove.F9.Arms.RecK,
      ConLecheX86.F2.Prove.F9.Arms.RecOKR A x.d x.σ x.a → ∀ cvF2 v hh, x.a.r = .defnDecl cvF2 v hh →
      ((ConLecheX86.F2.Prove.F9.Arms.stOR A x.σ).decodeE v).isSome)
    (hEF : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hM : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq")) :
    (ConLecheX86.F2.Prove.F9.PinsC.natOpXCR A).Meets 0 (Kraken.Labels.label! "nat_op_certify") :=
  ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify.nat_op_certify_meets_f2 A T hk hK hP (laws_no hL)
    (fvLift_of_atDeclR (A := A) hAt) (guardSpec_no hL)
    hVal (natOpGuard_val T hkG hkS hEF) (substConst0_val T hkS0 hTK hdw hpj hM) hD

/-- **`reduce_pin`** as a value of `reducePinC A`. -/
theorem reducePin_of {k kTG : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.reduce_pin k)
    (hkTG : XInfixAt ConLecheX86.Text.F2.fn.pin_term_guard kTG)
    (hTK : TablesKeep2 T) (hP : PinsCIR A T) (hAt : AtDeclR A)
    (hK : ∀ wk V ciF2 v, A.K.reducePinH wk V ciF2 v = NatPins.checkReducePinHF2 A.C V ciF2 ciF2.cv.name v)
    (hL : Laws A.C) (hR : ConLecheX86.F2.Prove.F9.PinsC.ReducePin.RecFactsR A)
    (hPM : ReducePin.pinMatchesOC.Meets 0 (Kraken.Labels.label! "pin_matches"))
    (hEF : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hCR : F2.Prove.F9.Cr.crTopC.Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq"))
    (hM : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")) :
    (reducePinCR A).Meets 0 (Kraken.Labels.label! "reduce_pin") :=
  ConLecheX86.F2.Prove.F9.PinsC.ReducePin.reduce_pin_meets A hk T hTK hP hAt hK (laws_rp hL) (F2.Prove.F9.PinsC.C16.DmCertCheck.mkQ_all T) hR hPM hEF
    (termGuard_val T hkTG hCR) hD hM

end Pins

end ConLecheX86.F2.Compose.Values.F9Pins.C16
