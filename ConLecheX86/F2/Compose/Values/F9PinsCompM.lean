import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.Values.ArmsGeoDivModM
import ConLecheX86.F2.Prove.PinsC16.Compose.Values.F9Pins
import ConLecheX86.F2.Prove.F9.CcvTier
import ConLecheX86.F2.Prove.PinsC16.Compose.Values.F9PinsComp
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.MkFQWTg
import ConLecheX86.F2.Prove.PinsC16.Compose.Bridge.ScaHypsDw
import ConLecheX86.F2.Compose.Bridge.ScaHyps
import ConLecheX86.Hand.F2.Compose.Values.ArmsGeoR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.CcvTierR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR

open Kraken.X64

namespace ConLecheX86.F2.Compose.Values.F9PinsCompM.C16

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms (ArmsI ArmsIR AtDecl AtDeclR)
open ConLecheX86.F2.Prove.F9.PinsC (divModXC divModXCR defeqDC defeqDCR inferDC inferDCR)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer IfaceWholeLaws IfaceWholeLawsR DG)
open ConLecheX86.F2.Compose.Values.F9Pins.C16 (Laws)
open ConLecheX86.F2.Compose.Values.ArmsGeo (restrictLo restrictLoR divMod_restrict divMod_restrictR defeqDC_restrict defeqDC_restrictR inferDC_restrict inferDC_restrictR)
open ConLecheX86.F2.Compose.Values.ArmsGeoM (armsGeoM)
open ConLecheX86.F2.Compose.Values.ArmsGeoDivModM (defeqDC_geoM inferDC_geoM)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

variable [XHost]

variable (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

/-- **The pins area pinned to `W`, with the area as a parameter**. -/
def AtAreaM (area : DG O → BitVec 64) (i0 : StoreTImg) (W : BitVec 64)
    (g : (armsGeoM M O L i0).G) : Prop :=
  area (show DG O from g) = W

/-- The keep is the premise. -/
theorem atAreaM_grows (area : DG O → BitVec 64) (i0 : StoreTImg) (W : BitVec 64)
    (hkeep : ∀ σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
      area (show DG O from g) = area (show DG O from g')) :
    ∀ σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
      AtAreaM M O L area i0 W g → AtAreaM M O L area i0 W g' := by
  intro σ g σ' g' hg h
  unfold AtAreaM at h ⊢
  exact (hkeep σ g σ' g' hg).symm.trans h

/-- **`armsGeoM M O L i0` restricted to the pins area `W`**. -/
noncomputable abbrev AAM (area : DG O → BitVec 64) (i0 : StoreTImg) (W : BitVec 64)
    (hkeep : ∀ σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
      area (show DG O from g) = area (show DG O from g')) : ArmsIR :=
  restrictLoR (armsGeoM M O L i0) (AtAreaM M O L area i0 W)
    (atAreaM_grows M O L area i0 W hkeep)

theorem laws_AAM (area : DG O → BitVec 64) (i0 : StoreTImg) (W : BitVec 64)
    (hkeep : ∀ σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
      area (show DG O from g) = area (show DG O from g')) :
    Laws (AAM M O L area i0 W hkeep).C :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem atDecl_AAM (area : DG O → BitVec 64) (i0 : StoreTImg) (W : BitVec 64)
    (hkeep : ∀ σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
      area (show DG O from g) = area (show DG O from g')) :
    AtDeclR (AAM M O L area i0 W hkeep) := fun _ _ => rfl

/-- Every ghost has its area. -/
theorem atAreaM_all (area : DG O → BitVec 64) (i0 : StoreTImg) :
    ∀ g, ∃ W, AtAreaM M O L area i0 W g := fun _ => ⟨_, rfl⟩

/-- **`div_mod_pin` at `armsGeoM M O L i0`** from its values at every pins area. -/
theorem divMod_areasM {d : Nat} {e : Int64} (area : DG O → BitVec 64) (i0 : StoreTImg)
    (hkeep : ∀ σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
      area (show DG O from g) = area (show DG O from g'))
    (h : ∀ W, (divModXCR (AAM M O L area i0 W hkeep)).Meets d e) :
    (divModXCR (armsGeoM M O L i0)).Meets d e :=
  divMod_restrictR (armsGeoM M O L i0) (fun W => AtAreaM M O L area i0 W)
    (fun W => atAreaM_grows M O L area i0 W hkeep) (atAreaM_all M O L area i0) h

/-- **`defeq` at `AAM`** from its value at `armsWhole M O L`. -/
theorem defeqDC_AAM (area : DG O → BitVec 64) (i0 : StoreTImg) (W : BitVec 64)
    (hkeep : ∀ σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
      area (show DG O from g) = area (show DG O from g'))
    {d : Nat} {e : Int64} (h : (defeqDCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets d e) :
    (defeqDCR (AAM M O L area i0 W hkeep)).Meets d e :=
  defeqDC_restrictR (armsGeoM M O L i0) _ (atAreaM_grows M O L area i0 W hkeep)
    (defeqDC_geoM M O L i0 h)

/-- **`infer` at `AAM`** from its value at `armsWhole M O L`. -/
theorem inferDC_AAM (area : DG O → BitVec 64) (i0 : StoreTImg) (W : BitVec 64)
    (hkeep : ∀ σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
      area (show DG O from g) = area (show DG O from g'))
    {d : Nat} {e : Int64} (h : (inferDCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets d e) :
    (inferDCR (AAM M O L area i0 W hkeep)).Meets d e :=
  inferDC_restrictR (armsGeoM M O L i0) _ (atAreaM_grows M O L area i0 W hkeep)
    (inferDC_geoM M O L i0 h)

theorem divMod_compM_of (hSCA : ConLecheX86.F2.Compose.Bridge.ScaHypsDw.C16.SubstConstAllMeetsF2)
    (hLetN : ConLecheX86.F2.Compose.Bridge.ScaHypsDw.C16.LetEOfNativeF2 ConLecheX86.F2.Compose.Bridge.B11.GenPart)
    (hProjN : ConLecheX86.F2.Compose.Bridge.ScaHypsDw.C16.ProjOfNativeF2 ConLecheX86.F2.Compose.Bridge.B11.GenPart)
    {k kG kS kS0 kSA kTG kDTG kDCG kDTC kDCC : Nat}
    (area : DG O → BitVec 64)
    (hkeep : ∀ i0 σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
      area (show DG O from g) = area (show DG O from g'))
    (hk : XInfixAt ConLecheX86.Text.F2.fn.div_mod_pin k)
    (hkG : XInfixAt ConLecheX86.Text.F2.fn.nat_op_guard kG)
    (hkS : XInfixAt ConLecheX86.Text.F2.fn.nat_shape kS)
    (hkS0 : XInfixAt ConLecheX86.Text.Version14.fn.subst_const0 kS0)
    (hkSA : XInfixAt ConLecheX86.Text.F2.fn.subst_const_all kSA)
    (hkTG : XInfixAt ConLecheX86.Text.F2.fn.pin_term_guard kTG)
    (hkDTG : XInfixAt ConLecheX86.Text.F2.fn.dm_tp_guard kDTG)
    (hkDCG : XInfixAt ConLecheX86.Text.F2.fn.dm_cert_guard kDCG)
    (hkDTC : XInfixAt ConLecheX86.Text.F2.fn.dm_tp_check kDTC)
    (hkDCC : XInfixAt ConLecheX86.Text.F2.fn.dm_cert_check kDCC)
    (hPC : ∀ (i0 : StoreTImg) (W : BitVec 64),
      ConLecheX86.F2.Prove.F9.PinsC.PinsCIR (AAM M O L area i0 W (hkeep i0))
        (ConLecheX86.F2.Compose.Values.F9PinsComp.C16.TC i0))
    (hPVI : ∀ (i0 : StoreTImg) (W : BitVec 64),
      ConLecheX86.F2.Prove.F9.PinsC.C16.PinsVIR (AAM M O L area i0 W (hkeep i0))
        (ConLecheX86.F2.Compose.Values.F9PinsComp.C16.TC i0) W)
    {dm : Nat} (hdm : dm + 128 ≤ ConLecheX86.Prove.F9.PinsC.cSlack)
    (hVal : ∀ x : ConLecheX86.F2.Prove.F9.Arms.AArgsR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)
        ConLecheX86.F2.Prove.F9.Arms.RecK,
      ConLecheX86.F2.Prove.F9.Arms.RecOKR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) x.d x.σ x.a →
      ∀ cv v hh, x.a.r = .defnDecl cv v hh →
      ((ConLecheX86.F2.Prove.F9.Arms.stOR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) x.σ).decodeE
        v).isSome)
    (dPV : Nat) (hdPV : dPV ≤ 1024)
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hCR : ConLecheX86.F2.Prove.F9.Cr.crTopC.Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hPV : ConLecheX86.F2.Prove.PinsC16.pnVariantEC.Meets dPV (Kraken.Labels.label! "pn_variant"))
    (hWW : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hM : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hLam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hPi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hLet : ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let"))
    (hProj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hFV : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hI : (inferDCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0 (Kraken.Labels.label! "infer"))
    (hD : (defeqDCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0 (Kraken.Labels.label! "defeq")) :
    (divModXCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0 (Kraken.Labels.label! "div_mod_pin") :=
  ConLecheX86.F2.Compose.Values.ArmsGeoDivModM.divMod_geoM M O L fun i0 =>
    divMod_areasM M O L area i0 (hkeep i0) fun W =>
    ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin.div_mod_pin_meets (A := AAM M O L area i0 W (hkeep i0)) hk
      (ConLecheX86.F2.Compose.Values.F9PinsComp.C16.TC i0) W (hPC i0 W) (hPVI i0 W)
      (ConLecheX86.F2.Compose.Values.F9PinsComp.C16.TC i0).noro (fun _ _ _ _ _ _ => rfl) dPV hdPV
      (ConLecheX86.F2.Compose.Values.F9Pins.C16.natOpGuard_val _ hkG hkS hEF) hEF
      (ConLecheX86.F2.Compose.Values.F9Pins.C16.natShape_val _ hkS hEF)
      (ConLecheX86.F2.Compose.Values.F9Pins.C16.substConst0_val _ hkS0
        (ConLecheX86.F2.Compose.Bridge.dwT_keep (ConLecheX86.F2.Compose.Bridge.wTg_keep i0)) (fun _ _ _ h => h.2)
        (ConLecheX86.F2.Compose.Bridge.mkVC_dw (fun _ _ _ _ hm => ConLecheX86.F2.Compose.Bridge.dw_internE hm)
          (hProjN (ConLecheX86.F2.Compose.Bridge.genPartG i0) hProj 0)) hM) hPV hWW
      (ConLecheX86.F2.Compose.Bridge.ScaHypsDw.C16.substConstAll_dw hSCA hLetN hProjN hkSA
        (ConLecheX86.F2.Compose.Bridge.genPartG i0) (ConLecheX86.F2.Compose.Bridge.wTg_keep i0) hdm hM hLam hPi
        hLet hProj)
      (ConLecheX86.F2.Compose.Values.F9Pins.C16.termGuard_val _ hkTG hCR)
      (ConLecheX86.F2.Compose.Values.F9Pins.C16.dmTpGuard_val _ hkDTG hEF hCR)
      (ConLecheX86.F2.Compose.Values.F9Pins.C16.dmCertGuard_val _ hkDCG hkTG hCR)
      (ConLecheX86.F2.Compose.Values.F9Pins.C16.dmTpCheck_val _ hkDTC W (hPC i0 W) (hPVI i0 W)
        (atDecl_AAM M O L area i0 W (hkeep i0)) hEF (defeqDC_AAM M O L area i0 W (hkeep i0) hD))
      (defeqDC_AAM M O L area i0 W (hkeep i0) hD)
      (ConLecheX86.F2.Compose.Values.F9Pins.C16.dmCertCheck_val hkDCC hkDCG hkTG _ (hPC i0 W)
        (ConLecheX86.F2.Compose.Bridge.dwT_keep (ConLecheX86.F2.Compose.Bridge.wTg_keep i0))
        (ConLecheX86.F2.Compose.Bridge.MkFQWTg.mkFQ_dwg i0) (laws_AAM M O L area i0 W (hkeep i0))
        (atDecl_AAM M O L area i0 W (hkeep i0)) hCR hFV hM
        (inferDC_AAM M O L area i0 W (hkeep i0) hI) (defeqDC_AAM M O L area i0 W (hkeep i0) hD))
      (laws_AAM M O L area i0 W (hkeep i0))
      (ConLecheX86.F2.Compose.Values.F9Pins.C16.guardSpec_dm (laws_AAM M O L area i0 W (hkeep i0)))
      (fun x h => hVal (ConLecheX86.F2.Compose.Values.ArmsGeo.ofRR _ _ _ (ConLecheX86.F2.Compose.Values.ArmsGeo.ofRR _ _ _ x)) h)
      (fun _ _ _ _ hg => hg.1)
      (ConLecheX86.F2.Prove.F9.Arms.fvLift_of_atDeclR (A := AAM M O L area i0 W (hkeep i0))
        (atDecl_AAM M O L area i0 W (hkeep i0)))

theorem letEOfNative_closed :
    ConLecheX86.F2.Compose.Bridge.ScaHypsDw.C16.LetEOfNativeF2 ConLecheX86.F2.Compose.Bridge.B11.GenPart :=
  fun G _ h dm => ConLecheX86.F2.Compose.Bridge.ScaHyps.letE_of_native G h dm

theorem projOfNative_closed :
    ConLecheX86.F2.Compose.Bridge.ScaHypsDw.C16.ProjOfNativeF2 ConLecheX86.F2.Compose.Bridge.B11.GenPart :=
  fun G _ h dm => ConLecheX86.F2.Compose.Bridge.ScaHyps.proj_of_native G h dm

end ConLecheX86.F2.Compose.Values.F9PinsCompM.C16
