import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.Values.F9PinsCompM
import ConLecheX86.F2.Compose.Values.F9PinsCapM
import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR
import ConLecheX86.F2.Compose.Values.F9PinsCompMText

open Kraken.X64

namespace ConLecheX86.F2.Compose.Values.DivModCapM

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.PinsC (divModXCR defeqDC defeqDCR inferDCR)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer IfaceWholeLaws IfaceWholeLawsR DG)
open ConLecheX86.F2.Compose.Values.ArmsGeoM (armsGeoM)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

variable [XHost]

section Cap

variable (L2 : Lim2) (M : LMap) (Lw : Nat) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

theorem divMod_capM (hSCA : ConLecheX86.F2.Compose.Bridge.ScaHypsDw.C16.SubstConstAllMeetsF2)
    (hKeep : ∀ (i0 : StoreTImg) σ g σ' g',
      (armsGeoM M (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw) L i0).Grows σ g σ' g' →
      ConLecheX86.F2.Compose.Values.F9PinsCapM.areaCap L2 M Lw
          (show DG (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw) from g) =
        ConLecheX86.F2.Compose.Values.F9PinsCapM.areaCap L2 M Lw
          (show DG (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw) from g'))
    (hPC : ∀ (i0 : StoreTImg) (W : BitVec 64),
      ConLecheX86.F2.Prove.F9.PinsC.PinsCIR (ConLecheX86.F2.Compose.Values.F9PinsCompM.C16.AAM M
        (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw) L
        (ConLecheX86.F2.Compose.Values.F9PinsCapM.areaCap L2 M Lw) i0 W (hKeep i0))
        (ConLecheX86.F2.Compose.Values.F9PinsComp.C16.TC i0))
    (hPVI : ∀ {Lw' : Nat}, M.Is Lw' → ∀ (i0 : StoreTImg) (W : BitVec 64),
      ConLecheX86.F2.Prove.F9.PinsC.C16.PinsVIR (ConLecheX86.F2.Compose.Values.F9PinsCompM.C16.AAM M
        (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw) L
        (ConLecheX86.F2.Compose.Values.F9PinsCapM.areaCap L2 M Lw) i0 W (hKeep i0))
        (ConLecheX86.F2.Compose.Values.F9PinsComp.C16.TC i0) W)
    {k kG kS kS0 kSA kTG kDTG kDCG kDTC kDCC : Nat} {Lw' : Nat} (hM : M.Is Lw')
    (hk : XInfixAt ConLecheX86.Text.F2.fn.div_mod_pin k)
    (hkG : XInfixAt ConLecheX86.Text.F2.fn.nat_op_guard kG)
    (hkS : XInfixAt ConLecheX86.Text.F2.fn.nat_shape kS)
    (hkS0 : XInfixAt ConLecheX86.Text.Version29.fn.subst_const0 kS0)
    (hkSA : XInfixAt ConLecheX86.Text.F2.fn.subst_const_all kSA)
    (hkTG : XInfixAt ConLecheX86.Text.F2.fn.pin_term_guard kTG)
    (hkDTG : XInfixAt ConLecheX86.Text.F2.fn.dm_tp_guard kDTG)
    (hkDCG : XInfixAt ConLecheX86.Text.F2.fn.dm_cert_guard kDCG)
    (hkDTC : XInfixAt ConLecheX86.Text.F2.fn.dm_tp_check kDTC)
    (hkDCC : XInfixAt ConLecheX86.Text.F2.fn.dm_cert_check kDCC)
    {dm : Nat} (hdm : dm + 128 ≤ ConLecheX86.Prove.F9.PinsC.cSlack)
    (hVal : ∀ x : ConLecheX86.F2.Prove.F9.Arms.AArgsR
        (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw) L)
        ConLecheX86.F2.Prove.F9.Arms.RecK,
      ConLecheX86.F2.Prove.F9.Arms.RecOKR
          (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw) L)
          x.d x.σ x.a →
      ∀ cv v hh, x.a.r = .defnDecl cv v hh →
      ((ConLecheX86.F2.Prove.F9.Arms.stOR
          (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw) L)
          x.σ).decodeE v).isSome)
    (dPV : Nat) (hdPV : dPV ≤ 1024)
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hCR : ConLecheX86.F2.Prove.F9.Cr.crTopC.Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hPV : ConLecheX86.F2.Prove.PinsC16.pnVariantEC.Meets dPV (Kraken.Labels.label! "pn_variant"))
    (hWW : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hMk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hLam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hPi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hLet : ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let"))
    (hProj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hFV : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hI : (inferDCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M
      (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw) L)).Meets 0 (Kraken.Labels.label! "infer"))
    (hD : (defeqDCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M
      (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw) L)).Meets 0 (Kraken.Labels.label! "defeq")) :
    (divModXCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M
      (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw) L)).Meets 0 (Kraken.Labels.label! "div_mod_pin") :=
  ConLecheX86.F2.Compose.Values.F9PinsCompM.C16.divMod_compM_of M
    (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw) L hSCA
    ConLecheX86.F2.Compose.Values.F9PinsCompM.C16.letEOfNative_closed
    ConLecheX86.F2.Compose.Values.F9PinsCompM.C16.projOfNative_closed
    (ConLecheX86.F2.Compose.Values.F9PinsCapM.areaCap L2 M Lw) hKeep
    hk hkG hkS hkS0 hkSA hkTG hkDTG hkDCG hkDTC hkDCC
    hPC (fun i0 W => hPVI hM i0 W)
    hdm hVal dPV hdPV hEF hCR hPV hWW hMk hLam hPi hLet hProj hFV hI hD

end Cap

end ConLecheX86.F2.Compose.Values.DivModCapM
