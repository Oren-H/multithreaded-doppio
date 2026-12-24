import ConLecheX86Text.Version30
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Values.DivModCapM
import ConLecheX86.F2.Compose.Supply.ArmsAtMap
import ConLecheX86.F2.Compose.Supply.RestIMcB
import ConLecheX86.F2.Compose.Supply.FnC16
import ConLecheX86.F2.Compose.Supply.RestIMcArgsA
import ConLecheX86.F2.Compose.Values.PinsC16Of
import ConLecheX86.F2.Compose.Values.PinsPartsC16
import ConLecheX86.F2.Compose.Values.F9PinsGeoM
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR
import ConLecheX86.F2.Compose.Supply.ArmsAtMapText

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Compose.Supply.DivModAt

open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Compose (HostOf)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer IfaceWholeLaws IfaceWholeLawsR DG)
open ConLecheX86.F2.Compose.ValueM (MapAt viewsAt outerAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)

/-- **`divMod_at`**, relative to `hSCA`, `hKeep`, `hPC`, `hPVI`, `hVal`: `divMod_capM` at `armsAt P n` with
its routine premises paid at the host. -/
theorem divMod_at_of {ro : Program}
    (hSCA : ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ro],
      ConLecheX86.F2.Compose.Bridge.ScaHypsDw.C16.SubstConstAllMeetsF2)
    (hKeep : ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ro] (P : MapAt) (n : Nat) (i0 : StoreTImg) σ g σ' g',
      (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM P.M (outerAt (P.M.lim2 n) P.M P.Lw)
        (viewsAt P.M P.Lw P.is n).LR i0).Grows σ g σ' g' →
      ConLecheX86.F2.Compose.Values.F9PinsCapM.areaCap (P.M.lim2 n) P.M P.Lw
          (show DG (outerAt (P.M.lim2 n) P.M P.Lw) from g) =
        ConLecheX86.F2.Compose.Values.F9PinsCapM.areaCap (P.M.lim2 n) P.M P.Lw
          (show DG (outerAt (P.M.lim2 n) P.M P.Lw) from g'))
    (hPC : ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ro] (P : MapAt) (n : Nat) (i0 : StoreTImg) (W : BitVec 64),
      ConLecheX86.F2.Prove.F9.PinsC.PinsCIR (ConLecheX86.F2.Compose.Values.F9PinsCompM.C16.AAM P.M
        (outerAt (P.M.lim2 n) P.M P.Lw) (viewsAt P.M P.Lw P.is n).LR
        (ConLecheX86.F2.Compose.Values.F9PinsCapM.areaCap (P.M.lim2 n) P.M P.Lw) i0 W (hKeep P n i0))
        (ConLecheX86.F2.Compose.Values.F9PinsComp.C16.TC i0))
    (hPVI : ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ro] (P : MapAt) (n : Nat) {Lw' : Nat}, P.M.Is Lw' →
      ∀ (i0 : StoreTImg) (W : BitVec 64),
      ConLecheX86.F2.Prove.F9.PinsC.C16.PinsVIR (ConLecheX86.F2.Compose.Values.F9PinsCompM.C16.AAM P.M
        (outerAt (P.M.lim2 n) P.M P.Lw) (viewsAt P.M P.Lw P.is n).LR
        (ConLecheX86.F2.Compose.Values.F9PinsCapM.areaCap (P.M.lim2 n) P.M P.Lw) i0 W (hKeep P n i0))
        (ConLecheX86.F2.Compose.Values.F9PinsComp.C16.TC i0) W)
    (hVal : ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ro] (P : MapAt) (n : Nat)
      (x : ConLecheX86.F2.Prove.F9.Arms.AArgsR (armsAt P n) ConLecheX86.F2.Prove.F9.Arms.RecK),
      ConLecheX86.F2.Prove.F9.Arms.RecOKR (armsAt P n) x.d x.σ x.a →
      ∀ cv v hh, x.a.r = .defnDecl cv v hh →
      ((ConLecheX86.F2.Prove.F9.Arms.stOR (armsAt P n) x.σ).decodeE v).isSome) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ro],
      ∀ {k kG kS kS0 kSA kTG kDTG kDCG kDTC kDCC : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.div_mod_pin k →
      XInfixAt ConLecheX86.Text.F2.fn.nat_op_guard kG →
      XInfixAt ConLecheX86.Text.F2.fn.nat_shape kS →
      XInfixAt ConLecheX86.Text.Version30.fn.subst_const0 kS0 →
      XInfixAt ConLecheX86.Text.F2.fn.subst_const_all kSA →
      XInfixAt ConLecheX86.Text.F2.fn.pin_term_guard kTG →
      XInfixAt ConLecheX86.Text.F2.fn.dm_tp_guard kDTG →
      XInfixAt ConLecheX86.Text.F2.fn.dm_cert_guard kDCG →
      XInfixAt ConLecheX86.Text.F2.fn.dm_tp_check kDTC →
      XInfixAt ConLecheX86.Text.F2.fn.dm_cert_check kDCC →
      ∀ (P : MapAt) (n : Nat),
      (ConLecheX86.F2.Prove.F9.PinsC.inferDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F9.PinsC.divModXCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "div_mod_pin") := by
  intro _ _ k kG kS kS0 kSA kTG kDTG kDCG kDTC kDCC hk hkG hkS hkS0 hkSA hkTG hkDTG hkDCG hkDTC hkDCC P n hI hD
  obtain ⟨_, hww⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Values.F9PinsGeoM.pl_walk_wrap
  exact ConLecheX86.F2.Compose.Values.DivModCapM.divMod_capM (P.M.lim2 n) P.M P.Lw
    (viewsAt P.M P.Lw P.is n).LR hSCA (hKeep P n) (hPC P n) (hPVI P n) P.is
    hk hkG hkS hkS0 hkSA hkTG hkDTG hkDCG hkDTC hkDCC (dm := 0) (by decide) (hVal P n) 288 (by decide)
    (ConLecheX86.F2.Compose.Supply.RestIMcB.env_find_f2 (ro := ro))
    (ConLecheX86.F2.Compose.Supply.RestIMcB.consts_resolve_crTop_f2 (ro := ro))
    (ConLecheX86.F2.Compose.Supply.RestIMcB.pn_variant_288_f2 (ro := ro)
      (ConLecheX86.F2.Compose.ValuesC16.pins_dump_of ro ConLecheX86.F2.Compose.ValuesC16.pinsParts_c16))
    (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_f2 hww)
    (ConLecheX86.F2.Compose.Supply.FnC16.st_mk_app_c16 (ro := ro))
    (ConLecheX86.F2.Compose.Supply.FnC16.st_mk_lam_c16 (ro := ro))
    (ConLecheX86.F2.Compose.Supply.FnC16.st_mk_pi_c16 (ro := ro))
    (ConLecheX86.F2.Compose.Supply.FnC16.st_mk_let_c16 (ro := ro))
    (ConLecheX86.F2.Compose.Supply.FnC16.st_mk_proj_c16 (ro := ro))
    (ConLecheX86.F2.Compose.Supply.RestIMcArgsA.st_mk_fvar_c16 (ro := ro))
    hI hD

end ConLecheX86.F2.Compose.Supply.DivModAt
