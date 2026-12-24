import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F9.ArmsInstallQuotMB
import ConLecheX86.F2.Prove.F9.ArmsLink
import ConLecheX86.F2.Compose.Supply.QaOutMapC16B
import ConLecheX86.F2.Compose.Bridge.InstallQuotFresh
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.WalkWk
import ConLecheX86.F2.Compose.OuterKeep
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterKeep
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.OuterF11M
import ConLecheX86.F2.Compose.OuterFront
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.F2.Prove.Env.InstallCv
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.MkLParam2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkLParam2Text
import ConLecheX86.F2.Prove.Store.MkBVar2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text
import ConLecheX86.F2.Prove.Env.InstallCvText

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt viewsAt)
open ConLecheX86.F2.Compose.OuterAll (KeepAcross PinsSame)

namespace ConLecheX86.F2.Compose.Supply.QaInstallC16

/-! ## The outer areas across the install at the map -/

theorem f11M_keep_pins [XHost] {L2 : ConLecheX86.Model.Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) :
    KeepAcross (ConLecheX86.F2.Compose.OuterF11M.outer (L2 := L2) M) PinsSame :=
  fun _ _ σ _ o _ => ⟨o, (ConLecheX86.F2.Compose.OuterF11M.outer M).grows_refl σ o, fun _ h => h⟩

/-- **The front's part is kept across every step that keeps the pins**: the same ghost, the same cells. -/
theorem front_keep_pins [XHost] {L2 : ConLecheX86.Model.Lim2} :
    KeepAcross (ConLecheX86.F2.Compose.OuterFront.outer (L2 := L2)) PinsSame :=
  fun _ _ σ _ P _ => ⟨P, (ConLecheX86.F2.Compose.OuterFront.outer (L2 := L2)).grows_refl σ P, fun _ h => h⟩

/-- **The cap words' part at a map is kept across every step that grows the store and keeps the pins**: the
store's capacity is kept (`Store.Ext.cap`), and the part reads nothing else of the state. -/
theorem capOuterM_keep [XHost] {L2 : ConLecheX86.Model.Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (Lw : Nat) : KeepAcross (ConLecheX86.F2.Compose.OuterCap.capOuterM (L2 := L2) M Lw) PinsSame :=
  fun _ _ _ _ o hr => ⟨o, rfl, ConLecheX86.F2.Compose.OuterCap.capOuterM_cells_ext hr.1.cap⟩

/-- **The map's outer part is kept across such a step**: the pins' part, F11's, the front's and the cap words'. -/
theorem theOuterCM_keep [XHost] {L2 : ConLecheX86.Model.Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (Lw : Nat) :
    KeepAcross (ConLecheX86.F2.Compose.OuterCap.theOuterCM (L2 := L2) (ConLecheX86.F2.Compose.OuterF11M.outer M)
      ConLecheX86.F2.Compose.OuterFront.outer M Lw) PinsSame :=
  ConLecheX86.F2.Compose.OuterAll.prod_keep
    (ConLecheX86.F2.Compose.OuterAll.prod_keep ConLecheX86.F2.Compose.OuterAll.C16.pins_keep
      (ConLecheX86.F2.Compose.OuterAll.prod_keep (f11M_keep_pins M) front_keep_pins))
    (capOuterM_keep M Lw)

theorem outerGapCM [XHost] {L2 : ConLecheX86.Model.Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (Lw : Nat) :
    ConLecheX86.F2.Prove.F9.Arms.BridgeEnv.InstallQuotOuterGap
      (ConLecheX86.F2.Compose.OuterCap.theOuterCM (L2 := L2) (ConLecheX86.F2.Compose.OuterF11M.outer M)
        ConLecheX86.F2.Compose.OuterFront.outer M Lw) :=
  fun S B σ σ' o _q _cv _c _st1 hw hq hi =>
    theOuterCM_keep M Lw S B σ σ' o (ConLecheX86.F2.Compose.OuterAll.installQuot_same hw hq hi)

theorem p_env_install_quot : ConLecheX86.Text.F2.fn.env_install_quot <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_env_install_quot

theorem p_env_install_cv : ConLecheX86.Text.F2.fn.env_install_cv <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_env_install_cv

theorem p_env_lit_res : ConLecheX86.Text.Version37.fn.env_lit_res <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_env_lit_res

theorem p_st_mk_lparam : ConLecheX86.Text.F2.fn.st_mk_lparam <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lparam

theorem p_st_mk_bvar : ConLecheX86.Text.Version37.fn.st_mk_bvar <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar

theorem p_st_mk_app : ConLecheX86.Text.Version37.fn.st_mk_app <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app

theorem p_st_mk_lam : ConLecheX86.Text.Version37.fn.st_mk_lam <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam

theorem p_st_gen_fix : ConLecheX86.Text.Version37.fn.st_gen_fix <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix

variable {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]

include ro

theorem installQuot_wTq_c16 :
    ∀ tv0 st0, (ConLecheX86.F2.Prove.Env.InstallQuot.installQuotC
      (ConLecheX86.F2.Prove.F9.Arms.BridgeEnv.wTq tv0 st0)).Meets ConLecheX86.Prove.Env.InstallQuot.D
        (Kraken.Labels.label! "env_install_quot") := by
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) p_env_install_quot
  obtain ⟨_, hkcv⟩ := HostOf.placed (ro := ro) p_env_install_cv
  obtain ⟨_, hklr⟩ := HostOf.placed (ro := ro) p_env_lit_res
  obtain ⟨_, hklp⟩ := HostOf.placed (ro := ro) p_st_mk_lparam
  obtain ⟨_, hkbv⟩ := HostOf.placed (ro := ro) p_st_mk_bvar
  obtain ⟨_, hkap⟩ := HostOf.placed (ro := ro) p_st_mk_app
  obtain ⟨_, hklm⟩ := HostOf.placed (ro := ro) p_st_mk_lam
  obtain ⟨_, hkgf⟩ := HostOf.placed (ro := ro) p_st_gen_fix
  exact ConLecheX86.F2.Compose.Bridge.QuotWhole.env_install_quot_meets_fresh hk
    (ConLecheX86.F2.Prove.Env.InstallCv.env_install_cv_meets hkcv
      (ConLecheX86.F2.Prove.Env.LitRes.env_lit_res_meets hklr))
    (ConLecheX86.F2.Prove.Env.LitRes.env_lit_res_meets hklr)
    (fun tv0 => ConLecheX86.F2.Compose.Bridge.B11.mkLParamVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG tv0)
      (ConLecheX86.F2.Prove.Store.MkLParam.st_mk_lparam_meets hklp
        (ConLecheX86.F2.Prove.Store.GenFix.st_gen_fix_meets_f2 hkgf)))
    (fun tv0 => ConLecheX86.F2.Compose.Bridge.B11.mkBVarVC_of_native (ConLecheX86.F2.Compose.Bridge.bvarPartG tv0)
      (ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 hkbv))
    (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hkap)
    (ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets hklm)

/-! ## The field at every map, and `QaOut` -/

theorem install_at (P : MapAt) (n : Nat) :
    (ConLecheX86.F2.Prove.F9.Arms.installQuotCR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole P.M (viewsAt P.M P.Lw P.is n).O
        (viewsAt P.M P.Lw P.is n).LR)).Meets 0 (Kraken.Labels.label! "env_install_quot") :=
  ConLecheX86.F2.Prove.F9.Arms.InstallQuotM.installQuot_bridgeM (viewsAt P.M P.Lw P.is n).O P.M
    (viewsAt P.M P.Lw P.is n).LR (installQuot_wTq_c16 (ro := ro)) (outerGapCM (L2 := P.M.lim2 n) P.M P.Lw)

theorem qaOut_c16 (P : MapAt) (n : Nat)
    (hpin : ConLecheX86.F2.Prove.F9.PinsB.QuotPin.pinHitC.Meets 0 (Kraken.Labels.label! "quot_pin_hit"))
    (hform : ConLecheX86.F2.Prove.F9.PinsB.QuotPin.formC.Meets 0 (Kraken.Labels.label! "quot_form_ok")) :
    ConLecheX86.F2.Prove.F9.Arms.Link.QaOut
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole P.M (viewsAt P.M P.Lw P.is n).O
        (viewsAt P.M P.Lw P.is n).LR) :=
  ConLecheX86.F2.Compose.Supply.QaOutMapC16.qaOut_at (ro := ro) P n hpin hform (install_at (ro := ro) P n)

end ConLecheX86.F2.Compose.Supply.QaInstallC16
