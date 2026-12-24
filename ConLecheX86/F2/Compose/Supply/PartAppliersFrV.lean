import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Compose.Supply.FrVMakers
import ConLecheX86.F2.Compose.Supply.TablesKeepFrV
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F1.Gap.PaApp
import ConLecheX86.F2.Prove.F1.Gap.PaPi
import ConLecheX86.F2.Prove.F1.Gap.PaLam
import ConLecheX86.F2.Prove.F1.Gap.PaBVar
import ConLecheX86.F2.Prove.F1.Gap.PaSort
import ConLecheX86.F2.Prove.F1.Gap.PaConst
import ConLecheX86.F2.Prove.F1.Gap.PaLet
import ConLecheX86.F2.Prove.F1.Gap.PaProj
import ConLecheX86.F2.Prove.F1.Gap.PaNStr
import ConLecheX86.F2.Prove.F1.Gap.PaNNum
import ConLecheX86.F2.Prove.F1.Gap.PaLSucc
import ConLecheX86.F2.Prove.F1.Gap.PaLMax
import ConLecheX86.F2.Prove.F1.Gap.PaLIMax
import ConLecheX86.F2.Prove.F1.Gap.PaLParam
import ConLecheX86.F2.Prove.F1.Gap.PaNatVal
import ConLecheX86.F2.Prove.F1.Gap.PaStrVal
import ConLecheX86.F2.Prove.F1.Gap.PaByteVal
import ConLecheX86.F2.Prove.F1.Gap.PaByteValText
import ConLecheX86.F2.Prove.F1.Gap.PaStrValText
import ConLecheX86.F2.Prove.F1.Gap.PaNatValText
import ConLecheX86.F2.Prove.F1.Gap.PaLParamText
import ConLecheX86.F2.Prove.F1.Gap.PaLIMaxText
import ConLecheX86.F2.Prove.F1.Gap.PaLMaxText
import ConLecheX86.F2.Prove.F1.Gap.PaLSuccText
import ConLecheX86.F2.Prove.F1.Gap.PaNNumText
import ConLecheX86.F2.Prove.F1.Gap.PaNStrText
import ConLecheX86.F2.Prove.F1.Gap.PaProjText
import ConLecheX86.F2.Prove.F1.Gap.PaLetText
import ConLecheX86.F2.Prove.F1.Gap.PaConstText
import ConLecheX86.F2.Prove.F1.Gap.PaSortText
import ConLecheX86.F2.Prove.F1.Gap.PaBVarText
import ConLecheX86.F2.Prove.F1.Gap.PaLamText
import ConLecheX86.F2.Prove.F1.Gap.PaPiText
import ConLecheX86.F2.Prove.F1.Gap.PaAppText

open Kraken.X64

open X86WP X86WP.Mech
open ConLecheX86.F2.Prove.F10.FrMain (frV)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs BiMakers0)
open ConLecheX86.F2.Compose.Supply.FrVMakers
open ConLecheX86.F2.Prove.F1.IdTail (gapC)

namespace ConLecheX86.F2.Compose.Supply.AppliersFrV

variable [XHost] {T : BiTabs} {dg : Nat}

/-- **`pa_gap`** at its place in the text. -/
theorem gap_meets_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_gap k) : gapC.Meets 0 (Kraken.Labels.label! "pa_gap") :=
  ConLecheX86.F2.Prove.F1.IdTail.gap_meets ((show ConLecheX86.Text.Version26.fn.pa_gap = ConLecheX86.F2.Prove.F1.IdTail.gap by rfl) ▸ hk)

/-! ## The hot appliers (`TablesKeep2` at `frV T`, native makers) -/

theorem app_frV (hTK : ConLecheX86.Prove.Store.TablesKeep2 (frV T)) (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app")) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_app k) (hdg : dg + 16 < 2 ^ 64) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    (ConLecheX86.F2.Prove.F1.Gap.PaApp.paAppG (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_app") :=
  ConLecheX86.F2.Prove.F1.Gap.PaApp.pa_app_meetsG hk _ hTK hdg hmk hgap

theorem pi_frV (hTK : ConLecheX86.Prove.Store.TablesKeep2 (frV T)) (hmk : ConLecheX86.F2.Prove.Store.mkPiC.Meets dg (Kraken.Labels.label! "st_mk_pi")) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_pi k) (hdg : dg + 16 < 2 ^ 64) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    (ConLecheX86.F2.Prove.F1.Gap.PaPi.paPiG (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_pi") :=
  ConLecheX86.F2.Prove.F1.Gap.PaPi.pa_pi_meetsG hk _ hTK hdg hmk hgap

theorem lam_frV (hTK : ConLecheX86.Prove.Store.TablesKeep2 (frV T)) (hmk : ConLecheX86.F2.Prove.Store.mkLamC.Meets dg (Kraken.Labels.label! "st_mk_lam")) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_lam k) (hdg : dg + 16 < 2 ^ 64) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    (ConLecheX86.F2.Prove.F1.Gap.PaLam.paLamG (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_lam") :=
  ConLecheX86.F2.Prove.F1.Gap.PaLam.pa_lam_meetsG hk _ hTK hdg hmk hgap

/-! ## The appliers whose makers `BiMakers0 T` gives -/

theorem const_frV (hM : BiMakers0 T) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_const k) (hdg : dg + 48 < 2 ^ 64) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    (ConLecheX86.F2.Prove.F1.Gap.PaConst.paConstG (frV T)).Meets (dg + 48) (Kraken.Labels.label! "pa_const") :=
  ConLecheX86.F2.Prove.F1.Gap.PaConst.pa_const_meetsG hk _ declOK_frV hdg (fun hs => mkLListVC_frV (ConLecheX86.Compose.Bridge.B11.meets_any (hM.llist hs) dg))
    (mkConstVC_frV (ConLecheX86.Compose.Bridge.B11.meets_any hM.const dg)) hgap

theorem lsucc_frV (hM : BiMakers0 T) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_lsucc k) (hdg : dg + 16 < 2 ^ 64) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    (ConLecheX86.F2.Prove.F1.Gap.PaLSucc.paLSuccG (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_lsucc") :=
  ConLecheX86.F2.Prove.F1.Gap.PaLSucc.pa_lsucc_meets hk _ hdg (mkLSuccVC_frV (ConLecheX86.Compose.Bridge.B11.meets_any hM.lsucc dg)) hgap

theorem lmax_frV (hM : BiMakers0 T) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_lmax k) (hdg : dg + 16 < 2 ^ 64) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    (ConLecheX86.F2.Prove.F1.Gap.PaLMax.paLMaxG (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_lmax") :=
  ConLecheX86.F2.Prove.F1.Gap.PaLMax.pa_lmax_meets hk _ hdg (mkLMaxVC_frV (ConLecheX86.Compose.Bridge.B11.meets_any hM.lmax dg)) hgap

theorem lparam_frV (hM : BiMakers0 T) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_lparam k) (hdg : dg + 16 < 2 ^ 64) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    (ConLecheX86.F2.Prove.F1.Gap.PaLParam.paLParamG (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_lparam") :=
  ConLecheX86.F2.Prove.F1.Gap.PaLParam.pa_lparam_meets hk _ hdg (mkLParamVC_frV (ConLecheX86.Compose.Bridge.B11.meets_any hM.lparam dg)) hgap

theorem bvar_frV (hM : BiMakers0 T) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_bvar k) (hdg : dg + 16 < 2 ^ 64) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    (ConLecheX86.F2.Prove.F1.Gap.PaBVar.paBVarG (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_bvar") :=
  ConLecheX86.F2.Prove.F1.Gap.PaBVar.pa_bvar_meetsG hk _ hdg (mkBVarVC_frV (ConLecheX86.Compose.Bridge.B11.meets_any hM.bvar dg)) hgap

theorem sort_frV (hM : BiMakers0 T) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_sort k) (hdg : dg + 16 < 2 ^ 64) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    (ConLecheX86.F2.Prove.F1.Gap.PaSort.paSortG (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_sort") :=
  ConLecheX86.F2.Prove.F1.Gap.PaSort.pa_sort_meets hk _ hdg (mkSortVC_frV (ConLecheX86.Compose.Bridge.B11.meets_any hM.sort dg)) hgap

theorem nstr_frV (hM : BiMakers0 T) (hmis : ∀ x : String, (ConLecheX86.F2.Prove.Store.internStrVC T.V x).Meets dg (Kraken.Labels.label! "st_intern_str")) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_nstr k) (hdg : dg + 32 < 2 ^ 64) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    (ConLecheX86.F2.Prove.F1.Gap.PaNStr.paNStrG (frV T)).Meets (dg + 32) (Kraken.Labels.label! "pa_nstr") :=
  ConLecheX86.F2.Prove.F1.Gap.PaNStr.pa_nstr_meets hk _ hdg (fun x => internStrVC_frV (hmis x)) (mkNStrVC_frV (ConLecheX86.Compose.Bridge.B11.meets_any hM.nstr dg)) hgap

/-! ## The appliers whose makers are premises at `T.V` -/

theorem nnum_frV (hmnn : (ConLecheX86.F2.Prove.Store.mkNNumVC T.V).Meets dg (Kraken.Labels.label! "st_mk_nnum")) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_nnum k) (hdg : dg + 16 < 2 ^ 64) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    (ConLecheX86.F2.Prove.F1.Gap.PaNNum.paNNumG (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_nnum") :=
  ConLecheX86.F2.Prove.F1.Gap.PaNNum.pa_nnum_meets hk _ hdg (mkNNumVC_frV hmnn) hgap

theorem limax_frV (hmli : (ConLecheX86.F2.Prove.Store.mkLIMaxVC T.V).Meets dg (Kraken.Labels.label! "st_mk_limax")) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_limax k) (hdg : dg + 16 < 2 ^ 64) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    (ConLecheX86.F2.Prove.F1.Gap.PaLIMax.paLIMaxG (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_limax") :=
  ConLecheX86.F2.Prove.F1.Gap.PaLIMax.pa_limax_meets hk _ hdg (mkLIMaxVC_frV hmli) hgap

theorem let_frV (hmle : (ConLecheX86.F2.Prove.Store.mkLetVC T.V).Meets dg (Kraken.Labels.label! "st_mk_let")) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_let k) (hdg : dg + 16 < 2 ^ 64) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    (ConLecheX86.F2.Prove.F1.Gap.applyG (frV T) .expr ConLecheX86.Model.Parse.exprEntryF2 ConLecheX86.Prove.F1.PaLet.regs).Meets (dg + 16) (Kraken.Labels.label! "pa_let") :=
  ConLecheX86.F2.Prove.F1.Gap.PaLet.pa_let_meets hk _ hdg hgap (mkLetVC_frV hmle)

theorem proj_frV (hmpj : (ConLecheX86.F2.Prove.Store.mkProjVC T.V).Meets dg (Kraken.Labels.label! "st_mk_proj")) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_proj k) (hdg : dg + 16 < 2 ^ 64) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    (ConLecheX86.F2.Prove.F1.Gap.applyG (frV T) .expr ConLecheX86.Model.Parse.exprEntryF2 ConLecheX86.Prove.F1.PaProj.regs).Meets (dg + 16) (Kraken.Labels.label! "pa_proj") :=
  ConLecheX86.F2.Prove.F1.Gap.PaProj.pa_proj_meets hk _ declOK_frV hdg hgap (mkProjVC_frV hmpj)

theorem natval_frV (hmnl : ∀ lr, (ConLecheX86.F2.Prove.Store.mkNatLitVC T.V lr).Meets dg (Kraken.Labels.label! "st_mk_natlit"))
    (hmfd : ∀ lr ds, (ConLecheX86.F2.Prove.F1.PaNatVal.fromDecVC T.V lr ds).Meets dg (Kraken.Labels.label! "nat_from_dec")) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_natval k) (hdg : dg + 16 < 2 ^ 64) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    ∀ lr, (ConLecheX86.F2.Prove.F1.Gap.PaNatVal.natGB (frV T) lr).Meets (dg + 16) (Kraken.Labels.label! "pa_natval") :=
  fun lr => ConLecheX86.F2.Prove.F1.Gap.PaNatVal.pa_natval_meets hk _ lr hdg hgap (mkNatLitVC_frV (hmnl lr)) (fun ds => fromDecVC_frV (hmfd lr ds))

theorem strval_frV (hmis : ∀ x : String, (ConLecheX86.F2.Prove.Store.internStrVC T.V x).Meets dg (Kraken.Labels.label! "st_intern_str"))
    (hmsl : ∀ lr, (ConLecheX86.F2.Prove.Store.mkStrLitVC T.V lr).Meets dg (Kraken.Labels.label! "st_mk_strlit")) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_strval k) (hdg : dg + 16 < 2 ^ 64) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    ∀ lr, (ConLecheX86.F2.Prove.F1.Gap.PaStrVal.litGB (frV T) lr).Meets (dg + 16) (Kraken.Labels.label! "pa_strval") :=
  fun lr => ConLecheX86.F2.Prove.F1.Gap.PaStrVal.pa_strval_meets hk _ lr hdg hgap (fun x => internStrVC_frV (hmis x)) (mkStrLitVC_frV (hmsl lr))

theorem byteval_frV (hmib : ∀ b : ByteArray, (ConLecheX86.F2.Prove.Store.internBytesVC T.V b).Meets dg (Kraken.Labels.label! "st_intern_str"))
    (hmbl : ∀ lr, (ConLecheX86.F2.Prove.Store.mkByteLitVC T.V lr).Meets dg (Kraken.Labels.label! "st_mk_bytelit")) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_byteval k) (hdg : dg + 16 < 2 ^ 64) (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) :
    ∀ lr, (ConLecheX86.F2.Prove.F1.Gap.PaByteVal.litGB (frV T) lr).Meets (dg + 16) (Kraken.Labels.label! "pa_byteval") :=
  fun lr => ConLecheX86.F2.Prove.F1.Gap.PaByteVal.pa_byteval_meets hk _ lr hdg hgap (fun b => internBytesVC_frV (hmib b)) (mkByteLitVC_frV (hmbl lr))

end ConLecheX86.F2.Compose.Supply.AppliersFrV
