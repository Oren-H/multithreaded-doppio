import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Compose.Supply.FrVMakers
import ConLecheX86.F2.Compose.Supply.TablesKeepFrV
import ConLecheX86.F2.Prove.F1.MakerTwinsA
import ConLecheX86.F2.Prove.F1.TwinMakersD
import ConLecheX86.F2.Prove.F1.TwinMakersC
import ConLecheX86.F2.Prove.F1.TwinMakersB
import ConLecheX86.F2.Prove.F1.PaByteVal
import ConLecheX86.F2.Prove.F10.BiInit.Defs

open Kraken.X64

open X86WP X86WP.Mech
open ConLecheX86.F2.Prove.F10.FrMain (frV)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs BiMakers0)
open ConLecheX86.F2.Compose.Supply.FrVMakers

namespace ConLecheX86.F2.Compose.Supply.AppliersFrV

variable [XHost] {T : BiTabs} {dg : Nat}

/-! ## The three hot appliers (TablesKeep2 at `frV T`, native makers) -/

theorem app_frV (hTK : ConLecheX86.Prove.Store.TablesKeep2 (frV T)) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_app k) (hdg : dg + 16 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app")) :
    (ConLecheX86.F2.Prove.F1.PaApp.paAppCT (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_app") :=
  (ConLecheX86.F2.Prove.F1.PaApp.pa_app_meetsT hk _ hTK hdg hmk)

theorem pi_frV (hTK : ConLecheX86.Prove.Store.TablesKeep2 (frV T)) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_pi k) (hdg : dg + 16 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.mkPiC.Meets dg (Kraken.Labels.label! "st_mk_pi")) :
    (ConLecheX86.F2.Prove.F1.PaPi.paPiCT (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_pi") :=
  (ConLecheX86.F2.Prove.F1.PaPi.pa_pi_meetsT hk _ hTK hdg hmk)

theorem lam_frV (hTK : ConLecheX86.Prove.Store.TablesKeep2 (frV T)) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_lam k) (hdg : dg + 16 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.mkLamC.Meets dg (Kraken.Labels.label! "st_mk_lam")) :
    (ConLecheX86.F2.Prove.F1.PaLam.paLamCT (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_lam") :=
  (ConLecheX86.F2.Prove.F1.PaLam.pa_lam_meetsT hk _ hTK hdg hmk)

/-! ## The appliers whose makers bi_init's `BiMakers0 T` gives -/

theorem const_frV (hM : BiMakers0 T) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_const k) (hdc : dg + 32 < 2 ^ 64) :
    (ConLecheX86.F2.Prove.F1.PaConst.paConstCT (frV T)).Meets (dg + 32) (Kraken.Labels.label! "pa_const") :=
  ConLecheX86.F2.Prove.F1.PaConst.pa_const_meetsT hk _ declOK_frV hdc
    (fun hs => mkLListVC_frV (ConLecheX86.Compose.Bridge.B11.meets_any (hM.llist hs) dg))
    (mkConstVC_frV (ConLecheX86.Compose.Bridge.B11.meets_any hM.const dg))

theorem lsucc_frV (hM : BiMakers0 T) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_lsucc k) (hdg : dg + 16 < 2 ^ 64) :
    (ConLecheX86.F2.Prove.F1.PaLSucc.paLSuccCT (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_lsucc") :=
  (ConLecheX86.F2.Prove.F1.PaLSucc.pa_lsucc_meetsT hk _ hdg
    (mkLSuccVC_frV (ConLecheX86.Compose.Bridge.B11.meets_any hM.lsucc dg)))

theorem lmax_frV (hM : BiMakers0 T) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_lmax k) (hdg : dg + 16 < 2 ^ 64) :
    (ConLecheX86.F2.Prove.F1.PaLMax.paLMaxCT (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_lmax") :=
  (ConLecheX86.F2.Prove.F1.PaLMax.pa_lmax_meetsT hk _ hdg
    (mkLMaxVC_frV (ConLecheX86.Compose.Bridge.B11.meets_any hM.lmax dg)))

theorem lparam_frV (hM : BiMakers0 T) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_lparam k) (hdg : dg + 16 < 2 ^ 64) :
    (ConLecheX86.F2.Prove.F1.PaLParam.paLParamCT (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_lparam") :=
  (ConLecheX86.F2.Prove.F1.PaLParam.pa_lparam_meetsT hk _ hdg
    (mkLParamVC_frV (ConLecheX86.Compose.Bridge.B11.meets_any hM.lparam dg)))

theorem bvar_frV (hM : BiMakers0 T) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.pa_bvar k) (hdg : dg + 16 < 2 ^ 64) :
    (ConLecheX86.F2.Prove.F1.PaBVar.paBVarCT (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_bvar") :=
  (ConLecheX86.F2.Prove.F1.PaBVar.pa_bvar_meetsT hk _ hdg
    (mkBVarVC_frV (ConLecheX86.Compose.Bridge.B11.meets_any hM.bvar dg)))

theorem sort_frV (hM : BiMakers0 T) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_sort k) (hdg : dg + 16 < 2 ^ 64) :
    (ConLecheX86.F2.Prove.F1.PaSort.paSortCT (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_sort") :=
  (ConLecheX86.F2.Prove.F1.PaSort.pa_sort_meetsT hk _ hdg
    (mkSortVC_frV (ConLecheX86.Compose.Bridge.B11.meets_any hM.sort dg)))

theorem nstr_frV (hM : BiMakers0 T) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_nstr k) (hdg : dg + 16 < 2 ^ 64)
    (hmis : ∀ x : String, (ConLecheX86.F2.Prove.Store.internStrVC T.V x).Meets dg
      (Kraken.Labels.label! "st_intern_str")) :
    (ConLecheX86.F2.Prove.F1.PaNStr.paNStrCT (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_nstr") :=
  (ConLecheX86.F2.Prove.F1.PaNStr.pa_nstr_meetsT hk _ hdg (fun x => internStrVC_frV (hmis x))
    (mkNStrVC_frV (ConLecheX86.Compose.Bridge.B11.meets_any hM.nstr dg)))

/-! ## The appliers whose makers are the eight premises at `T.V` -/

theorem nnum_frV {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_nnum k) (hdg : dg + 16 < 2 ^ 64)
    (hmnn : (ConLecheX86.F2.Prove.Store.mkNNumVC T.V).Meets dg (Kraken.Labels.label! "st_mk_nnum")) :
    (ConLecheX86.F2.Prove.F1.PaNNum.paNNumCT (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_nnum") :=
  (ConLecheX86.F2.Prove.F1.PaNNum.pa_nnum_meetsT hk _ hdg (mkNNumVC_frV hmnn))

theorem limax_frV {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_limax k) (hdg : dg + 16 < 2 ^ 64)
    (hmli : (ConLecheX86.F2.Prove.Store.mkLIMaxVC T.V).Meets dg (Kraken.Labels.label! "st_mk_limax")) :
    (ConLecheX86.F2.Prove.F1.PaLIMax.paLIMaxCT (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_limax") :=
  (ConLecheX86.F2.Prove.F1.PaLIMax.pa_limax_meetsT hk _ hdg (mkLIMaxVC_frV hmli))

theorem let_frV {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_let k) (hdg : dg + 16 < 2 ^ 64)
    (hmle : (ConLecheX86.F2.Prove.Store.mkLetVC T.V).Meets dg (Kraken.Labels.label! "st_mk_let")) :
    (ConLecheX86.F2.Prove.F1.PaLet.paLetCT (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_let") :=
  (ConLecheX86.F2.Prove.F1.PaLet.pa_let_meetsT hk _ hdg (mkLetVC_frV hmle))

theorem proj_frV {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_proj k) (hdg : dg + 16 < 2 ^ 64)
    (hmpj : (ConLecheX86.F2.Prove.Store.mkProjVC T.V).Meets dg (Kraken.Labels.label! "st_mk_proj")) :
    (ConLecheX86.F2.Prove.F1.PaProj.paProjCT (frV T)).Meets (dg + 16) (Kraken.Labels.label! "pa_proj") :=
  (ConLecheX86.F2.Prove.F1.PaProj.pa_proj_meetsT hk _ declOK_frV hdg (mkProjVC_frV hmpj))

theorem natval_frV {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_natval k) (hdg : dg + 16 < 2 ^ 64)
    (hmnl : ∀ lr, (ConLecheX86.F2.Prove.Store.mkNatLitVC T.V lr).Meets dg (Kraken.Labels.label! "st_mk_natlit"))
    (hmfd : ∀ lr ds, (ConLecheX86.F2.Prove.F1.PaNatVal.fromDecVC T.V lr ds).Meets dg
      (Kraken.Labels.label! "nat_from_dec")) :
    ∀ lr, (ConLecheX86.F2.Prove.F1.PaNatVal.paNatValCT (frV T) lr).Meets (dg + 16)
      (Kraken.Labels.label! "pa_natval") := fun lr =>
  (ConLecheX86.F2.Prove.F1.PaNatVal.pa_natval_meetsT hk _ lr hdg (mkNatLitVC_frV (hmnl lr))
    (fun ds => fromDecVC_frV (hmfd lr ds)))

theorem strval_frV {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pa_strval k) (hdg : dg + 16 < 2 ^ 64)
    (hmis : ∀ x : String, (ConLecheX86.F2.Prove.Store.internStrVC T.V x).Meets dg
      (Kraken.Labels.label! "st_intern_str"))
    (hmsl : ∀ lr, (ConLecheX86.F2.Prove.Store.mkStrLitVC T.V lr).Meets dg (Kraken.Labels.label! "st_mk_strlit")) :
    ∀ lr, (ConLecheX86.F2.Prove.F1.PaStrVal.paStrValCT (frV T) lr).Meets (dg + 16)
      (Kraken.Labels.label! "pa_strval") := fun lr =>
  (ConLecheX86.F2.Prove.F1.PaStrVal.pa_strval_meetsT hk _ lr hdg (fun x => internStrVC_frV (hmis x))
    (mkStrLitVC_frV (hmsl lr)))

/-- `pa_byteval` at `frV T`, from `st_intern_str` on any byte string and `st_mk_bytelit` at `T.V`. -/
theorem byteval_frV {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PaByteVal.code k) (hdg : dg + 16 < 2 ^ 64)
    (hmib : ∀ b : ByteArray, (ConLecheX86.F2.Prove.Store.internBytesVC T.V b).Meets dg
      (Kraken.Labels.label! "st_intern_str"))
    (hmbl : ∀ lr, (ConLecheX86.F2.Prove.Store.mkByteLitVC T.V lr).Meets dg (Kraken.Labels.label! "st_mk_bytelit")) :
    ∀ lr, (ConLecheX86.F2.Prove.F1.PaByteVal.paByteValCT (frV T) lr).Meets (dg + 16)
      (Kraken.Labels.label! "pa_byteval") := fun lr =>
  (ConLecheX86.F2.Prove.F1.PaByteVal.pa_byteval_meets_code hk _ lr hdg (fun b => internBytesVC_frV (hmib b))
    (mkByteLitVC_frV (hmbl lr)))

universe u

section Fam
variable {ι : Sort u} {Tf : ι → BiTabs}

theorem app_fam (hTK : ∀ i, ConLecheX86.Prove.Store.TablesKeep2 (frV (Tf i))) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_app k) (hdg : dg + 16 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets dg (Kraken.Labels.label! "st_mk_app")) :
    ∀ i, (ConLecheX86.F2.Prove.F1.PaApp.paAppCT (frV (Tf i))).Meets (dg + 16) (Kraken.Labels.label! "pa_app") :=
  fun i => app_frV (hTK i) hk hdg hmk

theorem pi_fam (hTK : ∀ i, ConLecheX86.Prove.Store.TablesKeep2 (frV (Tf i))) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_pi k) (hdg : dg + 16 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.mkPiC.Meets dg (Kraken.Labels.label! "st_mk_pi")) :
    ∀ i, (ConLecheX86.F2.Prove.F1.PaPi.paPiCT (frV (Tf i))).Meets (dg + 16) (Kraken.Labels.label! "pa_pi") :=
  fun i => pi_frV (hTK i) hk hdg hmk

theorem lam_fam (hTK : ∀ i, ConLecheX86.Prove.Store.TablesKeep2 (frV (Tf i))) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_lam k) (hdg : dg + 16 < 2 ^ 64)
    (hmk : ConLecheX86.F2.Prove.Store.mkLamC.Meets dg (Kraken.Labels.label! "st_mk_lam")) :
    ∀ i, (ConLecheX86.F2.Prove.F1.PaLam.paLamCT (frV (Tf i))).Meets (dg + 16) (Kraken.Labels.label! "pa_lam") :=
  fun i => lam_frV (hTK i) hk hdg hmk

theorem const_fam (hM : ∀ i, BiMakers0 (Tf i)) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_const k) (hdc : dg + 32 < 2 ^ 64) :
    ∀ i, (ConLecheX86.F2.Prove.F1.PaConst.paConstCT (frV (Tf i))).Meets (dg + 32)
      (Kraken.Labels.label! "pa_const") :=
  fun i => const_frV (hM i) hk hdc

theorem lsucc_fam (hM : ∀ i, BiMakers0 (Tf i)) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_lsucc k) (hdg : dg + 16 < 2 ^ 64) :
    ∀ i, (ConLecheX86.F2.Prove.F1.PaLSucc.paLSuccCT (frV (Tf i))).Meets (dg + 16)
      (Kraken.Labels.label! "pa_lsucc") :=
  fun i => lsucc_frV (hM i) hk hdg

theorem lmax_fam (hM : ∀ i, BiMakers0 (Tf i)) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_lmax k) (hdg : dg + 16 < 2 ^ 64) :
    ∀ i, (ConLecheX86.F2.Prove.F1.PaLMax.paLMaxCT (frV (Tf i))).Meets (dg + 16)
      (Kraken.Labels.label! "pa_lmax") :=
  fun i => lmax_frV (hM i) hk hdg

theorem lparam_fam (hM : ∀ i, BiMakers0 (Tf i)) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_lparam k) (hdg : dg + 16 < 2 ^ 64) :
    ∀ i, (ConLecheX86.F2.Prove.F1.PaLParam.paLParamCT (frV (Tf i))).Meets (dg + 16)
      (Kraken.Labels.label! "pa_lparam") :=
  fun i => lparam_frV (hM i) hk hdg

theorem bvar_fam (hM : ∀ i, BiMakers0 (Tf i)) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.pa_bvar k) (hdg : dg + 16 < 2 ^ 64) :
    ∀ i, (ConLecheX86.F2.Prove.F1.PaBVar.paBVarCT (frV (Tf i))).Meets (dg + 16)
      (Kraken.Labels.label! "pa_bvar") :=
  fun i => bvar_frV (hM i) hk hdg

theorem sort_fam (hM : ∀ i, BiMakers0 (Tf i)) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_sort k) (hdg : dg + 16 < 2 ^ 64) :
    ∀ i, (ConLecheX86.F2.Prove.F1.PaSort.paSortCT (frV (Tf i))).Meets (dg + 16)
      (Kraken.Labels.label! "pa_sort") :=
  fun i => sort_frV (hM i) hk hdg

theorem nstr_fam (hM : ∀ i, BiMakers0 (Tf i)) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_nstr k) (hdg : dg + 16 < 2 ^ 64)
    (hmis : ∀ i (x : String), (ConLecheX86.F2.Prove.Store.internStrVC (Tf i).V x).Meets dg
      (Kraken.Labels.label! "st_intern_str")) :
    ∀ i, (ConLecheX86.F2.Prove.F1.PaNStr.paNStrCT (frV (Tf i))).Meets (dg + 16)
      (Kraken.Labels.label! "pa_nstr") :=
  fun i => nstr_frV (hM i) hk hdg (hmis i)

theorem nnum_fam {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_nnum k) (hdg : dg + 16 < 2 ^ 64)
    (hmnn : ∀ i, (ConLecheX86.F2.Prove.Store.mkNNumVC (Tf i).V).Meets dg (Kraken.Labels.label! "st_mk_nnum")) :
    ∀ i, (ConLecheX86.F2.Prove.F1.PaNNum.paNNumCT (frV (Tf i))).Meets (dg + 16)
      (Kraken.Labels.label! "pa_nnum") :=
  fun i => nnum_frV hk hdg (hmnn i)

theorem limax_fam {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_limax k) (hdg : dg + 16 < 2 ^ 64)
    (hmli : ∀ i, (ConLecheX86.F2.Prove.Store.mkLIMaxVC (Tf i).V).Meets dg (Kraken.Labels.label! "st_mk_limax")) :
    ∀ i, (ConLecheX86.F2.Prove.F1.PaLIMax.paLIMaxCT (frV (Tf i))).Meets (dg + 16)
      (Kraken.Labels.label! "pa_limax") :=
  fun i => limax_frV hk hdg (hmli i)

theorem let_fam {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_let k) (hdg : dg + 16 < 2 ^ 64)
    (hmle : ∀ i, (ConLecheX86.F2.Prove.Store.mkLetVC (Tf i).V).Meets dg (Kraken.Labels.label! "st_mk_let")) :
    ∀ i, (ConLecheX86.F2.Prove.F1.PaLet.paLetCT (frV (Tf i))).Meets (dg + 16)
      (Kraken.Labels.label! "pa_let") :=
  fun i => let_frV hk hdg (hmle i)

theorem proj_fam {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_proj k) (hdg : dg + 16 < 2 ^ 64)
    (hmpj : ∀ i, (ConLecheX86.F2.Prove.Store.mkProjVC (Tf i).V).Meets dg (Kraken.Labels.label! "st_mk_proj")) :
    ∀ i, (ConLecheX86.F2.Prove.F1.PaProj.paProjCT (frV (Tf i))).Meets (dg + 16)
      (Kraken.Labels.label! "pa_proj") :=
  fun i => proj_frV hk hdg (hmpj i)

theorem natval_fam {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_natval k) (hdg : dg + 16 < 2 ^ 64)
    (hmnl : ∀ i lr, (ConLecheX86.F2.Prove.Store.mkNatLitVC (Tf i).V lr).Meets dg
      (Kraken.Labels.label! "st_mk_natlit"))
    (hmfd : ∀ i lr ds, (ConLecheX86.F2.Prove.F1.PaNatVal.fromDecVC (Tf i).V lr ds).Meets dg
      (Kraken.Labels.label! "nat_from_dec")) :
    ∀ i lr, (ConLecheX86.F2.Prove.F1.PaNatVal.paNatValCT (frV (Tf i)) lr).Meets (dg + 16)
      (Kraken.Labels.label! "pa_natval") :=
  fun i => natval_frV hk hdg (hmnl i) (hmfd i)

theorem strval_fam {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pa_strval k) (hdg : dg + 16 < 2 ^ 64)
    (hmis : ∀ i (x : String), (ConLecheX86.F2.Prove.Store.internStrVC (Tf i).V x).Meets dg
      (Kraken.Labels.label! "st_intern_str"))
    (hmsl : ∀ i lr, (ConLecheX86.F2.Prove.Store.mkStrLitVC (Tf i).V lr).Meets dg
      (Kraken.Labels.label! "st_mk_strlit")) :
    ∀ i lr, (ConLecheX86.F2.Prove.F1.PaStrVal.paStrValCT (frV (Tf i)) lr).Meets (dg + 16)
      (Kraken.Labels.label! "pa_strval") :=
  fun i => strval_frV hk hdg (hmis i) (hmsl i)

theorem byteval_fam {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PaByteVal.code k) (hdg : dg + 16 < 2 ^ 64)
    (hmib : ∀ i (b : ByteArray), (ConLecheX86.F2.Prove.Store.internBytesVC (Tf i).V b).Meets dg
      (Kraken.Labels.label! "st_intern_str"))
    (hmbl : ∀ i lr, (ConLecheX86.F2.Prove.Store.mkByteLitVC (Tf i).V lr).Meets dg
      (Kraken.Labels.label! "st_mk_bytelit")) :
    ∀ i lr, (ConLecheX86.F2.Prove.F1.PaByteVal.paByteValCT (frV (Tf i)) lr).Meets (dg + 16)
      (Kraken.Labels.label! "pa_byteval") :=
  fun i => byteval_frV hk hdg (hmib i) (hmbl i)

end Fam

end ConLecheX86.F2.Compose.Supply.AppliersFrV
