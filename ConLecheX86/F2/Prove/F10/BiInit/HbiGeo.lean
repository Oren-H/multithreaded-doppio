import ConLecheX86Text.Version29
import ConLecheX86.F2.Prove.F10.BiInit.LiftGeo
import ConLecheX86.F2.Prove.F10.BiInit.LiftGeoLit
import ConLecheX86.F2.Prove.F10.BiInit.LitLift
import ConLecheX86.F2.Prove.F10.BiInit.MeetsText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F10.BiInit.Geo

variable [XHost]

/-- **The premise `hbi` of `fr_main_meetsVW`** (relative to `bi_init`'s theorem, generic in the tables, `hbiT`, and the
seventeen makers' own contracts): `bi_init` with the literal word, for every word `lr`. -/
theorem hbi_geo (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (hbiT : ∀ T : ConLecheX86.F2.Prove.F10.BiInit.BiTabs, ConLecheX86.F2.Prove.F10.BiInit.BiMakers T →
      (ConLecheX86.F2.Prove.F10.BiInit.biInitC T).Meets 48 (Kraken.Labels.label! "bi_init"))
    (hstr : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets 0 (Kraken.Labels.label! "st_intern_str"))
    (hnanon : ConLecheX86.F2.Prove.F10.Mk0.mkNAnonC.Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    (hnstr : ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC.Meets 0 (Kraken.Labels.label! "st_mk_nstr"))
    (hlzero : ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hlsucc : ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hlmax : ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hlparam : ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC.Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hllist : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (hsort : ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hconst : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (hbvar : ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hfvar : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (happ : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hproj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hnatlit : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets 0 (Kraken.Labels.label! "st_mk_natlit")) :
    ∀ i0 lr, (ConLecheX86.F2.Prove.F10.BiInit.biInitLitC
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
        (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)) lr).Meets 48 (Kraken.Labels.label! "bi_init") :=
  fun i0 lr => ConLecheX86.F2.Prove.F10.BiInit.biInitLitC_of (hbiT _
    (ConLecheX86.F2.Prove.F10.BiInit.biMakers_litT lr
      (biMakers_geo M i0 hstr hnanon hnstr hlzero hlsucc hlmax hlparam hllist hsort hconst hbvar hfvar happ hlam hpi
        hproj)
      (ConLecheX86.F2.Prove.F10.BiInit.GeoLit.mkNatLitVC_geo M i0 hnatlit 0 lr)))

theorem hbi_closed (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version29.fn.bi_init k)
    (hstr : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets 0 (Kraken.Labels.label! "st_intern_str"))
    (hnanon : ConLecheX86.F2.Prove.F10.Mk0.mkNAnonC.Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    (hnstr : ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC.Meets 0 (Kraken.Labels.label! "st_mk_nstr"))
    (hlzero : ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hlsucc : ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hlmax : ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hlparam : ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC.Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hllist : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (hsort : ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hconst : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (hbvar : ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hfvar : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (happ : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hproj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hnatlit : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets 0 (Kraken.Labels.label! "st_mk_natlit")) :
    ∀ i0 lr, (ConLecheX86.F2.Prove.F10.BiInit.biInitLitC
      (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.tabsWithOk (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M)
        (ConLecheX86.F2.Prove.F10.FrMainC16.Keep.geoP M i0)) lr).Meets 48 (Kraken.Labels.label! "bi_init") :=
  hbi_geo M (fun _ hmk => ConLecheX86.F2.Prove.F10.BiInit.bi_init_meets hk hmk) hstr hnanon hnstr hlzero hlsucc
    hlmax hlparam hllist hsort hconst hbvar hfvar happ hlam hpi hproj hnatlit

end ConLecheX86.F2.Prove.F10.BiInit.Geo
