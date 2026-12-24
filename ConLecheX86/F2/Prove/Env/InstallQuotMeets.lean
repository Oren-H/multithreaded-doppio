import ConLecheX86.F2.Prove.Env.InstallQuotRuns
import ConLecheX86.F2.Prove.Env.InstallQuotRAType
import ConLecheX86.F2.Prove.Env.InstallQuotRACopy
import ConLecheX86.F2.Prove.Env.InstallQuotRB
import ConLecheX86.F2.Prove.Env.InstallQuotRC
import ConLecheX86.F2.Prove.Env.InstallQuotRD
import ConLecheX86.F2.Prove.Env.InstallQuotRE
import ConLecheX86.F2.Prove.Env.QuotAt
import ConLecheX86.F2.Prove.Env.InstallQuotText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Env.InstallQuot

variable [XHost]

theorem env_install_quot_meets_code_of {k : Nat} (hk : XInfixAt code k)
    (hQc : QuotCtorFact) (hQs : QuotSoundFact) (hQt : QuotTypeFact) (hQr : QuotRecFact)
    (hcv : ConLecheX86.F2.Prove.Env.InstallCv.envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv"))
    (hlr : ConLecheX86.F2.Prove.Env.LitRes.litResC.Meets 0 (Kraken.Labels.label! "env_lit_res"))
    (V : Tables2) (hkeep : TablesKeep2 V)
    (hlp : (ConLecheX86.F2.Prove.Store.mkLParamVC V).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hbv : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (happ : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam")) :
    (installQuotC V).Meets ConLecheX86.Prove.Env.InstallQuot.D (Kraken.Labels.label! "env_install_quot") :=
  meets_of_regions fun x R ra t i => by
    cases i with
    | entry => exact r_entry hk V x R ra t
    | ctor => exact r_ctor hk hQc hcv V x R ra t
    | sound => exact r_sound hk hQs hcv V x R ra t
    | type => exact r_type hk V x R ra t
    | recA => exact r_rec hk V x R ra t
    | tcopy img1 ews => exact r_tcopy hk hQt hlr V x R ra t img1 ews
    | dom sl => exact r_dom hk V hlp hbv happ hlam hkeep x R ra t sl
    | lam sl lp l st6 stc imgc vic => exact r_lam hk hQr V hlam hkeep x R ra t sl lp l st6 stc imgc vic
    | rcopy sl c st7 img7 vi7 ews => exact r_rcopy hk hlr V x R ra t sl c st7 img7 vi7 ews

theorem env_install_quot_meets_of {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_quot k)
    (hQc : QuotCtorFact) (hQs : QuotSoundFact) (hQt : QuotTypeFact) (hQr : QuotRecFact)
    (hcv : ConLecheX86.F2.Prove.Env.InstallCv.envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv"))
    (hlr : ConLecheX86.F2.Prove.Env.LitRes.litResC.Meets 0 (Kraken.Labels.label! "env_lit_res"))
    (V : Tables2) (hkeep : TablesKeep2 V)
    (hlp : (ConLecheX86.F2.Prove.Store.mkLParamVC V).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hbv : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (happ : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam")) :
    (installQuotC V).Meets ConLecheX86.Prove.Env.InstallQuot.D (Kraken.Labels.label! "env_install_quot") :=
  env_install_quot_meets_code_of (code_eq_text ▸ hk) hQc hQs hQt hQr hcv hlr V hkeep hlp hbv happ hlam

theorem env_install_quot_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_quot k)
    (hcv : ConLecheX86.F2.Prove.Env.InstallCv.envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv"))
    (hlr : ConLecheX86.F2.Prove.Env.LitRes.litResC.Meets 0 (Kraken.Labels.label! "env_lit_res"))
    (V : Tables2) (hkeep : TablesKeep2 V)
    (hlp : (ConLecheX86.F2.Prove.Store.mkLParamVC V).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hbv : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (happ : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam")) :
    (installQuotC V).Meets ConLecheX86.Prove.Env.InstallQuot.D (Kraken.Labels.label! "env_install_quot") :=
  env_install_quot_meets_of hk ConLecheX86.F2.Prove.Env.QuotAt.quotCtorFact
    ConLecheX86.F2.Prove.Env.QuotAt.quotSoundFact ConLecheX86.F2.Prove.Env.QuotAt.quotTypeFact
    ConLecheX86.F2.Prove.Env.QuotAt.quotRecFact hcv hlr V hkeep hlp hbv happ hlam

end ConLecheX86.F2.Prove.Env.InstallQuot
