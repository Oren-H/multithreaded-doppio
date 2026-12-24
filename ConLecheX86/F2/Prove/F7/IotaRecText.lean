import ConLecheX86Text.Version29
import ConLecheX86.F2.Prove.F7.IotaRecMeets

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.IotaRec
open_if_ns ConLecheX86.Prove.F7.IotaRec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open_if_ns ConLecheX86.F2.Prove.F7

section Meets

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxRecDepth 100000 in
/-- The blocks are the text's (the kernel compares the two terms). -/
theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.iota_rec := by rfl

/-- **`iota_rec` meets `iotaRecC`** at rank `n`, the unguarded callees at stack need `nd`. -/
theorem iota_rec_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.iota_rec k) (n : Nat) (nd : Nat)
    (hnd : nd ≤ 65536)
    (hct : (F2.Prove.F5c.constTyAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0 (Kraken.Labels.label! "const_ty_at"))
    (hdl : (ConLecheX86.F2.Prove.F7.IotaB.defeqListK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "defeq_list"))
    (hf : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hilp : (instLPK W nd).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hirr : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (his : (ConLecheX86.F2.Prove.F7.IotaB.instSpineK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_spine"))
    (hica : (ConLecheX86.F2.Prove.F7.IotaB.asksCaseAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "asks_case_at"))
    (hicf : (ConLecheX86.F2.Prove.F7.IotaB.iotaCertsFullK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "iota_certs_full"))
    (hiio : (ConLecheX86.F2.Prove.F7.IotaB.iotaIndexOkK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "iota_index_ok"))
    (hle : (lvlEquivC (ConLecheX86.F2.Prove.F7.KView.withEnv W) n).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (hls : (lvlSubstK W nd).Meets 0 (Kraken.Labels.label! "lvl_subst"))
    (hpm : (prepareMajorC W K n).Meets 0 (Kraken.Labels.label! "prepare_major"))
    (hrba : (ruleBodyAtK W nd).Meets 0 (Kraken.Labels.label! "rule_body_at"))
    (hsf : F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hsl : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hml : (mkLParamRK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "st_mk_lparam")) :
    (iotaRecC W K n).Meets 0 (Kraken.Labels.label! "iota_rec") :=
  iota_rec_meets_code W K (code_eq_text ▸ hk) n nd hnd hct hdl hf hilp hirr his hica hicf hiio hle hls hpm hrba hsf hsl hml

end Meets

end ConLecheX86.F2.Prove.F7.IotaRec
