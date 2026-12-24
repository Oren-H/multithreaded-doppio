import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.BridgeF7
import ConLecheX86.F2.Prove.F7.IotaRecMeets
import ConLecheX86.Compose.Placed3.Base

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Knot.PlugIR

section
variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)

/-- `iota_rec`'s callees that take no rank, at the view `W` and need `nd` (the types of
`IotaRec.iota_rec_meets`'s hypotheses `hct hilp hirr his hls hrba hml`). -/
abbrev IotaFlat (nd : Nat) : Prop :=
  (ConLecheX86.F2.Prove.F5c.constTyAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0
      (Kraken.Labels.label! "const_ty_at") ∧
    (ConLecheX86.F2.Prove.F7.instLPK W nd).Meets 0 (Kraken.Labels.label! "inst_lparams") ∧
    (ConLecheX86.F2.Prove.F7.instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0
      (Kraken.Labels.label! "inst_rev_range_m") ∧
    (ConLecheX86.F2.Prove.F7.IotaB.instSpineK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0
      (Kraken.Labels.label! "inst_spine") ∧
    (ConLecheX86.F2.Prove.F7.lvlSubstK W nd).Meets 0 (Kraken.Labels.label! "lvl_subst") ∧
    (ConLecheX86.F2.Prove.F7.ruleBodyAtK W nd).Meets 0 (Kraken.Labels.label! "rule_body_at") ∧
    (ConLecheX86.F2.Prove.F7.mkLParamRK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0
      (Kraken.Labels.label! "st_mk_lparam")

/-- `iota_rec`'s callees at rank `n` (the types of `iota_rec_meets`'s hypotheses `hdl hica hicf hiio hle hpm`). -/
abbrev IotaRanked (n : Nat) : Prop :=
  (ConLecheX86.F2.Prove.F7.IotaB.defeqListK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0
      (Kraken.Labels.label! "defeq_list") ∧
    (ConLecheX86.F2.Prove.F7.IotaB.iotaCaseAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0
      (Kraken.Labels.label! "iota_case_at") ∧
    (ConLecheX86.F2.Prove.F7.IotaB.iotaCertsFullK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0
      (Kraken.Labels.label! "iota_certs_full") ∧
    (ConLecheX86.F2.Prove.F7.IotaB.iotaIndexOkK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0
      (Kraken.Labels.label! "iota_index_ok") ∧
    (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Prove.F7.KView.withEnv W) n).Meets 0
      (Kraken.Labels.label! "lvl_equiv") ∧
    (ConLecheX86.F2.Prove.F7.prepareMajorC W K n).Meets 0 (Kraken.Labels.label! "prepare_major")

end

/-- The thirteen callees at the map's view and the knot: one need for the flat ones, every rank under the knot for
the ranked ones. -/
abbrev IotaCalleesAt [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    Prop :=
  ∃ nd, nd ≤ 65536 ∧ IotaFlat (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd ∧
    ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
      IotaRanked (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) f

end ConLecheX86.F2.Compose.Knot.PlugIR
