import ConLecheX86.F2.Prove.Head.WmIota
import ConLecheX86.F2.Prove.Head.WmIotaCodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName)

namespace ConLecheX86.F2.Prove.F7.WmIota

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

section Meets

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`wm_iota` meets `wmIotaC` at the text's placement.** -/
theorem wm_iota_meets (hs : W.Stk) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.wm_iota k) (n nd : Nat) (hnd : nd ≤ 65536)
    (hns : SuccSlot W)
    (hpm : (prepareMajorC W K n).Meets 0 (Kraken.Labels.label! "prepare_major"))
    (hmtc : (majorToCtorC W K n).Meets 0 (Kraken.Labels.label! "major_to_ctor"))
    (hwh : (whnfC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (hlm : (litMajorC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "lit_major_to_ctor"))
    (hrba : (ruleBodyAtK W nd).Meets 0 (Kraken.Labels.label! "rule_body_at")) :
    (wmIotaC W K n).Meets 0 (Kraken.Labels.label! "wm_iota") :=
  wm_iota_meets_code W K hs (code_eq_text ▸ hk) n nd hnd hns hpm hmtc hwh hlm hrba

end Meets

end ConLecheX86.F2.Prove.F7.WmIota
