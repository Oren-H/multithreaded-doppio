import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F7.M2c.ProofFull
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.M2c.ProofClosed
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`major_to_ctor` meets `majorToCtorC`**, given only its callees' contracts. -/
theorem major_to_ctor_meets_closed {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.major_to_ctor k) (n : Nat)
    (nc nl dm : Nat) (hnc : nc ≤ 65536) (hnl : nl ≤ 65536) (hdm : dm ≤ 65536)
    (hcv : (ctorViewK W nc).Meets 0 (Kraken.Labels.label! "ctor_view"))
    (hf : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hft : F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hhlb : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hlg : (ConLecheX86.F2.Prove.F7.IotaB.leafGuardK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nl).Meets 0 (Kraken.Labels.label! "leaf_guard"))
    (hman : (ConLecheX86.F2.Prove.F5.MkAppN.mkAppNC (ConLecheX86.F2.Prove.F7.KView.withEnv W).T).Meets dm (Kraken.Labels.label! "mk_app_n"))
    (h32 : 32 ≤ dm)
    (hpi : (armC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K ConLecheX86.F2.Prove.F7.StuckIrrel.proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (np nk : Nat) (hnp : np ≤ 65536) (hnk : nk ≤ 65536)
    (hmc : (ConLecheX86.F2.Prove.F7.M2c.mkConstK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nk).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (hmp : (mkProjK (ConLecheX86.F2.Prove.F7.KView.withEnv W) np).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hws : (F2.Prove.F7.M2c.CallWscoped.wsK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0 (Kraken.Labels.label! "wscoped"))
    (hwhnf : (whnfC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (hinf : (inferC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "infer"))
    (hinfA : (asksInferC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "asks_infer"))
    (hdeq : (defeqC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "defeq"))
    {L2 : Lim2} {KK : F2.Compose.Bridge.Kept.KeptKRel L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W)} (LL : F2.Compose.Bridge.Kept.KeptLbv L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W) KK) :
    (majorToCtorC W K n).Meets 0 (Kraken.Labels.label! "major_to_ctor") :=
  ProofFull.major_to_ctor_meets W K hk n nc nl dm hnc hnl hdm hcv hf hft
    hhlb hlg hman h32 hpi hsf hsl np nk hnp hnk hmc hmp hws hwhnf hinf hinfA hdeq LL

end ConLecheX86.F2.Prove.F7.M2c.ProofClosed
