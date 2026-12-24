import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F7.StuckIrrel
import ConLecheX86.F2.Prove.F5.MkAppNC2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.M2c.Proof
import ConLecheX86.F2.Prove.F7.M2c.RegionB
import ConLecheX86.F2.Prove.F5.MkAppNK
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.M2c.CallWscoped
import ConLecheX86.F2.Prove.F7.M2c.Code
import ConLecheX86.F2.Prove.F7.M2c.Cuts
import ConLecheX86.F2.Prove.F7.M2c.FactsA
import ConLecheX86.F2.Prove.F7.M2c.Forms
import ConLecheX86.F2.Prove.F7.M2c.LpsStuck
import ConLecheX86.F2.Prove.F7.M2c.LpsNext
import ConLecheX86.F2.Prove.F7.M2c.ModelA
import ConLecheX86.F2.Prove.F7.M2c.ReadA
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.Prove.Kept.PmGet
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.M2c.CodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.M2c.ProofFull
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.M2c

open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`major_to_ctor` meets `majorToCtorC`, at the code the reader reads.** -/
theorem meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.M2c.Code.code_major_to_ctor k) (n : Nat)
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
  Proof.major_to_ctor_meets_code W K hk n nc nl dm np nk hnc hnl hdm hnp hnk hcv hf hft hlg hpi hinf hinfA hwhnf hdeq hsl
    (Proof.mkAppNK_of_stated W h32 hman) hws hhlb hsf hmp hmc LL

/-- **`major_to_ctor` meets `majorToCtorC`.** The code the reader reads from the pinned text of
`major_to_ctor.s`, placed anywhere in any host program, meets `majorToCtorC W K n` at every rank `n`, given the
contracts of its callees. -/
theorem major_to_ctor_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.major_to_ctor k) (n : Nat)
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
  meets_code W K (X86WP.infix_append_right (ConLecheX86.F2.Prove.F7.M2c.Code.code_eq_text ▸ hk)) n nc nl dm hnc hnl hdm hcv hf hft
    hhlb hlg hman h32 hpi hsf hsl np nk hnp hnk hmc hmp hws hwhnf hinf hinfA hdeq LL

end ConLecheX86.F2.Prove.F7.M2c.ProofFull
