import ConLecheX86.F2.Prove.F7.IotaRec
import ConLecheX86.F2.Prove.F7.IotaRecA
import ConLecheX86.F2.Prove.F7.IotaRecA2
import ConLecheX86.F2.Prove.F7.IotaRecCLeq
import ConLecheX86.F2.Prove.F7.IotaRecCLeqEnd
import ConLecheX86.F2.Prove.F7.IotaRecCPin
import ConLecheX86.F2.Prove.F7.IotaRecCDeq
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.IotaBCallees
import ConLecheX86.F2.Prove.F7.IotaRecBase
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreLemmas
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.IotaRecA2Model
import ConLecheX86.Prove.F7.IotaRecA2Aux
import ConLecheX86.Prove.F7.KSpine
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.ProofIrrel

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

/-- **`iota_rec` meets `iotaRecC`** at rank `n` on the blocks `code`, whatever text they are read from, the unguarded callees at stack need
`nd`. -/
theorem iota_rec_meets_code {k : Nat} (hk : XInfixAt code k) (n : Nat) (nd : Nat)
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
    (iotaRecC W K n).Meets 0 (Kraken.Labels.label! "iota_rec") := by
  have hk' : XInfixAt code k := hk
  refine iota_rec_meets_of_cuts W K hk n nd hnd hirr hrba ?_
    (fun x R ra t _ hD _ g => IotaRecB.r_nocert W K n x R ra t hk' hf hD g)
    (fun x R ra t _ _ _ g => IotaRecB.r_case3 W K n x R ra t hk' g)
    (fun x R ra t _ _ _ g i => IotaRecB.r_lp W K n x R ra t hk' nd hnd hml g i)
    (fun x R ra t _ _ _ g i => IotaRecB.r_cp W K n x R ra t hk' g i)
    (fun x R ra t hC hD _ g ps i => IotaRecB.r_sub W K n x R ra t hk' nd hnd hls hica hD hC g ps i)
    (fun x R ra t g i uL => RC.r_leq W K hk' n hle x R ra t g i uL)
    (fun x R ra t g uL => RC.r_leqend W K hk' n x R ra t g uL)
    (fun x R ra t g j ps lvls pins => RC.r_pin W K hk' n x R ra t nd hnd hilp his g j ps lvls pins)
    (fun x R ra t g cb cs Xc Yc => RC.r_deq W K hk' n x R ra t hdl hct hicf hiio g cb cs Xc Yc)
  intro x R ra t hB hN h
  refine IotaRecA.regionA W K n x R ra t hk' hpm hsl ?_ hN h
  intro g i s h2
  obtain ⟨hpre, hmem⟩ := cutsA2_P W K n x R ra t g i s h2
  exact (cutsA2 W K n x R ra t g).runs_label
    (fun j => r_A2 W K n x R ra t hk' g hsf hB hN j) i rfl hpre hmem

end Meets

end ConLecheX86.F2.Prove.F7.IotaRec
