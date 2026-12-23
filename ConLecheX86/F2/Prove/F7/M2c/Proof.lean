import ConLecheX86.F2.Prove.F7.StuckIrrel
import ConLecheX86.F2.Prove.F5.MkAppNC2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.M2c.RegionA
import ConLecheX86.F2.Prove.F7.M2c.RegionTmajEta
import ConLecheX86.F2.Prove.F7.M2c.RegionTmajK
import ConLecheX86.F2.Prove.F7.M2c.RegionC
import ConLecheX86.F2.Prove.F7.M2c.RegionD
import ConLecheX86.F2.Prove.F7.M2c.RegionLps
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
import ConLecheX86.F2.Prove.Kept.PmGet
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

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.M2c.Proof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.M2c

open_if_ns ConLecheX86.F2.Prove.F7

section Assembly

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

local notation "VW" => ConLecheX86.F2.Prove.F7.KView.withEnv W

/-- `mk_app_n` as the statement takes it (native, at the view's tables, `32 ≤ dm`) gives the knot form
`WhnfCore.mkAppNK W dm` that region D calls (`mkAppNKV_of_meets`). -/
theorem mkAppNK_of_stated {dm : Nat} (h32 : 32 ≤ dm)
    (hman : (ConLecheX86.F2.Prove.F5.MkAppN.mkAppNC (ConLecheX86.F2.Prove.F7.KView.withEnv W).T).Meets dm (Kraken.Labels.label! "mk_app_n")) :
    (ConLecheX86.F2.Prove.F7.WhnfCore.mkAppNK W dm).Meets 0 (Kraken.Labels.label! "mk_app_n") := by
  show (ConLecheX86.F2.Prove.F5.MkAppNK.mkAppNKV VW dm).Meets 0 _
  exact ConLecheX86.F2.Prove.F5.MkAppNK.mkAppNKV_of_meets (dg := dm - 32) (by omega)
    (by rw [Nat.sub_add_cancel h32]; exact hman)

/-- **The regions joined**: every cut's region holds, so `major_to_ctor` meets `majorToCtorC` (the entry's
facts are the call's, `sysv_call_heap` its memory). -/
theorem meets_of_regions (n : Nat)
    (hR : ∀ y R ra t (i : Cut VW), (cuts W K n y R ra t).Region ((majorToCtorC W K n).Outcome 0 y R ra t) i) :
    (majorToCtorC W K n).Meets 0 (Kraken.Labels.label! "major_to_ctor") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts W K n x R ra t).runs_label (hR x R ra t)
    .entry rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`major_to_ctor` meets `majorToCtorC`**, at the code the reader reads: every cut's region is proved from the
contracts of the callees. -/
theorem major_to_ctor_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.M2c.Code.code_major_to_ctor k) (n : Nat)
    (nc nl nm np nk : Nat) (hnc : nc ≤ 65536) (hnl : nl ≤ 65536) (hnm : nm ≤ 65536) (hnp : np ≤ 65536)
    (hnk : nk ≤ 65536)
    (hcv : (ctorViewK W nc).Meets 0 (Kraken.Labels.label! "ctor_view"))
    (hf : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hft : ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hlg : (ConLecheX86.F2.Prove.F7.IotaB.leafGuardK VW nl).Meets 0 (Kraken.Labels.label! "leaf_guard"))
    (hpi : (armC VW K ConLecheX86.F2.Prove.F7.StuckIrrel.proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel"))
    (hinf : (inferC VW K n).Meets 0 (Kraken.Labels.label! "infer"))
    (hwhnf : (whnfC VW K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (hdeq : (defeqC VW K n).Meets 0 (Kraken.Labels.label! "defeq"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hman : (ConLecheX86.F2.Prove.F7.WhnfCore.mkAppNK W nm).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hws : (F2.Prove.F7.M2c.CallWscoped.wsK VW).Meets 0 (Kraken.Labels.label! "wscoped"))
    (hhlb : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hmp : (mkProjK VW np).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hmc : (ConLecheX86.F2.Prove.F7.M2c.mkConstK VW nk).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    {L2 : Lim2} {KK : F2.Compose.Bridge.Kept.KeptKRel L2 VW} (LL : F2.Compose.Bridge.Kept.KeptLbv L2 VW KK) :
    (majorToCtorC W K n).Meets 0 (Kraken.Labels.label! "major_to_ctor") :=
  meets_of_regions W K n fun y R ra t i =>
    match i with
    | .entry => RegionA.r_entry W K hk n nc hnc hcv hf hft y R ra t
    | .lps σ x φ g tbl oj oT j => RegionLps.r_lps W K hk n y R ra t σ x φ g tbl oj oT j
    | .tmaj σ x φ g mode tb? =>
      if hm : mode = 1 then RegionB.r_tmaj_m1 W K hk n hinf hwhnf hsl y R ra t σ x φ g mode tb? hm
      else RegionB.r_tmaj_m0 W K hk n hinf hwhnf hsl y R ra t σ x φ g mode tb? hm
    | .buf σ x φ g mode tb? g2 => RegionC.r_buf W K hk n hsf y R ra t σ x φ g mode tb? g2
    | .proj σ x φ g mode tb? g2 i ps =>
      RegionC.r_proj W K hk n np nk hnp hnk hmp hmc y R ra t σ x φ g mode tb? g2 i ps
    | .app σ x φ g mode tb? g2 ps h =>
      RegionD.r_app W K hk n nm hnm hman hws hhlb y R ra t σ x φ g mode tb? g2 ps h (LL := LL)
    | .closed σ x φ g mode tb? g2 ps fab =>
      RegionD.r_closed W K hk n nc nl hnc hnl hcv hlg hpi hinf hdeq y R ra t σ x φ g mode tb? g2 ps fab
    | .stuck σ x φ => RegionD.r_stuck W K hk n y R ra t σ x φ
    | .ret v σ x φ => RegionD.r_ret W K hk n y R ra t v σ x φ

end Assembly

end ConLecheX86.F2.Prove.F7.M2c.Proof
