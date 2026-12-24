import ConLecheX86Text.Version29
import ConLecheX86.F2.Prove.F7.Infer.GuardEntry
import ConLecheX86.F2.Prove.F7.Infer.GuardGrows
import ConLecheX86.F2.Prove.F7.Infer.GuardHalf
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Prove.F7.Infer.Text
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Infer.Guard.Top
open_if_ns ConLecheX86.Prove.F7.Infer.Guard.Top ConLecheX86.Prove.F7.Infer.Guard ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7 ConLecheX86.Prove

open_if_ns ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Guard
open ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Guard
open ConLecheX86.F2.Compose.Bridge.Kept (KeptKRel KeptLbv)

theorem infer_guard_meets [XHost] {k : Nat} (hk : XInfixAt InferGuard.code k) (W : KView)
    (K : EnvV → Nat → Bool → KnotH)
    (L2 : Lim2) (KR : KeptKRel L2 (KView.withEnv W)) (L : KeptLbv L2 (KView.withEnv W) KR)
    (n : Nat) (hKM : KnotMeets (KView.withEnv W) K n)
    (hH : ∀ fe x σ, KRep (KView.withEnv W) fe x σ → InferH fe σ.store x.hs)
    (hL : ∀ fe x σ, KRep (KView.withEnv W) fe x σ → 83 ≤ x.hs.length)
    {nl ni nf nn : Nat} (hnl : nl + 512 ≤ cStackSlack) (hni : ni + 512 ≤ cStackSlack)
    (hnf : nf + 512 ≤ cStackSlack) (hnn : nn + 512 ≤ cStackSlack)
    (hilp : (ConLecheX86.F2.Prove.F7.instLPK W nl).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hfsl : (ConLecheX86.F2.Prove.F7.formerSortLoopC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "former_sort_loop"))
    (hil : (ConLecheX86.F2.Prove.F7.Infer.GuardSig.instListI (KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst_list"))
    (hCF : CtxFree (KView.withEnv W)) (hco : (ctxOpenC (KView.withEnv W) nf).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hin : (ConLecheX86.F2.Prove.F7.inst1K (KView.withEnv W) nn).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hz : ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    (hzww : ConLecheX86.F2.Prove.Lvl.Zww.zwwC.Meets 0 (Kraken.Labels.label! "lvl_zero_where_zero"))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hbi : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hbv : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarC.Meets 0 (Kraken.Labels.label! "has_loose_bvar")) :
    (ConLecheX86.F2.Prove.F7.Infer.GuardSig.guardC2 W K n).Meets 0 (Kraken.Labels.label! "infer_guard") :=
  infer_guard_meets_of_grows W K hk n hH hL hnl hilp hfsl hz
    (fun y R ra t o cvT caps σ1 x1 φ1 g gs =>
      r_grows W K hk n y R ra t
        (opened_runs W K L2 KR L hk n hKM hni hnf hnn hil hCF hco hin hzww hbi hbv y R ra t)
        hnl hni hnf hilp hil hCF hco hef o cvT caps σ1 x1 φ1 g gs)

/-- `infer_guard` at the pinned text of `infer.s`. -/
theorem infer_guard_meets_f2 [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.infer k) (W : KView)
    (K : EnvV → Nat → Bool → KnotH)
    (L2 : Lim2) (KR : KeptKRel L2 (KView.withEnv W)) (L : KeptLbv L2 (KView.withEnv W) KR)
    (n : Nat) (hKM : KnotMeets (KView.withEnv W) K n)
    (hH : ∀ fe x σ, KRep (KView.withEnv W) fe x σ → InferH fe σ.store x.hs)
    (hL : ∀ fe x σ, KRep (KView.withEnv W) fe x σ → 83 ≤ x.hs.length)
    {nl ni nf nn : Nat} (hnl : nl + 512 ≤ cStackSlack) (hni : ni + 512 ≤ cStackSlack)
    (hnf : nf + 512 ≤ cStackSlack) (hnn : nn + 512 ≤ cStackSlack)
    (hilp : (ConLecheX86.F2.Prove.F7.instLPK W nl).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hfsl : (ConLecheX86.F2.Prove.F7.formerSortLoopC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "former_sort_loop"))
    (hil : (ConLecheX86.F2.Prove.F7.Infer.GuardSig.instListI (KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst_list"))
    (hCF : CtxFree (KView.withEnv W)) (hco : (ctxOpenC (KView.withEnv W) nf).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hin : (ConLecheX86.F2.Prove.F7.inst1K (KView.withEnv W) nn).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hz : ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    (hzww : ConLecheX86.F2.Prove.Lvl.Zww.zwwC.Meets 0 (Kraken.Labels.label! "lvl_zero_where_zero"))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hbi : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hbv : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarC.Meets 0 (Kraken.Labels.label! "has_loose_bvar")) :
    (ConLecheX86.F2.Prove.F7.Infer.GuardSig.guardC2 W K n).Meets 0 (Kraken.Labels.label! "infer_guard") :=
  infer_guard_meets (ConLecheX86.F2.Prove.F7.Infer.Text.hk_guard hk) W K L2 KR L n hKM hH hL hnl hni hnf hnn
    hilp hfsl hil hCF hco hin hz hzww hef hbi hbv

end ConLecheX86.F2.Prove.F7.Infer.Guard.Top
