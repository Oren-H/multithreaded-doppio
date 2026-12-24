import ConLecheX86.F2.Prove.F7.Infer.GuardFast
import ConLecheX86.F2.Prove.F7.Infer.GuardSlow
import ConLecheX86.F2.Prove.F7.Infer.GuardRows
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Infer.Guard
open_if_ns ConLecheX86.Prove.F7.Infer.Guard ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7 ConLecheX86.Prove

open ConLecheX86.Prove.F7.Infer
open ConLecheX86.F2.Compose.Bridge.Kept (KeptKRel KeptLbv)

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`infer_guard` from `infer_guard__gopened`**: given the knot at rank `n` and the callees off the cycle, every
run from the cut reaches `guardC2`'s outcome. -/
theorem opened_runs (L2 : Lim2) (KR : KeptKRel L2 (KView.withEnv W)) (L : KeptLbv L2 (KView.withEnv W) KR)
    {k : Nat} (hk : XInfixAt InferGuard.code k) (n : Nat) (hK : KnotMeets (KView.withEnv W) K n)
    {ni nf nn : Nat} (hni : ni + 512 ≤ cStackSlack) (hnf : nf + 512 ≤ cStackSlack) (hnn : nn + 512 ≤ cStackSlack)
    (hil : (instListI (KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst_list"))
    (hCF : CtxFree (KView.withEnv W)) (hco : (ctxOpenC (KView.withEnv W) nf).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hi1 : (inst1I (KView.withEnv W) nn).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hzww : Lvl.Zww.zwwC.Meets 0 (Kraken.Labels.label! "lvl_zero_where_zero"))
    (hlbi : hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hlb : hasLooseBVarC.Meets 0 (Kraken.Labels.label! "has_loose_bvar")) :
    ∀ (y : KArgs (KView.withEnv W) GArg) (R : SepProp) (ra : Int64) (t : MachineData), OpenedGoal W K n y R ra t :=
  fun y R ra t =>
    fast_runs W K L2 KR L hk n hni hlbi hil y R ra t
      (slow_runs W K L2 KR L hk n hni hnf hnn hil hlb hCF hco hi1 y R ra t (Rows.rows_runs W K hk n hK hCF hzww y R ra t))
      (Rows.rows_runs W K hk n hK hCF hzww y R ra t)

end ConLecheX86.F2.Prove.F7.Infer.Guard
