import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqEntry
import ConLecheX86.Hand.Prove.F7.DefeqPair
import ConLecheX86.Hand.Prove.F7.DefeqPairPut
import ConLecheX86.F2.Prove.F7.DefeqBody
import ConLecheX86.F2.Prove.F7.DefeqLazy
import ConLecheX86.F2.Prove.F7.PropIrrel
import ConLecheX86.F2.Prove.F7.ProofIrrel
import ConLecheX86.F2.Prove.F7.DefeqCtorT
import ConLecheX86.F2.Prove.F7.DefeqCtor
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Model2.U5
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLeche

namespace ConLecheX86.F2.Prove.F7.DefeqStated

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

theorem defeq_lazy_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.defeq k) (n : Nat)
    (hK : KnotMeets V K n)
    (W : KView) (hV : V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (L : ConLecheX86.Model.Lim2)
    (hKC : ConLecheX86.F2.Prove.F7.DefeqLazy.WcSlot K L)
    (hq : (rmC V { regs := HHD.regs, res := resOB }
      (fun x fe e => M3c.quickDefEqHF2 (K fe n e) x.d x.a x.b) n).Meets 0 (Kraken.Labels.label! "quick_defeq"))
    {nd : Nat} (hpw : (ConLecheX86.F2.Prove.F7.PropIrrel.propPwF V (fun fe a => M3c.proofPWLHF2 fe a) nd).Meets 0
      (Kraken.Labels.label! "prop_pw"))
    (hnd : nd + 48 ≤ cStackSlack)
    (hpiA : (armC V K ConLecheX86.F2.Prove.F7.ProofIrrel.proofIrrelA n).Meets 0
      (Kraken.Labels.label! "proof_irrel"))
    (hld : (rmC V { regs := fun σ x t => HHD.regs σ x t ∧ ConLecheX86.F2.Prove.F7.Arm.HeadZ σ x.a t.regs.rcx.toBitVec ∧
        ConLecheX86.F2.Prove.F7.Arm.HeadZ σ x.b t.regs.r8.toBitVec, res := ConLecheX86.F2.Prove.F7.Arm.resLazyH }
      (fun x fe e => M3c.lazyDeltaReductionGHF2 e (K fe n e) fe (M3c.lazyDeltaStepFHF2 e (K fe n e) fe) x.d
        defeqLoopFuel x.a x.b) n).Meets 0 (Kraken.Labels.label! "lazy_delta"))
    (hpp : (armC V K (fun e k fe => M3c.defeqProjPairGHF2 k fe (M3c.lazyDeltaStepFHF2 e k fe)) n).Meets 0
      (Kraken.Labels.label! "defeq_proj_pair"))
    (hst : (armC V K M3c.defeqStuckHF2 n).Meets 0 (Kraken.Labels.label! "defeq_stuck"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len")) :
    (armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (M3c.propIrrelSHF2 k fe) (M3c.lazyDeltaStepFHF2 e k fe)) n).Meets
      0 (Kraken.Labels.label! "defeq_lazy") :=
  ConLecheX86.F2.Prove.F7.DefeqLazy.defeq_lazy_meets V K (fun e k fe => M3c.lazyDeltaStepFHF2 e k fe) hk n hK W hV L
    hKC hq
    hpw hnd hpiA hld hpp hst hsl

/-- **`defeq_ctor_target` meets `ctorTargetK`** at the view with the environment's image, for any `need` of
at least its frame and a callee's (24 + 8 + 8): `hasFvar` → 0; `spine_len`, a const head, `env_find` a CTOR whose
type is not `Nat` (slot 3) with `params + fields` arguments, `env_find` an IND with the bits `neverZero` and not
`eta`. -/
theorem defeq_ctor_target_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.defeq k) (W : KView)
    (hW : NatNameSlot (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (nd : Nat) (hnd : 40 ≤ nd) :
    (ctorTargetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0
      (Kraken.Labels.label! "defeq_ctor_target") :=
  ConLecheX86.F2.Prove.F7.DefeqCtorT.defeq_ctor_target_meets hk W hW hef hsl nd hnd

/-- **`defeq_ctor_against` meets `ctorAgainstK`** at the view with the environment's image, for any `need`
of at least its frame and a callee's (8 + 8 + 8): `spine_len`, a const head, equal names → 1, `env_find` a CTOR → 0,
else 2. -/
theorem defeq_ctor_against_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.defeq k) (W : KView)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (nd : Nat) (hnd : 24 ≤ nd) :
    (ctorAgainstK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0
      (Kraken.Labels.label! "defeq_ctor_against") :=
  ConLecheX86.F2.Prove.F7.DefeqCtor.defeq_ctor_against_meets hk W hef hsl nd hnd

end ConLecheX86.F2.Prove.F7.DefeqStated
