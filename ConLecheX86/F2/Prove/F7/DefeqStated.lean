import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqEntry
import ConLecheX86.F2.Prove.F7.LoopC
import ConLecheX86.Hand.Prove.F7.DefeqPair
import ConLecheX86.Hand.Prove.F7.DefeqPairPut
import ConLecheX86.F2.Prove.F7.V13.Body
import ConLecheX86.F2.Prove.F7.V13.CtorTarget
import ConLecheX86.F2.Prove.F7.V13.DefeqLazy
import ConLecheX86.F2.Prove.F7.V13.QuickDefeqNe
import ConLecheX86.F2.Prove.F7.PropIrrel
import ConLecheX86.F2.Prove.F7.ProofIrrel
import ConLecheX86.F2.Prove.F7.DefeqCtorT
import ConLecheX86.F2.Prove.F7.DefeqCtor
import ConLecheX86.F2.Prove.F7.DefeqLazy
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Model2.U5
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLeche

namespace ConLecheX86.F2.Prove.F7.DefeqStated

/-- `defeq_lazy`'s model over the unfolding `UW`: the loop that unfolds one side several times and the projection loop's step, both over `UW`. -/
noncomputable abbrev lazyU (UW : Loop.UnfoldM) : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool :=
  fun e k fe => M3c.defeqLazyLHF2 e k fe (M3c.propIrrelSHF2 k fe) (M3c.lazyDeltaStepUHF2 e k fe (UW e k fe))
    (fun d a b => M3c.lazyLoopHF2 e k fe (UW e k fe) (M3c.codedH fe) d defeqLoopFuel a b)

/-- **The comparison's body over the unfolding `UW`.** -/
noncomputable abbrev bodyU (UW : Loop.UnfoldM) : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool :=
  fun e k fe => M3c.defeqBodyLH e k fe (lazyU UW e k fe)

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : Loop.UnfoldM)

/-- **`defeq_body` meets `armNeC V K (bodyU UW) n`**: the constructor shortcut on the right side first, then on the left, else
`defeq_lazy`; in the plain tower only where neither side has a free variable. After a side was normalized the two handles are
compared, so that `defeq_lazy` is called with two different ones. -/
theorem defeq_body_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.defeq k) (n : Nat)
    (hK : KnotMeets V K n)
    {nt nf na : Nat} (hnt : nt + 512 ≤ cStackSlack) (hnf : nf + 512 ≤ cStackSlack) (hna : na + 512 ≤ cStackSlack)
    (hct : (V13.CtorT.ctorTargetNK V nt).Meets 0 (Kraken.Labels.label! "defeq_ctor_target"))
    (hcf : (ctorTargetK V nf).Meets 0 (Kraken.Labels.label! "defeq_ctor_target_fv"))
    (hca : (ctorAgainstK V na).Meets 0 (Kraken.Labels.label! "defeq_ctor_against"))
    (hlz : (V13.armNeC V K (lazyU UW) n).Meets 0 (Kraken.Labels.label! "defeq_lazy")) :
    (V13.armNeC V K (bodyU UW) n).Meets 0 (Kraken.Labels.label! "defeq_body") := by
  obtain ⟨k', hk'⟩ := DefeqTie.at_defeqBody hk
  exact V13.BodyM.defeq_body_meets_code V K _ _ hk' n hK hnt hnf hna hct hcf hca hlz

/-- **`quick_defeq_ne` meets `quickNeC V K n`**, from `lvl_equiv` and `defeq_binders`. -/
theorem quick_defeq_ne_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.quick_defeq k) {n : Nat}
    (hc : QuickDefeq.Callees V K n) :
    (V13.quickNeC V K n).Meets 0 (Kraken.Labels.label! "quick_defeq_ne") := by
  obtain ⟨k', hk'⟩ := DefeqTie.at_quickNe hk
  exact V13.QuickDefeqNe.quick_defeq_ne_meets V K hk' hc

/-- `lazy_delta`'s contract in the form that `defeq_lazy` calls: the rank's bound says that `S_FUEL` is below the loops' rounds. -/
theorem lazyDelta2_of_lazyLC {n : Nat} (hld : (Loop.lazyLC V K UW n).Meets 0 (Kraken.Labels.label! "lazy_delta")) :
    (V13.DefeqLazy.lazyDelta2C V K (fun e k fe d a b => M3c.lazyLoopHF2 e k fe (UW e k fe) (M3c.codedH fe) d defeqLoopFuel a b) n).Meets 0
      (Kraken.Labels.label! "lazy_delta") := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨h14, h15, hregs, hrep, hn, htop, hrest⟩ := hargs
  have hpos : 1 ≤ fuelTop := by delta fuelTop; omega
  exact hld x R ra t hcall ⟨⟨h14, h15, hregs, hrep, Nat.le_trans hn (Nat.min_le_left _ _), htop, hrest⟩, by omega⟩ hacc hstk

/-- **`defeq_lazy` meets `armNeC V K (lazyU UW) n`**. The callees on the knot
cycle at rank `n`: `quick_defeq_ne`, `quick_defeq`, `lazy_delta` (its answer's pair in `edi` and `edx`), `defeq_proj_pair`,
`defeq_stuck`; `whnf_core` and `defeq` from the knot at `n`. `prop_irrel` is not called: its two `prop_pw` calls and its
`proof_irrel` call are `defeq_lazy`'s own. -/
theorem defeq_lazy_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.defeq k) (n : Nat)
    (hK : KnotMeets V K n)
    (W : KView) (hV : V = ConLecheX86.F2.Prove.F7.KView.withEnv W) (hKC : ConLecheX86.F2.Prove.F7.DefeqLazy.WcSlot K)
    (hqne : (V13.quickNeC V K n).Meets 0 (Kraken.Labels.label! "quick_defeq_ne"))
    (hq : (ConLecheX86.F2.Prove.F7.Arm.quickC V K n).Meets 0 (Kraken.Labels.label! "quick_defeq"))
    {nd : Nat} (hpw : (ConLecheX86.F2.Prove.F7.PropIrrel.propPwF V (fun fe a => M3c.proofPWLHF2 fe a) nd).Meets 0
      (Kraken.Labels.label! "prop_pw"))
    (hnd : nd + 48 ≤ cStackSlack)
    (hpiA : (armC V K ConLecheX86.F2.Prove.F7.ProofIrrel.proofIrrelA n).Meets 0
      (Kraken.Labels.label! "proof_irrel"))
    (hld : (Loop.lazyLC V K UW n).Meets 0 (Kraken.Labels.label! "lazy_delta"))
    (hpp : (Loop.pairUC V K UW n).Meets 0 (Kraken.Labels.label! "defeq_proj_pair"))
    (hst : (armC V K M3c.defeqStuckHF2 n).Meets 0 (Kraken.Labels.label! "defeq_stuck")) :
    (V13.armNeC V K (lazyU UW) n).Meets 0 (Kraken.Labels.label! "defeq_lazy") := by
  obtain ⟨k', hk'⟩ := DefeqTie.at_defeqLazy hk
  exact V13.DefeqLazy.defeq_lazy_meets V K _ _ hk' n hK W hV hKC hqne hq hpw hnd hpiA
    (lazyDelta2_of_lazyLC V K UW hld) hpp hst

/-- **`defeq_ctor_target` meets `ctorTargetNK`** (for a term without free variables) at the view with the environment's image,
for any `need` of at least its frame and a callee's. -/
theorem defeq_ctor_target_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.defeq k) (W : KView)
    (hW : NatNameSlot (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (nd : Nat) (hnd : 40 ≤ nd) :
    (V13.CtorT.ctorTargetNK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0
      (Kraken.Labels.label! "defeq_ctor_target") := by
  obtain ⟨k', hk'⟩ := DefeqTie.at_ctorTarget hk
  exact V13.CtorT.defeq_ctor_target_meets_code W hk' hW hef hsl nd hnd

/-- **`defeq_ctor_target_fv` meets `ctorTargetK`**: 0 where the term has a free variable, else `defeq_ctor_target`. -/
theorem defeq_ctor_target_fv_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.defeq k) (W : KView)
    (hW : NatNameSlot (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (nd : Nat) (hnd : 40 ≤ nd) :
    (ctorTargetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0
      (Kraken.Labels.label! "defeq_ctor_target_fv") := by
  obtain ⟨k', hk'⟩ := DefeqTie.at_ctorTargetFv hk
  exact V13.CtorT.defeq_ctor_target_fv_meets_code W hk' nd hnd (defeq_ctor_target_meets hk W hW hef hsl nd hnd)

/-- **`defeq_ctor_against` meets `ctorAgainstK`** at the view with the environment's image, for any `need`
of at least its frame and a callee's (8 + 8 + 8): `spine_len`, a const head, equal names → 1, `env_find` a CTOR → 0,
else 2. -/
theorem defeq_ctor_against_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.defeq k) (W : KView)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (nd : Nat) (hnd : 24 ≤ nd) :
    (ctorAgainstK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0
      (Kraken.Labels.label! "defeq_ctor_against") := by
  obtain ⟨k', hk'⟩ := DefeqTie.at_ctorAgainst hk
  exact V13.CtorT.defeq_ctor_against_meets_code W hk' hef hsl nd hnd

end ConLecheX86.F2.Prove.F7.DefeqStated
