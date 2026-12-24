import ConLecheX86Text.Version30
import ConLecheX86.Hand.Prove.F7.ProjLazyMeets
import ConLecheX86.F2.Prove.F7.ReduceProj
import ConLecheX86.F2.Prove.F7.ReduceProjText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.Hand.Prove.F7.ProjLazy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

noncomputable section

section Final

variable [XHost]

/-- **The blocks of `proj_lazy` inside the text of `reduce_proj.s`**: they follow the blocks of `reduce_proj`. -/
theorem codePL_infix {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.reduce_proj k) :
    XInfixAt codePL (k + ConLecheX86.F2.Prove.F7.ReduceProj.code.length) := by
  rw [← ConLecheX86.F2.Prove.F7.ReduceProj.code_eq_text] at hk
  exact hk.append_right

variable (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

/-- **`proj_lazy` meets `plC`.** The code the reader reads from the text of `reduce_proj.s`, placed anywhere in any
host program, meets `plC W K L npl f` at every rank `f` and need `npl`, whenever its callees meet their contracts
(the three on the knot below with needs below the slack) and the view gives the facts `reduce_nat`'s tests read. -/
theorem proj_lazy_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.reduce_proj k) (npl f : Nat)
    {ng nr nrr ns np : Nat} (hng : ng + 128 ≤ cStackSlack) (hnr : nr + 128 ≤ cStackSlack)
    (hnrr : nrr + 128 ≤ cStackSlack) (hns : ns + 128 ≤ cStackSlack) (hnp : np + 128 ≤ cStackSlack)
    (hRn : ConLecheX86.F2.Prove.F7.ReduceNat.RnView (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hSL : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hG : (ConLecheX86.F2.Prove.F7.Whnf.getC (ConLecheX86.F2.Prove.F7.KView.withEnv W)
      (fun fe e h => probeU fe e .whnf h) ng).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hXS : (ConLecheX86.Hand.Prove.F7.AsksC.asksSeenK (ConLecheX86.F2.Prove.F7.KView.withEnv W) ns).Meets 0 (Kraken.Labels.label! "asks_seen"))
    (hP : (ConLecheX86.F2.Prove.F7.Whnf.putC (ConLecheX86.F2.Prove.F7.KView.withEnv W)
      (fun fe e h v => putUMF2 L fe e .whnf h v) np).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (hCV : (ConLecheX86.F2.Prove.F7.asksConstValK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0
      (Kraken.Labels.label! "asks_const_val"))
    (hCI : (ConLecheX86.Hand.Prove.F7.AsksC.asksConstInstK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0
      (Kraken.Labels.label! "asks_const_inst"))
    (hW : ConLecheX86.Hand.Prove.F7.CvHit.CvT9 W)
    (hRP : (ConLecheX86.F2.Prove.F7.WhnfCore.rpC W K nr f).Meets 0 (Kraken.Labels.label! "reduce_proj"))
    (hSF : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hIR : (ConLecheX86.Hand.Prove.F7.AsksC.asksRangeMcK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nrr).Meets 0
      (Kraken.Labels.label! "asks_range_mc"))
    (hLR : (ConLecheX86.Hand.Prove.F7.AsksC.asksInstLrK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0 (Kraken.Labels.label! "asks_inst_lr")) :
    (plC W K L npl f).Meets 0 (Kraken.Labels.label! "proj_lazy") :=
  proj_lazy_meets_code W K L (codePL_infix hk) npl f hng hnr hnrr hns hnp hRn hSL hEF hG hXS hP hCV hCI hW hRP hSF hIR hLR

end Final

end

end ConLecheX86.Hand.Prove.F7.ProjLazy
