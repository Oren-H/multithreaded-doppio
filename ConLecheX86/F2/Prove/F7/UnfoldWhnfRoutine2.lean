import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F7.UnfoldWhnfMeets2
import ConLecheX86.F2.Prove.F7.UnfoldWhnfEpi2
import ConLecheX86.F2.Prove.F7.UnfoldWhnfHead2
import ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7 (KView whnfCoreC instRevRangeK)
open ConLecheX86.F2.Prove.F5c (constValAtK)

namespace ConLecheX86.F2.Prove.F7.UnfoldWhnf

variable [XHost] (K : EnvV → Nat → Bool → KnotH)

theorem uwh_meets_head {k : Nat} (W : KView) (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k)
    {n nu nd nm : Nat} (hnu : 128 ≤ nu) (hnd : nd + 8 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hnm : nm + 8 ≤ ConLecheX86.Prove.F7.cStackSlack) (hnm' : nm ≤ 65536)
    (hwc : (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core"))
    (hSF : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hIR : (instRevRangeK (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (hMA : (ConLecheX86.F2.Prove.F7.WhnfCore.mkAppNK W nm).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hV : ConLecheX86.Prove.Store.TablesKeep2 (KView.withEnv W).T)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hH : HeadRunsU W K n nu) :
    (ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.uwhC (KView.withEnv W) K n nu).Meets 0
      (Kraken.Labels.label! "unfold_whnf_c") := by
  have hLB := lbody_runs (W := W) (K := K) (n := n) hk hnu hnd hnm hIR hV hmk
  have hL := lamPath_runs (W := W) (K := K) hk hnu hLB
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨hargsC, hU⟩ := hargs
  refine runs_trans (hH x R ra t hcall hargsC hacc hU hstk) ?_
  rintro st ((hT | ⟨hpc, σ1, x1, φ1, v, kk, hpre, hmem⟩ | ⟨hpc, σ1, x1, φ1, v, kk, ty, b, hpre, hmem⟩ | hO) |
    ⟨hpc, σ1, x1, φ1, v, kk, ty, b, args, hpre, hmem⟩)
  · exact atTail_runs _ K hk (by omega) hwc hT
  · rw [hpc]
    exact runs_trans (buf_runs W K hk hnm' (by omega) hSF hMA x R ra t σ1 x1 φ1 v kk hpre hmem)
      (tailOr_runs _ K hk (by omega) hwc)
  · rw [hpc]
    exact runs_trans (hL x R ra t σ1 x1 φ1 v kk ty b st.data hpre hmem) (tailOr_runs _ K hk (by omega) hwc)
  · exact Runs.done hO
  · rw [hpc]
    exact runs_trans (hLB x R ra t σ1 x1 φ1 v kk ty b args st.data hpre hmem) (tailOr_runs _ K hk (by omega) hwc)

theorem uwh_meets {k : Nat} (W : KView) (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k)
    {n nu nd nm : Nat} (hnu : 128 ≤ nu) (hnd : nd + 8 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hnm : nm + 8 ≤ ConLecheX86.Prove.F7.cStackSlack) (hnm' : nm ≤ 65536)
    (hSL : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hCV : (constValAtK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "const_val_at"))
    (hSF : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hIR : (instRevRangeK (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (hMA : (ConLecheX86.F2.Prove.F7.WhnfCore.mkAppNK W nm).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hV : ConLecheX86.Prove.Store.TablesKeep2 (KView.withEnv W).T)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hwc : (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core"))
    (hW : ConLecheX86.Hand.Prove.F7.CvHit.CvT9 W) :
    (ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.uwhC (KView.withEnv W) K n nu).Meets 0
      (Kraken.Labels.label! "unfold_whnf_c") :=
  uwh_meets_head K W hk hnu hnd hnm hnm' hwc hSF hIR hMA hV hmk
    (head_runs_text (W := W) (K := K) hk n nu hnu hSL hEF hCV hW)

end ConLecheX86.F2.Prove.F7.UnfoldWhnf
