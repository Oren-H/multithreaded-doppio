import ConLecheX86.F2.Compose.Supply.HeadSupply
import ConLecheX86.F2.Prove.F7.WhnfCoreText
import ConLecheX86.F2.Prove.Head.WhnfW
import ConLecheX86.F2.Prove.F7.Infer.EntryText
import ConLecheX86.Hand.Prove.F7.InferNioText
import ConLecheX86.F2.Prove.F7.DefeqEText
import ConLecheX86.F2.Prove.F7.DefeqEntryText
import ConLecheX86.F2.Prove.View.StkWhole

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Supply.HeadSupply

/-- **The knot's six functions at the knot that runs the head machine.** -/
theorem knotFnsH [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (C : EnvV → Bool → KnotH → ConLecheX86.Link.Head.WmFns)
    (dq : EnvV → Bool → KnotH → Nat → Handle → Handle → RM Bool) {kwc kw kd ki : Nat}
    (hwc : XInfixAt ConLecheX86.Text.Version37.fn.whnf_core kwc)
    (hw : XInfixAt ConLecheX86.Text.Version37.fn.whnf kw)
    (hd : XInfixAt ConLecheX86.Text.Version37.fn.defeq kd)
    (hi : XInfixAt ConLecheX86.Text.Version37.fn.infer ki)
    {N : ConLecheX86.Prove.F7.WhnfCore.Needs}
    (H : ConLecheX86.F2.Prove.F7.WhnfCore.Hyp (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L) (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) ⟨L2, C, 4⟩ N)
    (oI : InferOutH M L)
    {ng nw np nr nua : Nat} (hng : ng + 48 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hnw : nw + 48 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hnp : np + 48 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hnr : nr + 48 ≤ ConLecheX86.Prove.F7.cStackSlack) (hnua : nua + 48 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hget : (ConLecheX86.F2.Prove.F7.Whnf.getC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
      (fun fe e => ConLecheX86.Model.probeU fe e .whnf) ng).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hrun : ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) (f + 1) →
      (ConLecheX86.F2.Prove.Head.wmRunC L2 (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L) (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) C nw f f).Meets 0 (Kraken.Labels.label! "wm_run"))
    (hasks : ConLecheX86.F2.Prove.F7.Whnf.AsksView (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
    (hput : (ConLecheX86.F2.Prove.F7.Whnf.putWC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
      (ConLecheX86.Model.putWMF2 L2) np).Meets 0 (Kraken.Labels.label! "kr_x_put_w"))
    (hrn : ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) (f + 1) →
      (ConLecheX86.F2.Prove.F7.Whnf.rnC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) nr f).Meets 0 (Kraken.Labels.label! "reduce_nat"))
    (hua : ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) (f + 1) →
      (ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) nua f).Meets 0 (Kraken.Labels.label! "whnf_core_ua"))
    (hinbody : ∀ f, 1 ≤ f → ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L))
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) (f + 1) →
      (ConLecheX86.F2.Prove.F7.Infer.bodyC L2 (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L)
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) f).Meets 0
        (Kraken.Labels.label! "infer_body"))
    {dg dp : Nat} (hdg : dg + 512 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hdp : dp + 512 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hpmg : (ConLecheX86.F2.Prove.F7.DefeqC.pmGetK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) dg).Meets 0
      (Kraken.Labels.label! "pm_get"))
    (hpmp : (ConLecheX86.F2.Prove.F7.DefeqC.pmPutK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) dp).Meets 0
      (Kraken.Labels.label! "pm_put"))
    {dl : Nat} (hdl : dl + 512 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hpml : (ConLecheX86.F2.Prove.F7.DefeqC.pmGetLK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) dl).Meets 0
      (Kraken.Labels.label! "pm_get_l"))
    {dm : Nat} (hdm : dm + 512 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hmq : (ConLecheX86.F2.Prove.F7.Moved.moveC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) dm).Meets 0
      (Kraken.Labels.label! "mq_move"))
    (hfa : ConLecheX86.F2.Prove.Kept.PairFar.farC.Meets 32 (Kraken.Labels.label! "pm_far"))
    (hov : ConLecheX86.F2.Prove.Kept.PairFar.overC.Meets 64 (Kraken.Labels.label! "pm_over"))
    (hdbody : ∀ f, 1 ≤ f → ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) (f + 1) →
      (ConLecheX86.F2.Prove.F7.V13.armNeC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq)
        (fun e k fe => dq fe e k) f).Meets 0
        (Kraken.Labels.label! "defeq_body")) :
    (∀ n : Nat, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) n →
      (ConLecheX86.F2.Prove.F7.whnfCoreC
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) n).Meets 0 (Kraken.Labels.label! "whnf_core")) ∧
    (∀ n : Nat, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) n →
      (ConLecheX86.F2.Prove.F7.whnfC
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) n).Meets 0 (Kraken.Labels.label! "whnf")) ∧
    (∀ n : Nat, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) n →
      (ConLecheX86.F2.Prove.F7.inferC
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) n).Meets 0 (Kraken.Labels.label! "infer")) ∧
    (∀ n : Nat, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) n →
      (ConLecheX86.F2.Prove.F7.defeqC
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) n).Meets 0 (Kraken.Labels.label! "defeq")) ∧
    (∀ n : Nat, (ConLecheX86.F2.Prove.F7.defeqC
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) n).Meets 0 (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F7.defeqEC
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) n).Meets 0 (Kraken.Labels.label! "defeq_e")) ∧
    (∀ n : Nat, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) n →
      (ConLecheX86.F2.Prove.F7.inferNioC
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) n).Meets 0 (Kraken.Labels.label! "infer_nio")) := by
  obtain ⟨ngt, npt, ngx, npx, hngt, hnpt, hngx, hnpx, htg, htp, hxg, hxp, hT1, hPI, hfar, -, -⟩ := oI
  exact
    ⟨fun n hb => ConLecheX86.F2.Prove.F7.WhnfCore.whnf_core_meets (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L) (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) ⟨L2, C, 4⟩ hwc H n hb,
     fun n hb => ConLecheX86.F2.Prove.Head.whnf_meets_head L2 (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L) C dq hw
        (ConLecheX86.F2.Prove.F7.ReduceNat.ViewFlagsM.rnView_of_whole M L) hng hnw hnp hnr hnua hget hrun hasks hput hrn hua n hb,
     fun n hb => ConLecheX86.F2.Prove.F7.Infer.Entry.infer_meets_today
        (ConLecheX86.F2.Prove.F7.Infer.Entry.code_at hi) (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L) L2
        (fun fe => ConLecheX86.Link.Head.headBodiesF2 L2 C fe ConLecheX86.F2.Prove.Head.rawF (dq fe)) (head_infer_bodies C dq)
        ConLecheX86.Compose.Bridge.Kept.xProbe
        (fun fe e f h v => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e
          (ConLecheX86.Compose.Bridge.Kept.xSlot e f) h v)
        (fun fe e => funext (ConLecheX86.Compose.Bridge.Kept.xprobe_one fe e))
        (fun fe e => by funext h v; cases e <;> rfl)
        hngt hnpt hngx hnpx htg hT1.t1Inline hfar htp hPI hxg hxp hinbody n hb,
     fun n hb => ConLecheX86.F2.Prove.F7.Defeq.defeq_meets (bodyF := fun e k fe => dq fe e k)
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) hd (head_defeq_slot C dq)
        (ConLecheX86.Hand.Compose.DefeqPairKept.pairOfKept
          (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M L))
        (ConLecheX86.Hand.Compose.DefeqPairKept.pairPutI_whole M L)
        (ConLecheX86.F2.Prove.F7.SwView.of_stk (ConLecheX86.F2.Prove.View.WholeM.wholeStk M L))
        hdp hpmp hdg hpmg hdl hpml hdm hmq hfa hov hdbody n hb,
     fun n hD => ConLecheX86.F2.Prove.F7.DefeqE.defeq_e_meets
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.Head.headKnot L2 C dq) hd (head_defeqE C dq) n hD,
     fun n hb => ConLecheX86.Hand.Prove.F7.InferNio.nio_meets_today hi (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L) L2
        (fun fe => ConLecheX86.Link.Head.headBodiesF2 L2 C fe ConLecheX86.F2.Prove.Head.rawF (dq fe)) (head_infer_bodies C dq)
        ConLecheX86.Compose.Bridge.Kept.xProbe
        (fun fe e f h v => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e
          (ConLecheX86.Compose.Bridge.Kept.xSlot e f) h v)
        (fun fe e => funext (ConLecheX86.Compose.Bridge.Kept.xprobe_one fe e))
        (fun fe e => by funext h v; cases e <;> rfl)
        hngt hnpt hngx hnpx htg hT1.t1Inline htp hPI hfar hxg hxp hinbody n hb⟩

/-- **The knot's six functions at the checker's knot** `KnotWc.Km L2`. -/
theorem knotFnsKm [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {kwc kw kd ki : Nat}
    (hwc : XInfixAt ConLecheX86.Text.Version37.fn.whnf_core kwc)
    (hw : XInfixAt ConLecheX86.Text.Version37.fn.whnf kw)
    (hd : XInfixAt ConLecheX86.Text.Version37.fn.defeq kd)
    (hi : XInfixAt ConLecheX86.Text.Version37.fn.infer ki)
    {N : ConLecheX86.Prove.F7.WhnfCore.Needs}
    (H : ConLecheX86.F2.Prove.F7.WhnfCore.Hyp (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L) (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) ⟨L2, ConLecheX86.F2.Prove.Head.wmF, 4⟩ N)
    (oI : InferOutH M L)
    {ng nw np nr nua : Nat} (hng : ng + 48 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hnw : nw + 48 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hnp : np + 48 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hnr : nr + 48 ≤ ConLecheX86.Prove.F7.cStackSlack) (hnua : nua + 48 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hget : (ConLecheX86.F2.Prove.F7.Whnf.getC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
      (fun fe e => ConLecheX86.Model.probeU fe e .whnf) ng).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hrun : ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) (f + 1) →
      (ConLecheX86.F2.Prove.Head.wmRunC L2 (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L) (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) ConLecheX86.F2.Prove.Head.wmF nw f f).Meets 0 (Kraken.Labels.label! "wm_run"))
    (hasks : ConLecheX86.F2.Prove.F7.Whnf.AsksView (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
    (hput : (ConLecheX86.F2.Prove.F7.Whnf.putWC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
      (ConLecheX86.Model.putWMF2 L2) np).Meets 0 (Kraken.Labels.label! "kr_x_put_w"))
    (hrn : ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) (f + 1) →
      (ConLecheX86.F2.Prove.F7.Whnf.rnC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) nr f).Meets 0 (Kraken.Labels.label! "reduce_nat"))
    (hua : ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) (f + 1) →
      (ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) nua f).Meets 0 (Kraken.Labels.label! "whnf_core_ua"))
    (hinbody : ∀ f, 1 ≤ f → ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) (f + 1) →
      (ConLecheX86.F2.Prove.F7.Infer.bodyC L2 (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) f).Meets 0
        (Kraken.Labels.label! "infer_body"))
    {dg dp : Nat} (hdg : dg + 512 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hdp : dp + 512 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hpmg : (ConLecheX86.F2.Prove.F7.DefeqC.pmGetK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) dg).Meets 0
      (Kraken.Labels.label! "pm_get"))
    (hpmp : (ConLecheX86.F2.Prove.F7.DefeqC.pmPutK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) dp).Meets 0
      (Kraken.Labels.label! "pm_put"))
    {dl : Nat} (hdl : dl + 512 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hpml : (ConLecheX86.F2.Prove.F7.DefeqC.pmGetLK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) dl).Meets 0
      (Kraken.Labels.label! "pm_get_l"))
    {dm : Nat} (hdm : dm + 512 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hmq : (ConLecheX86.F2.Prove.F7.Moved.moveC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) dm).Meets 0
      (Kraken.Labels.label! "mq_move"))
    (hfa : ConLecheX86.F2.Prove.Kept.PairFar.farC.Meets 32 (Kraken.Labels.label! "pm_far"))
    (hov : ConLecheX86.F2.Prove.Kept.PairFar.overC.Meets 64 (Kraken.Labels.label! "pm_over"))
    (hdbody : ∀ f, 1 ≤ f → ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) (f + 1) →
      (ConLecheX86.F2.Prove.F7.V13.armNeC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2)
        (fun e k fe => ConLecheX86.F2.Prove.Head.dqF L2 fe e k) f).Meets 0
        (Kraken.Labels.label! "defeq_body")) :
    (∀ n : Nat, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) n →
      (ConLecheX86.F2.Prove.F7.whnfCoreC
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) n).Meets 0 (Kraken.Labels.label! "whnf_core")) ∧
    (∀ n : Nat, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) n →
      (ConLecheX86.F2.Prove.F7.whnfC
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) n).Meets 0 (Kraken.Labels.label! "whnf")) ∧
    (∀ n : Nat, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) n →
      (ConLecheX86.F2.Prove.F7.inferC
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) n).Meets 0 (Kraken.Labels.label! "infer")) ∧
    (∀ n : Nat, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) n →
      (ConLecheX86.F2.Prove.F7.defeqC
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) n).Meets 0 (Kraken.Labels.label! "defeq")) ∧
    (∀ n : Nat, (ConLecheX86.F2.Prove.F7.defeqC
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) n).Meets 0 (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F7.defeqEC
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) n).Meets 0 (Kraken.Labels.label! "defeq_e")) ∧
    (∀ n : Nat, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) n →
      (ConLecheX86.F2.Prove.F7.inferNioC
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) n).Meets 0 (Kraken.Labels.label! "infer_nio")) :=
  knotFnsH M L ConLecheX86.F2.Prove.Head.wmF (ConLecheX86.F2.Prove.Head.dqF L2) hwc hw hd hi H oI hng hnw hnp hnr hnua hget hrun hasks hput hrn hua hinbody hdg hdp hpmg hpmp hdl hpml hdm hmq hfa hov hdbody

end ConLecheX86.F2.Compose.Supply.HeadSupply
