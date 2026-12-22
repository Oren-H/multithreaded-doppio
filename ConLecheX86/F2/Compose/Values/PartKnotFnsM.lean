import ConLecheX86Text.Version9
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.Compose.Bridge.KeptDefs
import ConLecheX86.Prove.F7.WhnfCoreLemmas
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.Hand.Prove.F7.InferNio
import ConLecheX86.Hand.Prove.F7.InferNioText
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Prove.F7.KnotWcE
import ConLecheX86.F2.Prove.F7.PartKnotWcM
import ConLecheX86.F2.Prove.F7.WhnfMeets2
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaC
import ConLecheX86.Hand.Check.Ua596Tie
import ConLecheX86.F2.Prove.F7.DefeqEntry
import ConLecheX86.F2.Prove.F7.Infer.EntryMeets2
import ConLecheX86.F2.Prove.F7.Infer.EntryText
import ConLecheX86.F2.Prove.F7.DefeqE
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.Hand.Compose.DefeqPairKept
import ConLecheX86.Hand.Compose.DefeqPairPutKept

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Values.PartKnotFnsM

def InferOutLM [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) : Prop :=
  ∃ ngt npt ngx npx : Nat, ngt + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    npt + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    ngx + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧ npx + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    (ConLecheX86.F2.Prove.F7.Infer.Entry.typeGetK
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L))
        (fun fe e => ConLecheX86.Model.probeU fe e .infer) ngt).Meets 0 (Kraken.Labels.label! "kr_type_get") ∧
    (ConLecheX86.F2.Prove.F7.Infer.Entry.typePutK
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L))
        (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e .infer) npt).Meets 0
      (Kraken.Labels.label! "kr_type_put") ∧
    (ConLecheX86.F2.Prove.F7.Infer.Entry.xGetK
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L))
        ConLecheX86.Compose.Bridge.Kept.xProbe ngx).Meets 0 (Kraken.Labels.label! "kr_x_get") ∧
    (ConLecheX86.F2.Prove.F7.Infer.Entry.xPutK
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L))
        (fun fe e f h v => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e
          (ConLecheX86.Compose.Bridge.Kept.xSlot e f) h v) npx).Meets 0 (Kraken.Labels.label! "kr_x_put") ∧
    ConLecheX86.F2.Prove.F7.Infer.Entry.T1Inline
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L))
        (fun fe e => ConLecheX86.Model.probeU fe e .infer) ∧
    ConLecheX86.F2.Prove.F7.Infer.Entry.T1PutInline
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L))
        (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e .infer)

theorem knotFnsM_c3M [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {kwc kw kd ki : Nat}
    (hwc : XInfixAt ConLecheX86.Text.Version9.fn.whnf_core kwc)
    (hw : XInfixAt ConLecheX86.Text.Version9.fn.whnf kw)
    (hd : XInfixAt ConLecheX86.Text.Version9.fn.defeq kd)
    (hi : XInfixAt ConLecheX86.Text.Version9.fn.infer ki)
    {HypWC : ConLecheX86.F2.Prove.F7.KView → (EnvV → Nat → Bool → KnotH) → Lim2 →
      ConLecheX86.Prove.F7.WhnfCore.Needs → Prop}
    (whnf_core_meets : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version9.fn.whnf_core k →
      ∀ {N : ConLecheX86.Prove.F7.WhnfCore.Needs},
      HypWC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) L2 N →
      ∀ n : Nat, ConLecheX86.F2.Prove.F7.KnotBelow
          (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
          (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) n →
        (ConLecheX86.F2.Prove.F7.whnfCoreC
          (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
          (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) n).Meets 0 (Kraken.Labels.label! "whnf_core"))
    (oWC : ∃ N : ConLecheX86.Prove.F7.WhnfCore.Needs,
      HypWC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) L2 N)
    (oI : InferOutLM M L)
    {ng np nr nua : Nat} (hng : ng + 48 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hnp : np + 48 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hnr : nr + 48 ≤ ConLecheX86.Prove.F7.cStackSlack) (hnua : nua + 48 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hget : (ConLecheX86.F2.Prove.F7.Whnf.getC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
      (fun fe e => ConLecheX86.Model.probeU fe e .whnf) ng).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hput : (ConLecheX86.F2.Prove.F7.Whnf.putC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
      (fun fe e => ConLecheX86.Model.putUMF2 L2 fe e .whnf) np).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (hrn : ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) (f + 1) →
      (ConLecheX86.F2.Prove.F7.Whnf.rnC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) nr f).Meets 0 (Kraken.Labels.label! "reduce_nat"))
    (hua : ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) (f + 1) →
      (ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) nua f).Meets 0 (Kraken.Labels.label! "whnf_core_ua"))
    (hinbody : ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L))
        (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.m3BodiesU5F2 L2)) (f + 1) →
      (ConLecheX86.F2.Prove.F7.Infer.bodyC (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L)
        (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.m3BodiesU5F2 L2)) f).Meets 0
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
    (hdbody : ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) (f + 1) →
      (ConLecheX86.F2.Prove.F7.armC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2)
        (fun e k fe => ConLecheX86.Model.M3c.defeqBodyBGF2 (fun _ k => ConLecheX86.Model.M3c.propIrrelSHF2 k fe)
          (fun e k => ConLecheX86.Model.M3c.lazyDeltaStepFHF2 e k fe) fe e k) f).Meets 0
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
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) n).Meets 0 (Kraken.Labels.label! "infer_nio")) := by
  obtain ⟨_N, H⟩ := oWC
  obtain ⟨ngt, npt, ngx, npx, hngt, hnpt, hngx, hnpx, htg, htp, hxg, hxp, hT1, hPI⟩ := oI
  exact
    ⟨fun n hb => whnf_core_meets hwc H n hb,
     fun n hb => ConLecheX86.F2.Prove.F7.Whnf.whnf_meets (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) hw
        (fun fe e => ConLecheX86.Model.probeU fe e .whnf)
        (fun fe e => ConLecheX86.Model.putUMF2 L2 fe e .whnf) (ConLecheX86.F2.Prove.F7.KnotWc.m3_whnf_slot L2)
        hng hnp hnr hnua hget hput hrn hua n hb,
     fun n hb => ConLecheX86.F2.Prove.F7.Infer.Entry.infer_meets_today
        (ConLecheX86.F2.Prove.F7.Infer.Entry.code_at hi) (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L) L2
        (ConLecheX86.Model.m3BodiesU5F2 L2) (ConLecheX86.F2.Prove.F7.KnotWc.m3_infer_bodies L2)
        ConLecheX86.Compose.Bridge.Kept.xProbe
        (fun fe e f h v => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e
          (ConLecheX86.Compose.Bridge.Kept.xSlot e f) h v)
        (fun fe e => funext (ConLecheX86.Compose.Bridge.Kept.xprobe_one fe e))
        (fun fe e => by funext h v; cases e <;> rfl)
        hngt hnpt hngx hnpx htg hT1 htp hPI hxg hxp hinbody n hb,
     fun n hb => ConLecheX86.F2.Prove.F7.Defeq.defeq_meets (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) hd (ConLecheX86.F2.Prove.F7.KnotWc.m3_defeq_slot L2)
        (ConLecheX86.Hand.Compose.DefeqPairKept.pairOfKept
          (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M L))
        (ConLecheX86.Hand.Compose.DefeqPairKept.pairPutI_whole M L) hdp hpmp hdl hpml hdbody n hb,
     fun n hD => ConLecheX86.F2.Prove.F7.DefeqE.defeq_e_meets
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km L2) hd (ConLecheX86.F2.Prove.F7.KnotWc.km_defeqE L2) n hD,
     fun n hb => ConLecheX86.Hand.Prove.F7.InferNio.nio_meets_today hi (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L) L2
        (ConLecheX86.Model.m3BodiesU5F2 L2) (ConLecheX86.F2.Prove.F7.KnotWc.m3_infer_bodies L2)
        ConLecheX86.Compose.Bridge.Kept.xProbe
        (fun fe e f h v => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e
          (ConLecheX86.Compose.Bridge.Kept.xSlot e f) h v)
        (fun fe e => funext (ConLecheX86.Compose.Bridge.Kept.xprobe_one fe e))
        (fun fe e => by funext h v; cases e <;> rfl)
        hngt hnpt hngx hnpx htg hT1 htp hPI hxg hxp hinbody n hb⟩

end ConLecheX86.F2.Compose.Values.PartKnotFnsM
