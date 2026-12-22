import ConLecheX86Text.Version9
import ConLecheX86.F2.Compose.Values.PartKnotFnsM
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.F2.Compose.Supply.GivenFClosed
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F7.WhnfCoreLemmas
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaC

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Supply.KnotC3

/-! ## The callee contracts the knot needs, at a map and views -/

section
variable [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)

abbrev WhnfCoreMeetsAt : Prop :=
  ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version9.fn.whnf_core k →
    ∀ {N : ConLecheX86.Prove.F7.WhnfCore.Needs},
    ConLecheX86.F2.Prove.F7.WhnfCore.Hyp (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) V.L2 N →
    ∀ n : Nat, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) n →
      (ConLecheX86.F2.Prove.F7.whnfCoreC
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) n).Meets 0 (Kraken.Labels.label! "whnf_core")

abbrev WhnfCoreHypAt : Prop :=
  ∃ N : ConLecheX86.Prove.F7.WhnfCore.Needs,
    ConLecheX86.F2.Prove.F7.WhnfCore.Hyp (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) V.L2 N

abbrev ReduceProjAt : Prop :=
  ∃ nr : Nat, nr + 128 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
      (ConLecheX86.F2.Prove.F7.WhnfCore.rpC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) nr f).Meets 0 (Kraken.Labels.label! "reduce_proj")

abbrev IotaRecAt : Prop :=
  ∃ ni : Nat, ni + 128 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
      (ConLecheX86.F2.Prove.F7.WhnfCore.irC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) ni f).Meets 0 (Kraken.Labels.label! "iota_rec")

abbrev InferOutAt : Prop := ConLecheX86.F2.Compose.Values.PartKnotFnsM.InferOutLM M V.WL

abbrev WhnfOutAt : Prop :=
  ∃ ng np : Nat, ng + 48 ≤ ConLecheX86.Prove.F7.cStackSlack ∧ np + 48 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    (ConLecheX86.F2.Prove.F7.Whnf.getC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (fun fe e => ConLecheX86.Model.probeU fe e .whnf) ng).Meets 0 (Kraken.Labels.label! "kr_x_get") ∧
    (ConLecheX86.F2.Prove.F7.Whnf.putC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (fun fe e => ConLecheX86.Model.putUMF2 V.L2 fe e .whnf) np).Meets 0 (Kraken.Labels.label! "kr_x_put")

abbrev ReduceNatAt : Prop :=
  ∃ nr : Nat, nr + 48 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
      (ConLecheX86.F2.Prove.F7.Whnf.rnC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) nr f).Meets 0 (Kraken.Labels.label! "reduce_nat")

/-- **K16a**: `whnf_core_ua` at every rank below, with its room: `whnf`'s second F7 callee (`whnf` calls
`whnf_core_ua` where it called `unfold_def`), the contract `WhnfCoreUaC.uaC` at the map's whole view and the knot
`KnotWc.Km V.L2`. -/
abbrev WhnfCoreUaAt : Prop :=
  ∃ nua : Nat, nua + 48 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
      (ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) nua f).Meets 0 (Kraken.Labels.label! "whnf_core_ua")

abbrev InferBodyAt : Prop :=
  ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL))
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.m3BodiesU5F2 V.L2)) (f + 1) →
    (ConLecheX86.F2.Prove.F7.Infer.bodyC (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL)
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.m3BodiesU5F2 V.L2)) f).Meets 0
      (Kraken.Labels.label! "infer_body")

abbrev DefeqOutAt : Prop :=
  ∃ dg dp dl : Nat, dg + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧ dp + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    dl + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    (ConLecheX86.F2.Prove.F7.DefeqC.pmGetK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) dg).Meets 0
      (Kraken.Labels.label! "pm_get") ∧
    (ConLecheX86.F2.Prove.F7.DefeqC.pmPutK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) dp).Meets 0
      (Kraken.Labels.label! "pm_put") ∧
    (ConLecheX86.F2.Prove.F7.DefeqC.pmGetLK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) dl).Meets 0
      (Kraken.Labels.label! "pm_get_l")

end

/-- The type of the binder `hc3`, under its instances. -/
abbrev Hc3 [XHost] : Prop :=
  ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
    ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL

/-! ## The knot's value at one map and views -/

/-- **The knot's function value at a map and views** from the callee contracts there; placements, `HypWC`, the
five per-function theorems and the packing paid. -/
theorem knotFns_at_of [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ConLecheX86.Text.Version9.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (hwcm : WhnfCoreMeetsAt M V) (oWC : WhnfCoreHypAt M V) (oI : InferOutAt M V) (oW : WhnfOutAt M V)
    (oRN : ReduceNatAt M V) (oUA : WhnfCoreUaAt M V) (oIB : InferBodyAt M V) (oDO : DefeqOutAt M V)
    (oDB : ConLecheX86.F2.Compose.Supply.GivenFClosed.HdbodyM M V) :
    ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL := by
  obtain ⟨_kwc, hwc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_whnf_core
  obtain ⟨_kw, hw⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_whnf
  obtain ⟨_kd, hd⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_defeq
  obtain ⟨_ki, hi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_infer
  obtain ⟨ng, np, hng, hnp, hget, hput⟩ := oW
  obtain ⟨nr, hnr, hrn⟩ := oRN
  obtain ⟨nua, hnua, hua⟩ := oUA
  obtain ⟨dg, dp, dl, hdg, hdp, hdl, hpmg, hpmp, hpml⟩ := oDO
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    ConLecheX86.F2.Compose.Values.PartKnotFnsM.knotFnsM_c3M M V.WL hwc hw hd hi
      (HypWC := fun W K L N => ConLecheX86.F2.Prove.F7.WhnfCore.Hyp W K L N)
      hwcm oWC oI hng hnp hnr hnua hget hput hrn hua oIB hdg hdp hpmg hpmp hdl hpml oDB
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem knotFns_c3_rel [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ConLecheX86.Text.Version9.rodata]
    (hwcm : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, WhnfCoreMeetsAt M V)
    (oWC : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, WhnfCoreHypAt M V)
    (oI : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, InferOutAt M V)
    (oW : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, WhnfOutAt M V)
    (oRN : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ReduceNatAt M V)
    (oUA : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, WhnfCoreUaAt M V)
    (oIB : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, InferBodyAt M V)
    (oDO : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, DefeqOutAt M V)
    (oDB : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Supply.GivenFClosed.HdbodyM M V) :
    Hc3 :=
  fun M _ hM V => knotFns_at_of M V (hwcm M hM V) (oWC M hM V) (oI M hM V) (oW M hM V) (oRN M hM V)
    (oUA M hM V) (oIB M hM V) (oDO M hM V) (oDB M hM V)

example [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ConLecheX86.Text.Version9.rodata] (h : Hc3)
    (P : ConLecheX86.F2.Compose.ValueM.MapAt) (n : Nat) :
    ConLecheX86.F2.Compose.KnotM.KnotFnsM P.M (ConLecheX86.F2.Compose.ValueM.viewsAt P.M P.Lw P.is n).WL :=
  ConLecheX86.F2.Compose.Supply.GivenFClosed.knotFns_at h P n

end ConLecheX86.F2.Compose.Supply.KnotC3
