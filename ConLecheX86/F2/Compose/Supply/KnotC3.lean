import ConLecheX86.F2.Compose.Supply.AsksSupply
import ConLecheX86.F2.Prove.Head.ProjC
import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Values.PartKnotFnsM
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.F2.Compose.Supply.GivenFClosed
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F7.WhnfCoreLemmas
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaC
import ConLecheX86.F2.Compose.Supply.HeadSupplyText
import ConLecheX86.F2.Compose.Bridge.AskWhole
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Prove.Kept.PairFarText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Supply.KnotC3

/-! ## The callee contracts the knot needs, at a map and views -/

section
variable [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)

abbrev WhnfCoreHypAt : Prop :=
  ∃ N : ConLecheX86.Prove.F7.WhnfCore.Needs,
    ConLecheX86.F2.Prove.F7.WhnfCore.Hyp (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) ⟨V.L2, ConLecheX86.F2.Prove.Head.wmF, 4⟩ N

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

/-- `wm_run` at the ranks below, at the map's whole view: the head machine at the knot's index `f` with the fuel bound `f`, in the room `nw`. -/
abbrev WmRunAt : Prop :=
  ∃ nw : Nat, nw + 48 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
      (ConLecheX86.F2.Prove.Head.wmRunC V.L2 (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) ConLecheX86.F2.Prove.Head.wmF nw f f).Meets 0 (Kraken.Labels.label! "wm_run")

/-- `WhnfCore.Hyp`'s field `pl`: `wm_proj` at the ranks below, at the map's whole view. -/
abbrev WmProjAt : Prop :=
  ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
      (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
    (ConLecheX86.F2.Prove.Head.wmProjC V.L2 (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) ConLecheX86.F2.Prove.Head.wmF 0 f f).Meets 0 (Kraken.Labels.label! "wm_proj")

abbrev InferOutAt : Prop := ConLecheX86.F2.Compose.Values.PartKnotFnsM.InferOutLM M V.WL

abbrev WhnfOutAt : Prop :=
  ∃ ng np : Nat, ng + 48 ≤ ConLecheX86.Prove.F7.cStackSlack ∧ np + 48 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    (ConLecheX86.F2.Prove.F7.Whnf.getC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (fun fe e => ConLecheX86.Model.probeU fe e .whnf) ng).Meets 0 (Kraken.Labels.label! "kr_x_get") ∧
    (ConLecheX86.F2.Prove.F7.Whnf.putWC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.Model.putWMF2 V.L2) np).Meets 0 (Kraken.Labels.label! "kr_x_put_w")

abbrev ReduceNatAt : Prop :=
  ∃ nr : Nat, nr + 48 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
      (ConLecheX86.F2.Prove.F7.Whnf.rnC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) nr f).Meets 0 (Kraken.Labels.label! "reduce_nat")

abbrev WhnfCoreUaAt : Prop :=
  ∃ nua : Nat, nua + 48 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
      (ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) nua f).Meets 0 (Kraken.Labels.label! "whnf_core_ua")

abbrev InferBodyAt : Prop :=
  ∀ f, 1 ≤ f → ConLecheX86.F2.Prove.F7.KnotBelow
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL))
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)) (f + 1) →
    (ConLecheX86.F2.Prove.F7.Infer.bodyC V.L2 (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL)
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)) f).Meets 0
      (Kraken.Labels.label! "infer_body")

abbrev InferLamBodyAt : Prop :=
  ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL))
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)) (f + 1) → ∀ P : Handle,
    (ConLecheX86.F2.Prove.F7.Infer.Body.lamWC (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL)
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)) P f).Meets 0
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

abbrev MoveAt : Prop :=
  ∃ dm : Nat, dm + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    (ConLecheX86.F2.Prove.F7.Moved.moveC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) dm).Meets 0 (Kraken.Labels.label! "mq_move")

end

/-- The type of the binder `hc3`, under its instances. -/
abbrev Hc3 [XHost] : Prop :=
  ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
    ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL

/-! ## The knot's value at one map and views -/

/-- **The knot's function value at a map and views** from the callee contracts there; placements, the
six per-function theorems and the packing paid. -/
theorem knotFns_at_of [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (oWC : WhnfCoreHypAt M V) (oWR : WmRunAt M V) (oI : InferOutAt M V) (oW : WhnfOutAt M V)
    (oRN : ReduceNatAt M V) (oUA : WhnfCoreUaAt M V) (oIB : InferBodyAt M V) (oIL : InferLamBodyAt M V) (oDO : DefeqOutAt M V) (oMQ : MoveAt M V)
    (oDB : ConLecheX86.F2.Compose.Supply.GivenFClosed.HdbodyM M V) :
    ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL := by
  obtain ⟨_kwc, hwc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_whnf_core
  obtain ⟨_kw, hw⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_whnf
  obtain ⟨_kd, hd⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_defeq
  obtain ⟨_ki, hi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_infer
  obtain ⟨_kf, hf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_pm_far
  obtain ⟨_N, H⟩ := oWC
  obtain ⟨nw, hnw, hrun⟩ := oWR
  obtain ⟨ng, np, hng, hnp, hget, hput⟩ := oW
  obtain ⟨nr, hnr, hrn⟩ := oRN
  obtain ⟨nua, hnua, hua⟩ := oUA
  obtain ⟨dg, dp, dl, hdg, hdp, hdl, hpmg, hpmp, hpml⟩ := oDO
  obtain ⟨dm, hdm, hmq⟩ := oMQ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    ConLecheX86.F2.Compose.Supply.HeadSupply.knotFnsKm M V.WL hwc hw hd hi H oI hng hnw hnp hnr hnua hget hrun
      (ConLecheX86.F2.Compose.Bridge.Kept.asksView_of (ConLecheX86.F2.Compose.Bridge.Kept.wholeAskEnvM M V.WL)) hput hrn hua oIB hdg hdp hpmg hpmp hdl hpml hdm hmq
      (ConLecheX86.F2.Prove.Kept.PairFar.pm_far_meets_text hf) (ConLecheX86.F2.Prove.Kept.PairFar.pm_over_meets_text hf) oDB
  exact ⟨h1, h2, h3, h4, h5, h6, fun n h => ConLecheX86.F2.Compose.Supply.AsksSupply.infer_of (ConLecheX86.F2.Prove.View.WholeM.wholeStk M V.WL) _ n h, oIL⟩

/-- **`hc3` from the callee contracts at every map**, each named hypothesis one abbreviation above. -/
theorem knotFns_c3_rel [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (oWC : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, WhnfCoreHypAt M V)
    (oWR : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, WmRunAt M V)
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
    (oIL : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, InferLamBodyAt M V)
    (oDO : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, DefeqOutAt M V)
    (oMQ : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, MoveAt M V)
    (oDB : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Supply.GivenFClosed.HdbodyM M V) :
    Hc3 :=
  fun M _ hM V => knotFns_at_of M V (oWC M hM V) (oWR M hM V) (oI M hM V) (oW M hM V) (oRN M hM V)
    (oUA M hM V) (oIB M hM V) (oIL M hM V) (oDO M hM V) (oMQ M hM V) (oDB M hM V)

example [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (h : Hc3)
    (P : ConLecheX86.F2.Compose.ValueM.MapAt) (n : Nat) :
    ConLecheX86.F2.Compose.KnotM.KnotFnsM P.M (ConLecheX86.F2.Compose.ValueM.viewsAt P.M P.Lw P.is n).WL :=
  ConLecheX86.F2.Compose.Supply.GivenFClosed.knotFns_at h P n

end ConLecheX86.F2.Compose.Supply.KnotC3
