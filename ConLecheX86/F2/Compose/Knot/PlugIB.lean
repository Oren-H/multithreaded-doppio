import ConLecheX86.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F7.Infer.LamTop
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.Infer.BodyTop
import ConLecheX86.F2.Prove.View.HFacts
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Env.EnvFindProj
import ConLecheX86.F2.Prove.Env.EnvFindTable
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Prove.F7.PartKnotWcM
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Knot.PlugLitDefs
import ConLecheX86.F2.Compose.Values.PartKnotFnsM
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.EntryMeets2
import ConLecheX86.Hand.Prove.F7.InferNioM
import ConLecheX86.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Prove.F7.Infer.Darg

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Knot.PlugIB

/-- What `infer_body_meets` takes besides the placements, the leaves paid here and the two view facts paid here,
at the view `W` and the knot `K`. -/
abbrev InferBodyCallees [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) : Prop :=
  (∀ fe x σ, ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → 83 ≤ x.hs.length) ∧
  (∀ fe img kp σ, (ConLecheX86.F2.Prove.F7.KView.withEnv W).keptOK fe img kp σ →
      σ.maxNatSize = ConLeche.Cached.maxNatSizeDefault) ∧
  ConLecheX86.F2.Prove.F7.CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W) ∧ (∀ n fe e, ConLecheX86.F2.Prove.F7.KnotSt (K fe n e)) ∧
  ∃ ns nf np nls nli nlo nl nar nrr nin nm nrc : Nat,
    ns + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧ nf + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    np + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧ nls + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    nli + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧ nlo + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    nl + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧ nar + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    nrr + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧ nin + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    nm + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧ nrc + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    (ConLecheX86.F2.Prove.F7.Infer.mkSortK (ConLecheX86.F2.Prove.F7.KView.withEnv W) ns).Meets 0
      (Kraken.Labels.label! "st_mk_sort") ∧
    (ConLecheX86.F2.Prove.F7.ctxOpenC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nf).Meets 0
      (Kraken.Labels.label! "ctx_open") ∧
    (ConLecheX86.F2.Prove.F7.Infer.mkPiK (ConLecheX86.F2.Prove.F7.KView.withEnv W) np).Meets 0
      (Kraken.Labels.label! "st_mk_pi") ∧
    (ConLecheX86.F2.Prove.F7.Infer.mkLSuccK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nls).Meets 0
      (Kraken.Labels.label! "st_mk_lsucc") ∧
    (ConLecheX86.F2.Prove.F7.Infer.mkLIMaxK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nli).Meets 0
      (Kraken.Labels.label! "st_mk_limax") ∧
    (ConLecheX86.F2.Prove.F7.litOkK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nlo).Meets 0
      (Kraken.Labels.label! "lit_ok") ∧
    (ConLecheX86.F2.Prove.F5c.constTyAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0
      (Kraken.Labels.label! "const_ty_at") ∧
    (ConLecheX86.F2.Prove.F7.instLPK W nl).Meets 0 (Kraken.Labels.label! "inst_lparams") ∧
    (ConLecheX86.F2.Prove.F7.ctxCloseC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nar).Meets 0
      (Kraken.Labels.label! "ctx_close") ∧
    (ConLecheX86.F2.Prove.F7.instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nrr).Meets 0
      (Kraken.Labels.label! "inst_rev_range_m") ∧
    (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) nin).Meets 0
      (Kraken.Labels.label! "inst1_m") ∧
    (∀ n, ConLecheX86.F2.Prove.F7.KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n →
      (ConLecheX86.F2.Prove.F7.Infer.dargC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0
        (Kraken.Labels.label! "infer_darg")) ∧
    (∀ n, ConLecheX86.F2.Prove.F7.KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n →
      (ConLecheX86.F2.Prove.F7.Infer.GuardSig.guardC2 W K n).Meets 0 (Kraken.Labels.label! "infer_guard")) ∧
    (ConLecheX86.Hand.Prove.F7.DomMatch.domMatchGo0FK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nm).Meets 0
      (Kraken.Labels.label! "dom_match_go0") ∧
    (ConLecheX86.F2.Prove.F7.InstLr.instLrK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0 (Kraken.Labels.label! "inst_lr") ∧
    ConLecheX86.F2.Prove.F7.DomMatchLv.dmLvC.Meets 0 (Kraken.Labels.label! "dom_match_lv") ∧
    ConLecheX86.F2.Prove.F7.Infer.Body.App.ConstWords W (fun fe e => ConLecheX86.Model.probeU fe e .infer) ∧
    (ConLecheX86.F2.Prove.F7.instRevRangeCK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nrc).Meets 0
      (Kraken.Labels.label! "inst_rev_range_c")

/-- The bundle at the map's knot view and the knot of `InferBodyAt`, with the type of a literal of bytes (`lit_type`) and
`infer`'s kept-table bundle at the same view (what `infer_nio_m` calls). -/
abbrev InferBodyCalleesAt [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    Prop :=
  InferBodyCallees (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL)
    (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)) ∧
  ConLecheX86.F2.Compose.Knot.PlugLit.LitTypeAt M V ∧
  ConLecheX86.F2.Compose.Values.PartKnotFnsM.InferOutLM M V.WL

theorem probe_kept (fe : EnvV) (h : Handle) (σ : RState) (hov : fe.ovl = []) :
    ConLecheX86.Model.probeU fe false .infer h σ = ConLecheX86.Model.keptTypeH false h σ := by
  rw [ConLecheX86.Prove.F7.WhnfCore.probeU_run, hov]
  show _ = (.ok (((σ.memos false).get .infer).get? h, σ) : Except _ _)
  cases ((σ.memos false).get .infer).get? h <;> rfl

end ConLecheX86.F2.Compose.Knot.PlugIB
