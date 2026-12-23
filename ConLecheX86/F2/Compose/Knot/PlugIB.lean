import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F7.Infer.LamTop
import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.Infer.BodyTop
import ConLecheX86.F2.Prove.F7.Infer.Text
import ConLecheX86.F2.Prove.View.HFacts
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Env.EnvFindProj
import ConLecheX86.F2.Prove.Env.EnvFindTable
import ConLecheX86.F2.Prove.F5.SpineText2
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Prove.F7.PartKnotWcM
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Knot.PlugLitDefs
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Values.PartKnotFnsM
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.EntryMeets2
import ConLecheX86.F2.Prove.F7.Infer.EntryText
import ConLecheX86.F2.Prove.F7.Infer.DargText
import ConLecheX86.Hand.Prove.F7.InferNioM
import ConLecheX86.Compose.Bridge.KeptDefs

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
  ∃ ns nf np nls nli nlo nl nar nrr nin nab nm : Nat,
    ns + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧ nf + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    np + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧ nls + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    nli + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧ nlo + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    nl + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧ nar + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    nrr + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧ nin + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    nab + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧ nm + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    (ConLecheX86.F2.Prove.F7.Infer.mkSortK (ConLecheX86.F2.Prove.F7.KView.withEnv W) ns).Meets 0
      (Kraken.Labels.label! "st_mk_sort") ∧
    (ConLecheX86.F2.Prove.F7.mkFVarK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nf).Meets 0
      (Kraken.Labels.label! "st_mk_fvar") ∧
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
    (ConLecheX86.F2.Prove.F7.Infer.absRangeI (ConLecheX86.F2.Prove.F7.KView.withEnv W) nar).Meets 0
      (Kraken.Labels.label! "abs_range") ∧
    (ConLecheX86.F2.Prove.F7.instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nrr).Meets 0
      (Kraken.Labels.label! "inst_rev_range_m") ∧
    (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) nin).Meets 0
      (Kraken.Labels.label! "inst1_m") ∧
    (ConLecheX86.F2.Prove.F7.Infer.abs1I (ConLecheX86.F2.Prove.F7.KView.withEnv W) nab).Meets 0
      (Kraken.Labels.label! "abs1") ∧
    (∀ n, ConLecheX86.F2.Prove.F7.KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n →
      (ConLecheX86.F2.Prove.F7.Infer.dargC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0
        (Kraken.Labels.label! "infer_darg")) ∧
    (∀ n, ConLecheX86.F2.Prove.F7.KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n →
      (ConLecheX86.F2.Prove.F7.Infer.GuardSig.guardC2 W K n).Meets 0 (Kraken.Labels.label! "infer_guard")) ∧
    (ConLecheX86.F2.Prove.F7.domMatchGoK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nm).Meets 0
      (Kraken.Labels.label! "dom_match_go0")

/-- The bundle at the map's knot view and the knot of `InferBodyAt`, with the type of a literal of bytes (`lit_type`) and
`infer`'s kept-table bundle at the same view (what `infer_nio_m` calls). -/
abbrev InferBodyCalleesAt [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    Prop :=
  InferBodyCallees (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL)
    (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)) ∧
  ConLecheX86.F2.Compose.Knot.PlugLit.LitTypeAt M V ∧
  ConLecheX86.F2.Compose.Values.PartKnotFnsM.InferOutLM M V.WL

theorem inferBodyAt_of [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (hcal : InferBodyCalleesAt M V) :
  ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL))
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)) (f + 1) →
    (ConLecheX86.F2.Prove.F7.Infer.bodyC V.L2 (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL)
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)) f).Meets 0
      (Kraken.Labels.label! "infer_body") := by
  obtain ⟨_ki, hi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_infer
  obtain ⟨_ke, he⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨_kq, hq⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_env_find_proj
  obtain ⟨_kt, ht⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_env_find_table
  obtain ⟨_ks, hs⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_spine
  obtain ⟨⟨hL, hmax, ns, nf, np, nls, nli, nlo, nl, nar, nrr, nin, nab, nm, hns, hnf, hnp, hnls, hnli, hnlo, hnl,
    hnar, hnrr, hnin, hnab, hnm, hms, hfv, hpi, hls, hli, hlo, hct, hilp, har, hrr, hin, hab, hdarg, hguard, hdm⟩,
    ⟨_nlt, hnlt, hlt⟩, ngt, npt, ngx, npx, hngt, hnpt, hngx, hnpx, htg, htp, hxg, hxp, hT1, hPI⟩ := hcal
  have hK : ∀ fe f e d i,
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2) fe (f + 1) e).infer d i =
        ConLecheX86.Prove.F7.Infer.Entry.slotI (ConLecheX86.Model.probeU fe e .infer)
          (ConLecheX86.F2.Prove.F7.Infer.Entry.putKept V.L2 fe e .infer)
          (fun i => ConLecheX86.Model.inferBodyWHF2 V.L2 e
            (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2) fe f e) fe d i) i :=
    fun fe f e d i => ConLecheX86.F2.Prove.F7.Infer.Entry.today_slotI V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)
      (ConLecheX86.F2.Prove.F7.KnotWc.m3_infer_bodies V.L2) fe f e d i
  have hKio : ∀ fe f e d i,
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2) fe (f + 1) e).inferIO d i =
        ConLecheX86.Prove.F7.Infer.Entry.slotI (ConLecheX86.Compose.Bridge.Kept.xProbe fe e 1)
          (ConLecheX86.F2.Prove.F7.Infer.Entry.putKept V.L2 fe e (ConLecheX86.Compose.Bridge.Kept.xSlot e 1))
          (fun i => ConLecheX86.Model.inferBodyIOHF2
            (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2) fe f e) fe d i) i := by
    intro fe f e d i
    have hpx : ConLecheX86.Compose.Bridge.Kept.xProbe fe e 1 = ConLecheX86.Model.probeU fe e .inferIO :=
      funext (ConLecheX86.Compose.Bridge.Kept.xprobe_one fe e)
    have hux : ConLecheX86.F2.Prove.F7.Infer.Entry.putKept V.L2 fe e (ConLecheX86.Compose.Bridge.Kept.xSlot e 1) =
        ConLecheX86.F2.Prove.F7.Infer.Entry.putKept V.L2 fe e .inferIO := by
      funext h v; cases e <;> rfl
    rw [hpx, hux]
    exact ConLecheX86.F2.Prove.F7.Infer.Entry.today_slotIO V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)
      (ConLecheX86.F2.Prove.F7.KnotWc.m3_infer_bodies V.L2) fe f e d i
  intro f
  induction f using Nat.strongRecOn with
  | _ f ih =>
  intro hb
  have hniom := ConLecheX86.Hand.Prove.F7.InferNioM.niom_meets_code
    (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2))
    (ConLecheX86.F2.Prove.F7.Infer.Entry.code_at hi) (ConLecheX86.F2.Prove.F7.Infer.Text.hk_niom hi)
    (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL)
    (fun fe e => ConLecheX86.Model.probeU fe e .infer)
    (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept V.L2 fe e .infer)
    ConLecheX86.Compose.Bridge.Kept.xProbe
    (fun fe e f h v => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept V.L2 fe e
      (ConLecheX86.Compose.Bridge.Kept.xSlot e f) h v)
    hK hKio hngt hnpt hngx hnpx htg hT1.t1Inline htp hPI hxg hxp f
    (fun f' hf' hb' => ih f' hf' hb') (fun m hm => hb m (Nat.lt_succ_of_lt hm))
  exact ConLecheX86.F2.Prove.F7.Infer.Body.Top.infer_body_meets V.L2 (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL)
    (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2))
    (ConLecheX86.F2.Prove.F7.Infer.Text.hk_body hi)
    (fun _ _ _ h => ConLecheX86.F2.Prove.View.inferH_of_slots h.1.wf h.2.2.2.1.wk h.2.2.2.1.bi)
    hL hmax (fun _ _ _ h => h.2.2.2.1.wkOK)
    hns hnf hnp hnls hnli hms hfv hpi hls hli
    (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets he)
    (ConLecheX86.F2.Prove.Env.FindProj.env_find_proj_meets hq)
    (ConLecheX86.F2.Prove.Env.FindTable.env_find_table_meets ht)
    (ConLecheX86.F2.Prove.F5.Spine.spine_len_meets_f2 hs) (ConLecheX86.F2.Prove.F5.Spine.spine_fill_meets_f2 hs)
    hnlo hnl hnar hnrr hnin hnab hlo hnlt hlt hct hilp har hrr hin hab hdarg hguard hnm hdm
    (fun n => ConLecheX86.F2.Prove.F7.Infer.Body.App.missStep_theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2) n)
    (fun fe e => ConLecheX86.Model.probeU fe e .infer)
    (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept V.L2 fe e .infer)
    hK hT1 (fun fe h v σ => by rw [ConLecheX86.F2.Prove.F7.Infer.Entry.putKept_of_kept rfl]) hnpt htp f hb hniom

theorem inferBodyAt [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (hcal : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, InferBodyCalleesAt M V) :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views,
  ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL))
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)) (f + 1) →
    (ConLecheX86.F2.Prove.F7.Infer.bodyC V.L2 (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL)
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)) f).Meets 0
      (Kraken.Labels.label! "infer_body") :=
  fun M _ hM V => inferBodyAt_of M V (hcal M hM V)

/-- **`infer_body` at a lambda with a wanted type, at one map and views**, from the placement and `hcal`: `lamWC` at every rank whose
family meets its contracts, for every wanted type. -/
theorem inferLamAt_of [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (hcal : InferBodyCalleesAt M V) :
  ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL))
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)) (f + 1) → ∀ P : Handle,
    (ConLecheX86.F2.Prove.F7.Infer.Body.lamWC (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL)
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)) P f).Meets 0
      (Kraken.Labels.label! "infer_body") := by
  obtain ⟨_ki, hi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_infer
  obtain ⟨⟨-, -, ns, nf, np, nls, nli, nlo, nl, nar, nrr, nin, nab, nm, hns, hnf, hnp, -, hnli, -, -,
    hnar, hnrr, -, -, hnm, hms, hfv, hpi, -, hli, -, -, -, har, hrr, -, -, -, -, hdm⟩, -⟩ := hcal
  intro f hb P
  exact ConLecheX86.F2.Prove.F7.Infer.Body.infer_body_w_meets V.L2 (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL)
    (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2))
    (ConLecheX86.F2.Prove.F7.Infer.Text.hk_body hi) hnf hfv hnrr hrr hnar har hnp hpi hnli hli hns hms hnm hdm
    f (hb f (Nat.lt_succ_self f)) P

theorem inferLamAt [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (hcal : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, InferBodyCalleesAt M V) :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views,
  ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL))
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)) (f + 1) → ∀ P : Handle,
    (ConLecheX86.F2.Prove.F7.Infer.Body.lamWC (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL)
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)) P f).Meets 0
      (Kraken.Labels.label! "infer_body") :=
  fun M _ hM V => inferLamAt_of M V (hcal M hM V)

end ConLecheX86.F2.Compose.Knot.PlugIB
