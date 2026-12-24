import ConLecheX86.F2.Compose.Knot.PlugIB
import ConLecheX86.F2.Prove.F7.Infer.EntryText
import ConLecheX86.F2.Prove.Env.EnvFindTableText
import ConLecheX86.F2.Prove.F5.SpineText2
import ConLecheX86.F2.Prove.Env.EnvFindProjText
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Prove.Env.EnvFindText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Knot.PlugIB

theorem inferBodyAt_of [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (hcal : InferBodyCalleesAt M V) :
  ∀ f, 1 ≤ f → ConLecheX86.F2.Prove.F7.KnotBelow
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL))
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)) (f + 1) →
    (ConLecheX86.F2.Prove.F7.Infer.bodyC V.L2 (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL)
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)) f).Meets 0
      (Kraken.Labels.label! "infer_body") := by
  obtain ⟨_ki, hi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_infer
  obtain ⟨_ke, he⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨_kq, hq⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_env_find_proj
  obtain ⟨_kt, ht⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_env_find_table
  obtain ⟨_ks, hs⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_spine
  obtain ⟨⟨hL, hmax, hcf, hSt, ns, nf, np, nls, nli, nlo, nl, nar, nrr, nin, nm, nrc, hns, hnf, hnp, hnls, hnli, hnlo, hnl,
    hnar, hnrr, hnin, hnm, hnrc, hms, hfv, hpi, hls, hli, hlo, hct, hilp, har, hrr, hin, hdarg, hguard, hdm, hLR, hdmLv, hCW, hrc⟩,
    ⟨_nlt, hnlt, hlt⟩, ngt, npt, ngx, npx, hngt, hnpt, hngx, hnpx, htg, htp, hxg, hxp, hT1, hPI, hfar, hwg, hwp⟩ := hcal
  have hK : ∀ fe f e d i,
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2) fe (f + 1) e).infer d i =
        ConLecheX86.Prove.F7.Infer.Entry.slotI (ConLecheX86.Model.probeU fe e .infer)
          (ConLecheX86.F2.Prove.F7.Infer.Entry.putKept V.L2 fe e .infer)
          (fun i => ConLecheX86.Model.inferBodyRHF2 V.L2 ConLecheX86.F2.Prove.Head.rawF e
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
  intro hf1 hb
  have hniom := ConLecheX86.Hand.Prove.F7.InferNioM.niom_meets_code
    (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2))
    (ConLecheX86.F2.Prove.F7.Infer.Entry.code_at hi) (ConLecheX86.F2.Prove.F7.Infer.Text.hk_niom hi)
    (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL)
    (fun fe e => ConLecheX86.Model.probeU fe e .infer)
    (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept V.L2 fe e .infer)
    ConLecheX86.Compose.Bridge.Kept.xProbe
    (fun fe e f h v => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept V.L2 fe e
      (ConLecheX86.Compose.Bridge.Kept.xSlot e f) h v)
    hK hKio hngt hnpt hngx hnpx htg hT1.t1Inline htp hPI hfar hxg hxp f
    (fun f' h1 hf' hb' => ih f' hf' h1 hb') (fun m hm => hb m (Nat.lt_succ_of_lt hm))
  exact ConLecheX86.F2.Prove.F7.Infer.Body.Top.infer_body_meets V.L2 (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL)
    (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2))
    (ConLecheX86.F2.Prove.F7.Infer.Text.hk_body hi)
    (fun _ _ _ h => ConLecheX86.F2.Prove.View.inferH_of_slots h.1.wf h.2.2.2.1.wk h.2.2.2.1.bi)
    hL hmax (fun _ _ _ h => h.2.2.2.1.wkOK)
    hns hnf hnp hnls hnli hms hfv hcf hSt hpi hls hli
    (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets he)
    (ConLecheX86.F2.Prove.Env.FindProj.env_find_proj_meets hq)
    (ConLecheX86.F2.Prove.Env.FindTable.env_find_table_meets ht)
    (ConLecheX86.F2.Prove.F5.Spine.spine_len_meets_f2 hs) (ConLecheX86.F2.Prove.F5.Spine.spine_fill_meets_f2 hs)
    hnlo hnl hnar hnrr hnin hlo hnlt hlt hct hilp har hrr hnrc hrc hin hdarg hguard hnm hdm hLR hdmLv
    (fun n => ConLecheX86.F2.Prove.F7.Infer.Body.App.missStep_theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2) n)
    (fun fe e => ConLecheX86.Model.probeU fe e .infer)
    (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept V.L2 fe e .infer)
    hK hT1 hfar (fun fe h v σ => by rw [ConLecheX86.F2.Prove.F7.Infer.Entry.putKept_of_kept rfl]) hnpt htp hngx hwg hnpx hwp hngt htg hCW
    probe_kept (fun _ _ _ _ => rfl) (fun n => ConLecheX86.F2.Prove.F7.Infer.Body.App.selfOK_theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2) n) f hf1 hb hniom

theorem inferBodyAt [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
    (hcal : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, InferBodyCalleesAt M V) :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views,
  ∀ f, 1 ≤ f → ConLecheX86.F2.Prove.F7.KnotBelow
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL))
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)) (f + 1) →
    (ConLecheX86.F2.Prove.F7.Infer.bodyC V.L2 (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL)
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)) f).Meets 0
      (Kraken.Labels.label! "infer_body") :=
  fun M _ hM V => inferBodyAt_of M V (hcal M hM V)

/-- **`infer_body` at a lambda with a wanted type, at one map and views**, from the placement and `hcal`: `lamWC` at every rank whose
family meets its contracts, for every wanted type. -/
theorem inferLamAt_of [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (hcal : InferBodyCalleesAt M V) :
  ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL))
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)) (f + 1) → ∀ P : Handle,
    (ConLecheX86.F2.Prove.F7.Infer.Body.lamWC (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL)
      (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2)) P f).Meets 0
      (Kraken.Labels.label! "infer_body") := by
  obtain ⟨_ki, hi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_infer
  obtain ⟨⟨-, -, hcf, hSt, ns, nf, np, nls, nli, nlo, nl, nar, nrr, nin, nm, nrc, hns, hnf, hnp, -, hnli, -, -,
    hnar, hnrr, -, hnm, hnrc, hms, hfv, hpi, -, hli, -, -, -, har, hrr, -, -, -, hdm, -, -, -, hrc⟩, -, ngt, -, -, -, hngt, -, -, -, htg, -⟩ := hcal
  intro f hb P
  exact ConLecheX86.F2.Prove.F7.Infer.Body.infer_body_w_meets V.L2 (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M V.WL)
    (ConLecheX86.F2.Prove.F7.theKnot V.L2 (ConLecheX86.Model.knotBodiesF2 V.L2))
    (ConLecheX86.F2.Prove.F7.Infer.Text.hk_body hi) hnf hfv hnrr hrr hnrc hrc hnar har hnp hpi hnli hli hns hms hnm hdm
    (probeT := fun fe e => ConLecheX86.Model.probeU fe e .infer) (fun _ _ _ _ => rfl) hngt htg f (hb f (Nat.lt_succ_self f)) hcf (hSt f) P

theorem inferLamAt [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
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
