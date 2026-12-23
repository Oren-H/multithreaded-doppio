import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.Supply.CcvE
import ConLecheX86.F2.Compose.Supply.PartCcvFacts
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.KeptLbvM
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Compose.Bridge.LbvViewOf
import ConLecheX86.F2.Compose.Bridge.CcvAllLpWE191M
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Compose.Closed.HmeqWalkM
import ConLecheX86.F2.Compose.Bridge.LpsTierE
import ConLecheX86.F2.Compose.F11Edges.Ccv
import ConLecheX86.F2.Compose.Bridge.CcvEight158E
import ConLecheX86.F2.Compose.Bridge.EnvFindKnot
import ConLecheX86.F2.Compose.Closed.PartESort
import ConLecheX86.F2.Compose.Bridge.CcvHlbWE278
import ConLecheX86.F2.Compose.Bridge.CcvLitShapeWEM
import ConLecheX86.F2.Compose.Bridge.CcvResolveWEAt
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.F11.StreamRecsEC
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.HostOf
import ConLecheX86.Hand.Prove.Lpu.TopSpec
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Prove.F11.CcvBridgeR
import ConLecheX86.Hand.F2.Prove.F9.CcvTierR
import ConLecheX86.Hand.F2.Prove.F9.ResolveCR
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F9.Arms (CcvI ccvNeed calleeNeed)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.Supply.CcvE (theHlb)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.CcvEM

variable [XHost]

theorem ccv_tierM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ∀ fe cv aO aR aS,
      (ConLecheX86.F2.Compose.TierM.theTierMR M L).I.checkConstantVal fe cv aO aR aS
        = ConLecheX86.Model.Arms.checkConstantValAtR (ConLecheX86.F2.Compose.TierM.theTierMR M L).core
            (ConLecheX86.F2.Compose.Tier.theColdM3 L2) fe cv aO aR aS :=
  fun _ _ _ _ _ => rfl

/-- **`hok` at the map's tier**, from `HOKW`'s own two fields: the map's view carries the same `hOK`. -/
theorem hok_tierM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ∀ (fe : EnvV) (st : Store) (hs : List (BitVec 32)),
      (ConLecheX86.F2.Compose.TierM.theTierMR M L).V.hOK fe st hs →
        hs.length = 4096 ∧ ConLecheX86.F2.Prove.F9.Arms.HOK fe.wk hs :=
  fun _ _ _ h => ⟨h.bi.1, h.wk⟩

theorem wkflag_tierM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ∀ (fe : EnvV) (st : Store) (hs : List (BitVec 32)),
      (ConLecheX86.F2.Compose.TierM.theTierMR M L).V.hOK fe st hs →
        ∀ n, ∃ w, ConLecheX86.F2.Prove.F9.Arms.NFlagOK fe.wk n w := by
  intro fe st hs h n
  exact ConLecheX86.F2.Compose.Supply.PartCcvFacts.nflag_word h.wkOK n

theorem nflag_tierM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ∀ (fe : EnvV) (x : KImg (ConLecheX86.F2.Compose.TierM.theTierMR M L).V) (s : RState) (n : Handle),
      KRep (ConLecheX86.F2.Compose.TierM.theTierMR M L).V fe x s →
        (∃ v, s.store.node? n = some (.n v)) →
          n + 6 ≤ x.img.us.length ∧
            ConLecheX86.F2.Prove.F9.Arms.NFlagOK fe.wk n
              (ConLecheX86.Prove.Store.u64At x.img.us (n + 4)) := by
  intro fe x s n hrep hn
  obtain ⟨v, hv⟩ := hn
  refine ⟨?_, ConLecheX86.F2.Prove.F7.EnvOKW.flags hrep.2.2.1 n v hv⟩
  obtain ⟨ent, hent, hnode⟩ : ∃ ent, s.store.nodes[n]? = some ent ∧ ent.node = .n v := by
    cases hm : s.store.nodes[n]? with
    | none => simp [Store.node?, hm] at hv
    | some ent => simp [Store.node?, hm] at hv; exact ⟨ent, rfl, hv⟩
  obtain ⟨_, hsp⟩ := hrep.1.wf2.span n ent hent
  have hw6 : 6 ≤ ent.node.units := by
    rw [hnode]; cases v <;> simp [Node.units, Node.small, Node.words]
  have htl := hrep.1.wf2.top_le
  rw [hrep.1.arena.len]
  exact (fun (a b c d : Nat) (h1 : a + b ≤ c) (h2 : c ≤ d) (h3 : 6 ≤ b) => (by omega : a + 6 ≤ d))
    _ _ _ _ hsp htl hw6

theorem hdr_tierM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ∀ (fe : EnvV) (x : KImg (ConLecheX86.F2.Compose.TierM.theTierMR M L).V) (s : RState) (h : Handle),
      KRep (ConLecheX86.F2.Compose.TierM.theTierMR M L).V fe x s → ConLecheX86.Prove.F11.LiveN s.store h →
        h < 2 ^ 32 ∧ h < x.img.us.length ∧
          ConLecheX86.F2.Prove.F9.Arms.HdrOK (ConLecheX86.F2.Compose.Tier.theColdM3 L2)
            (fun st h => (looseBVarInS st (2 ^ 32 - 1) h 0).getD true) s.store h
            ((x.img.us.getD h 0#32).setWidth 64) := by
  intro fe x s h hrep hlive
  obtain ⟨ent, hent⟩ := Option.isSome_iff_exists.mp hlive
  have hI := hrep.1
  obtain ⟨h1, hsp⟩ := hI.wf2.span h ent hent
  have hwd := Node.units_pos ent.node
  have htl := hI.wf2.top_le
  have hcap := hI.wf2.cap_le
  have h32 : h < 2 ^ 32 :=
    (fun (a b c d : Nat) (e1 : a + b ≤ c) (e2 : c ≤ d) (e3 : d ≤ 2 ^ 32) (e4 : 0 < b) =>
      (by omega : a < 2 ^ 32)) _ _ _ _ hsp htl hcap hwd
  have hlen : h < x.img.us.length := by
    rw [hI.arena.len]
    exact (fun (a b c d : Nat) (e1 : a + b ≤ c) (e2 : c ≤ d) (e4 : 0 < b) =>
      (by omega : a < d)) _ _ _ _ hsp htl hwd
  have hH := (hI.arena.node h ent hent).1
  have hlbr : s.store.lbr h = ent.hdr.lbr := by simp [Store.lbr, Store.hdrD, Store.hdr?, hent]
  have hfv : s.store.hasFV h = ent.hdr.fv := by simp [Store.hasFV, Store.hdrD, Store.hdr?, hent]
  have hrange : ConLecheX86.F2.Prove.F9.Arms.rangeOf ((x.img.us.getD h 0#32).setWidth 64) = ent.hdr.lbr :=
    hH.lbr
  refine ⟨h32, hlen, ?_, ?_, ?_, ?_, ConLecheX86.F2.Prove.F9.Arms.isLamH_tag hent hH.tag⟩
  · intro h0
    show closedH s.store h = some true
    unfold closedH
    rw [hlbr, ← hrange, h0]
    simp [satLbr]
  · intro ha hb
    show closedH s.store h = some false
    unfold closedH
    rw [hlbr, ← hrange]
    have hlt : ConLecheX86.F2.Prove.F9.Arms.rangeOf ((x.img.us.getD h 0#32).setWidth 64) < satLbr := by
      simp only [satLbr]; omega
    simp only [hlt, ite_true, Option.some.injEq, beq_eq_false_iff_ne, ne_eq]
    omega
  · intro h3
    have hnode : s.store.node? h = some ent.node := by simp [Store.node?, hent]
    have hhdr := hI.wf2.hdr h ent hent
    have hsat : ConLecheX86.F2.Prove.F9.Arms.WholeRead.SatHlb s.store h := by
      cases hn : ent.node with
      | e v =>
        have hnode' : s.store.node? h = some (.e v) := by rw [← hn]; exact hnode
        exact ConLecheX86.F2.Prove.F9.Arms.WholeRead.satHlb_of hI.wf
          (ConLecheX86.Model.Store.WF.decodes_node hI.wf hnode')
      | l v =>
        exfalso
        have hz : ent.hdr.lbr = 0 := by rw [hhdr, hn]; cases v <;> simp [hdrOf]
        rw [hrange.trans hz] at h3
        exact absurd h3 (by decide)
      | ls us =>
        exfalso
        have hz : ent.hdr.lbr = 0 := by rw [hhdr, hn]; simp [hdrOf]
        rw [hrange.trans hz] at h3
        exact absurd h3 (by decide)
      | n v =>
        exfalso
        have hz : ent.hdr.lbr = 0 := by rw [hhdr, hn]; simp [hdrOf]
        rw [hrange.trans hz] at h3
        exact absurd h3 (by decide)
      | s v =>
        exfalso
        have hz : ent.hdr.lbr = 0 := by rw [hhdr, hn]; simp [hdrOf]
        rw [hrange.trans hz] at h3
        exact absurd h3 (by decide)
      | bs v =>
        exfalso
        have hz : ent.hdr.lbr = 0 := by rw [hhdr, hn]; simp [hdrOf]
        rw [hrange.trans hz] at h3
        exact absurd h3 (by decide)
    exact hsat (by rw [hlbr, ← hrange, h3]; simp [satLbr])
  · show s.store.hasFV h = true ↔ _
    rw [hfv]
    have e := hH.fv
    simp only [ConLecheX86.Prove.Store.fld] at e
    rw [← e]
    simp [ConLecheX86.Prove.Store.hdrAt]

theorem ccvFactsM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Prove.F11.CcvFactsR (T := ConLecheX86.F2.Compose.TierM.theTierMR M L)
      (ConLecheX86.F2.Compose.Tier.theColdM3 L2)
      (fun st h => (looseBVarInS st (2 ^ 32 - 1) h 0).getD true) where
  ccv := ccv_tierM M L
  hok := hok_tierM M L
  wkflag := wkflag_tierM M L
  hdr := hdr_tierM M L
  nflag := nflag_tierM M L

noncomputable abbrev theCcvEM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (cap : Nat) :
    CcvI :=
  (ConLecheX86.F2.Compose.TierM.theTierMR M L).toCcvE (ConLecheX86.F2.Compose.Tier.theColdM3 L2) theHlb
    (ccvFactsM M L) cap

theorem lpsNodupW_atM {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro]
    (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ∀ cap, (CcvI.lpsNodupW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "lps_nodup") := by
  intro cap
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F9A2_lps_nodup
  exact ConLecheX86.F2.Prove.F11.LpsTierE.lpsNodupW_of_textE _ _ _ _ cap hk (fun _ => rfl)

theorem ccvEC_atM_of_eight {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro]
    (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {nc : Nat} (hnc : ccvNeed ≤ nc)
    (hF : ∀ cap, (CcvI.envFindW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "env_find"))
    (hLS : ∀ cap, (CcvI.litShapeW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (hND : ∀ cap, (CcvI.lpsNodupW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hH : ∀ cap, (CcvI.hlbW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hA : ∀ cap, (CcvI.allLPW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hR : ∀ cap, (CcvI.resolveWR (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "cv_resolve"))
    (hI : ∀ cap, (CcvI.inferW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "infer"))
    (hE : ∀ cap, (CcvI.ensureSortW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "ensure_sort")) :
    (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) nc).Meets 0
        (Kraken.Labels.label! "check_constant_val") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_G9a1_check_constant_val
  exact ConLecheX86.F2.Compose.F11Edges.Ccv.ccvE_supply
    (ConLecheX86.F2.Compose.TierM.theTierMR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) theHlb
    (ccvFactsM M L) hnc hk hF hLS hND hH hA hR hI hE

/-- **The same with `env_find`, `infer` and `ensure_sort` discharged at the map's tier.** `whnf` and `infer` are
named premises at this tier. -/
theorem ccvEC_atM_three {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro]
    (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {nc : Nat} (hnc : ccvNeed ≤ nc)
    (f_env_find : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.env_find k →
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hwhnf : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.theTierMR M L).V
        (ConLecheX86.F2.Compose.TierM.theTierMR M L).K ConLecheX86.Prove.F7.fuelTop).Meets 0
          (Kraken.Labels.label! "whnf"))
    (hinfer : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.theTierMR M L).V
        (ConLecheX86.F2.Compose.TierM.theTierMR M L).K ConLecheX86.Prove.F7.fuelTop).Meets 0
          (Kraken.Labels.label! "infer"))
    (hLS : ∀ cap, (CcvI.litShapeW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (hND : ∀ cap, (CcvI.lpsNodupW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hH : ∀ cap, (CcvI.hlbW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hA : ∀ cap, (CcvI.allLPW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hR : ∀ cap, (CcvI.resolveWR (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "cv_resolve")) :
    (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) nc).Meets 0
        (Kraken.Labels.label! "check_constant_val") := by
  refine ccvEC_atM_of_eight (ro := ro) M L hnc ?_ hLS hND hH hA hR ?_ ?_
  ·
    intro cap
    obtain ⟨_, h_ef⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_env_find
    exact ConLecheX86.F2.Compose.Bridge.CcvEight158E.envFindWE_of_envFindK
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) theHlb
      (ccvFactsM M L) cap (Nat.le_refl calleeNeed)
      (ConLecheX86.F2.Compose.Bridge.EnvFindKnot.g4EnvFindK_of_envFindC
        (ConLecheX86.F2.Compose.TierM.theTierMR M L)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
        calleeNeed (f_env_find h_ef))
  ·
    intro cap
    exact ConLecheX86.F2.Compose.Bridge.CcvEight158E.inferWE_of_inferC
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) theHlb
      (ccvFactsM M L) cap hinfer
  ·
    intro cap
    exact ConLecheX86.F2.Compose.Bridge.CcvEight158E.ensureSortWE_of_ensureSortC
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) theHlb
      (ccvFactsM M L) cap
      (ConLecheX86.F2.Compose.Closed.PartESort.ensure_sort_closed_c3 (ro := ro)
        (ConLecheX86.F2.Compose.TierM.theTierMR M L).V (ConLecheX86.F2.Compose.TierM.theTierMR M L).K
        ConLecheX86.Prove.F7.fuelTop hwhnf)

theorem ccvEC_atM_four {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro]
    (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {nc : Nat} (hnc : ccvNeed ≤ nc)
    (f_env_find : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.env_find k →
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hwhnf : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.theTierMR M L).V
        (ConLecheX86.F2.Compose.TierM.theTierMR M L).K ConLecheX86.Prove.F7.fuelTop).Meets 0
          (Kraken.Labels.label! "whnf"))
    (hinfer : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.theTierMR M L).V
        (ConLecheX86.F2.Compose.TierM.theTierMR M L).K ConLecheX86.Prove.F7.fuelTop).Meets 0
          (Kraken.Labels.label! "infer"))
    (hread : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in"))
    (hLS : ∀ cap, (CcvI.litShapeW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (hND : ∀ cap, (CcvI.lpsNodupW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "lps_nodup"))
    (hA : ∀ cap, (CcvI.allLPW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hR : ∀ cap, (CcvI.resolveWR (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "cv_resolve")) :
    (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) nc).Meets 0
        (Kraken.Labels.label! "check_constant_val") := by
  refine ccvEC_atM_three (ro := ro) M L hnc f_env_find hwhnf hinfer hLS hND ?_ hA hR
  intro cap
  refine ConLecheX86.F2.Compose.Bridge.CcvHlbWE278.hlbWE_of_readC
    (ConLecheX86.F2.Compose.TierM.theTierMR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) theHlb
    (ccvFactsM M L) cap
    (ConLecheX86.F2.Compose.Bridge.Kept.lbvViewOf _
      (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M L)
      (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptLbvM M L)) ?_ hread
  intro st e b h
  exact congrArg (fun o => Option.getD o true) h

theorem ccvEC_atM_seven {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro]
    (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {nc : Nat} (hnc : ccvNeed ≤ nc)
    (f_env_find : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.env_find k →
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hwhnf : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.theTierMR M L).V
        (ConLecheX86.F2.Compose.TierM.theTierMR M L).K ConLecheX86.Prove.F7.fuelTop).Meets 0
          (Kraken.Labels.label! "whnf"))
    (hinfer : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.theTierMR M L).V
        (ConLecheX86.F2.Compose.TierM.theTierMR M L).K ConLecheX86.Prove.F7.fuelTop).Meets 0
          (Kraken.Labels.label! "infer"))
    (hread : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in"))
    (hnat : ConLecheX86.Hand.Prove.Lpu2.Top.allLPU2.Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    {nd : Nat} (hndle : nd ≤ calleeNeed)
    (hsorry : ∀ (fe : EnvV) (x : KImg (ConLecheX86.F2.Compose.TierM.theTierMR M L).V) (s : RState),
      KRep (ConLecheX86.F2.Compose.TierM.theTierMR M L).V fe x s →
        ConLecheX86.Prove.F9.Uc.SorryLive s.store fe.wk)
    (hcvr : (ConLecheX86.F2.Prove.F9.Resolve.cvResolveDCR
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) nd).Meets 0
        (Kraken.Labels.label! "cv_resolve")) :
    (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) nc).Meets 0
        (Kraken.Labels.label! "check_constant_val") := by
  obtain ⟨_, hls⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F9A2_lit_shape_ok
  obtain ⟨_, hpe⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F9A2_pin_eq
  refine ccvEC_atM_four (ro := ro) M L hnc f_env_find hwhnf hinfer hread
    (ConLecheX86.F2.Compose.Bridge.CcvLitShapeWEM.lit_shape_ok_meetsWEM M L (ConLecheX86.F2.Compose.TierM.theTierMR M L)
      (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) theHlb
      (ccvFactsM M L) (fun _ _ _ => rfl) hls hpe)
    (lpsNodupW_atM (ro := ro) M L) ?_ ?_
  ·
    intro cap
    exact ConLecheX86.F2.Compose.Bridge.CcvAllLpWE191M.allLPW_of_nativeEM M L
      (ConLecheX86.F2.Compose.TierM.theTierMR M L)
      (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) theHlb
      (ccvFactsM M L) cap (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M L)
      (fun _ _ _ => rfl) hnat
  ·
    intro cap
    exact ConLecheX86.F2.Compose.Bridge.CcvResolveWEAt.resolveWE_of_cvResolveDC_at
      (ConLecheX86.F2.Compose.TierM.theTierMR M L) (ConLecheX86.F2.Compose.Tier.theColdM3 L2) theHlb
      (ccvFactsM M L) cap hndle hsorry
      (ConLecheX86.F2.Compose.Closed.HmeqWalkM.hmeqAtM M L) hcvr

/-- **`ccvEC` at `TierM.tierOfM M V` with ALL EIGHT callee facts discharged**: the views form of
`ccvEC_atM_seven`, read at `L := V.WL`. -/
theorem ccvEC_atM_s {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro]
    (M : LMap) (V : ConLecheX86.F2.Compose.Views) {nc : Nat} (hnc : ccvNeed ≤ nc)
    (f_env_find : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.env_find k →
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hwhnf : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
          (Kraken.Labels.label! "whnf"))
    (hinfer : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
          (Kraken.Labels.label! "infer"))
    (hread : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in"))
    (hnat : ConLecheX86.Hand.Prove.Lpu2.Top.allLPU2.Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    {nd : Nat} (hndle : nd ≤ calleeNeed)
    (hsorry : ∀ (fe : EnvV) (x : KImg (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (s : RState),
      KRep (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V fe x s →
        ConLecheX86.Prove.F9.Uc.SorryLive s.store fe.wk)
    (hcvr : (ConLecheX86.F2.Prove.F9.Resolve.cvResolveDCR
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "cv_resolve")) :
    (ConLecheX86.F2.Prove.F11.StreamRecs.EC.ccvEC
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
        (Kraken.Labels.label! "check_constant_val") :=
  ccvEC_atM_seven (ro := ro) M V.WL hnc f_env_find hwhnf hinfer hread hnat hndle hsorry hcvr

end ConLecheX86.F2.Compose.Supply.CcvEM
