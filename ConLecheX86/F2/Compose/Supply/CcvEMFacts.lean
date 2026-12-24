import ConLecheX86Text.Version26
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

theorem lpsNodupW_atM {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro]
    (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ∀ cap, (CcvI.lpsNodupW (theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "lps_nodup") := by
  intro cap
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F9A2_lps_nodup
  exact ConLecheX86.F2.Prove.F11.LpsTierE.lpsNodupW_of_textE _ _ _ _ cap hk (fun _ => rfl)

end ConLecheX86.F2.Compose.Supply.CcvEM
