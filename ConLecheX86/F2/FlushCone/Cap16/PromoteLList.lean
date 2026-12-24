import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTable2
import ConLecheX86.FlushCone.Cap16.PartSrcBelow
import ConLecheX86.F2.FlushCone.Cap16.ScratchCarry
import ConLecheX86.M1.LinkIntern
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.RepairResOK
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Roots.FlushCone.Cap16.PromoteLList
import ConLecheX86.F2.Flush.Interns2
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Model2.RepairC2Back

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Cap16.LList120
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.LList120

open_if_ns ConLecheX86.F2.Prove.Cap16

/-- The one-directional agreement survives a store extension. -/
theorem srcAgree_ext' {src st st' : Store} {sb : Nat} (hsa : SrcAgree src st sb) (hx : Store.Ext st st') :
    SrcAgree src st' sb :=
  ⟨fun h ent hh he => hx.nodes h ent (hsa.1 h ent hh he), hx.ctx.trans hsa.2⟩

/-! ## One word, and a run of words -/

/-- A word left below the scratch base, or promoted: the store only grows. -/
theorem PromotedW.ext {src st st' : Store} {sb h h' : Handle} (hw : PromotedW src st st' sb h h') :
    Store.Ext st st' := by
  rcases Nat.lt_or_ge h sb with hl | hg
  · rw [(hw.1 hl).2]; exact Store.Ext.refl _
  · exact (hw.2 hg).ext

/-- The form's `KeepsBelow st st' sb` reads below `st.top` (no new node below the makers' old top). -/
theorem KeepsBelow.refl' (st : Store) (sb : Nat) : KeepsBelow st st sb := fun _ _ _ => rfl

theorem KeepsBelow.trans' {st st1 st2 : Store} {sb : Nat} (h01 : KeepsBelow st st1 sb)
    (h12 : KeepsBelow st1 st2 sb) (hx : st.top ≤ st1.top) : KeepsBelow st st2 sb :=
  fun k hk1 hk2 => by rw [h12 k hk1 (Nat.lt_of_lt_of_le hk2 hx), h01 k hk1 hk2]

/-- A word's step adds no node below the old top. -/
theorem PromotedW.keeps {src st st' : Store} {sb h h' : Handle} (hw : PromotedW src st st' sb h h') :
    KeepsBelow st st' sb := by
  rcases Nat.lt_or_ge h sb with hl | hg
  · rw [(hw.1 hl).2]; exact KeepsBelow.refl' _ _
  · exact (hw.2 hg).keeps

/-- A word's step: the new word reads, as a level, what the old one read in the READ store. Below the scratch
base the word is left and the read store's entries are the makers' (`SrcAgree`); at or above it the
promotion's `agree`. -/
theorem PromotedW.decodeL {src st st' : Store} {sb h h' : Handle} (hsa : SrcAgree src st sb)
    (hw : PromotedW src st st' sb h h') {l : Level} (hd : src.decodeL h = some l) :
    st'.decodeL h' = some l := by
  rcases Nat.lt_or_ge h sb with hl | hg
  · obtain ⟨rfl, rfl⟩ := hw.1 hl; exact SrcBelow.decodeL_below hsa hl hd
  · rw [(hw.2 hg).agree.2.1]; exact hd

/-- **One more word at the right end**: the loop's step. -/
theorem PromotedList.snoc {sb : Nat} {src st st1 st2 : Store} {hs hs' : List Handle} {h h' : Handle}
    (hl : PromotedList sb src st st1 hs hs') (hw : PromotedW src st1 st2 sb h h') :
    PromotedList sb src st st2 (hs ++ [h]) (hs' ++ [h']) := by
  revert hw
  induction hl with
  | nil => intro hw; exact PromotedList.cons hw PromotedList.nil
  | cons h1 _ ih => intro hw; exact PromotedList.cons h1 (ih hw)

/-- A run's walk keeps the store growing. -/
theorem PromotedList.ext {sb : Nat} {src st st' : Store} {hs hs' : List Handle}
    (hl : PromotedList sb src st st' hs hs') : Store.Ext st st' := by
  induction hl with
  | nil => exact Store.Ext.refl _
  | cons hw _ ih => exact (PromotedW.ext hw).trans ih

/-- A run's walk adds no node below the old top. -/
theorem PromotedList.keeps {sb : Nat} {src st st' : Store} {hs hs' : List Handle}
    (hl : PromotedList sb src st st' hs hs') : KeepsBelow st st' sb := by
  induction hl with
  | nil => exact KeepsBelow.refl' _ _
  | cons hw _ ih => exact KeepsBelow.trans' (PromotedW.keeps hw) ih (PromotedW.ext hw).top

/-- **A run of level handles, promoted left to right**: the new run reads, as a list of levels in the store
the walk left, what the old run read in the READ store. -/
theorem PromotedList.levels {sb : Nat} {src st st' : Store} {us us' : List Handle}
    (hl : PromotedList sb src st st' us us') :
    SrcAgree src st sb → ∀ {lus : List Level}, src.decodeLList us = some lus → st'.decodeLList us' = some lus := by
  induction hl with
  | nil => intro _ lus hd; exact hd
  | cons hw hrest ih =>
    intro hsa lus hd
    unfold Store.decodeLList at hd
    obtain ⟨l, ls, hl1, hls, rfl⟩ := opt2_eq_some.1 hd
    have hx1 := PromotedW.ext hw
    have hd2 := ih (srcAgree_ext' hsa hx1) hls
    have hl1' := PromotedW.decodeL hsa hw hl1
    unfold Store.decodeLList
    exact opt2_eq_some.2 ⟨l, ls, decodeL_ext (PromotedList.ext hrest) hl1', hd2, rfl⟩

/-! ## The elements of a level-list node -/

/-- **The elements of a level-list node of a well-formed store**: each is below the node, live, and reads
as a level; together they read as the node's list. -/
theorem ls_elems {st : Store} {h : Handle} {us : List Handle} (hwf : st.WF2)
    (hv : st.viewLs? h = some us) :
    ∃ lus, st.decodeLs h = some lus ∧ st.decodeLList us = some lus ∧
      ∀ u ∈ us, u < h ∧ u < st.top ∧ (st.node? u).isSome := by
  have hn : st.node? h = some (.ls us) := node?_of_viewLs hv
  have hD : (st.decodeLs h).isSome = true := hwf.toWF.decodes_node hn
  obtain ⟨lus, hlus⟩ := Option.isSome_iff_exists.mp hD
  obtain ⟨us0, hv0, hlt, hdl⟩ := decodeLs_inv hlus
  rw [hv] at hv0
  cases hv0
  refine ⟨lus, hlus, hdl, fun u hu => ⟨hlt u hu, ?_⟩⟩
  have hk : (st.decodeLList us).isSome = true := by rw [hdl]; rfl
  rw [decodeLList_isSome, List.all_eq_true] at hk
  have hnu := isSome_nodes_of_decodeL (hk u hu)
  obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp hnu
  refine ⟨hwf.toWF.lt_top he, ?_⟩
  simp [Store.node?, he]

/-- The other readings of a level-list node are `none`. -/
theorem ls_other_none {st : Store} {h : Handle} {us : List Handle} (hn : st.node? h = some (.ls us)) :
    st.decodeE h = none ∧ st.decodeL h = none ∧ st.decodeN h = none ∧ st.decodeS h = none ∧
      st.decodeB h = none := by
  have hE : st.viewE? h = none := by simp only [Store.viewE?, hn]
  have hL : st.viewL? h = none := by simp only [Store.viewL?, hn]
  have hN : st.viewN? h = none := by simp only [Store.viewN?, hn]
  have hS : st.viewS? h = none := by simp only [Store.viewS?, hn]
  have hB : st.viewB? h = none := by simp only [Store.viewB?, hn]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · (rw [Store.decodeE.eq_def, hE]) <;> rfl
  · (rw [Store.decodeL.eq_def, hL]) <;> rfl
  · (rw [Store.decodeN.eq_def, hN]) <;> rfl
  · unfold Store.decodeS; exact hS
  · unfold Store.decodeB; exact hB

/-! ## The arm, on the model -/

/-- **The level-list arm is a promotion.** The node at `h` of the READ store `src` (at or above the scratch
base) is `.ls us`; the elements are promoted left to right into `us'`, from the makers' store `st` to `stn`;
`st_mk_llist` interns `.ls us'` in `stn` and returns `h'` in `st'`. Then `h'` is a promotion of `h` out of `src`,
from `st` to `st'`. -/
theorem llist_promoted {sb : Nat} {src st stn st' : Store} {h h' : Handle} {us us' : List Handle}
    (hswf : src.WF2) (hwf : st.WF2) (hsa : SrcAgree src st sb) (hv : src.viewLs? h = some us)
    (hl : PromotedList sb src st stn us us') (hi : stn.internLsC2 us' = some (h', st')) :
    Promoted src st st' sb h h' := by
  have hn : src.node? h = some (.ls us) := node?_of_viewLs hv
  obtain ⟨lus, hlus, hdl, -⟩ := ls_elems hswf hv
  have hwfn := PromotedList.wf hl hwf
  have hxn := PromotedList.ext hl
  have hkn := PromotedList.keeps hl
  have hdn := PromotedList.levels hl hsa hdl
  have hk : stn.KidsOK (.ls us') := by
    have h0 := decodeLList_isSome stn us'
    rw [hdn] at h0
    exact List.all_eq_true.mp h0.symm
  obtain ⟨hwf', hx', hN', -⟩ := Store.internC2_spec_WF2 (v := .ls us') hwfn hk hi
  have hv' : st'.viewLs? h' = some us' := viewLs_of_node hN'
  have hdl' : st'.decodeLs h' = some lus := by
    rw [decodeLs_view_lt hv' (hwf'.toWF.kids_lt hN')]
    exact decodeLList_ext hx' hdn
  have hkeep' : KeepsBelow stn st' sb := by
    intro k _ hk2
    have hne : ¬ placeU stn.top (.ls us') = k := by
      intro he
      have h1 : stn.top ≤ k := he ▸ top_le_place stn.top (.ls us')
      exact Nat.not_le.mpr hk2 h1
    rcases Store.internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
    · rfl
    · rfl
    · rw [addNode2_nodes, if_neg hne]
  have hlive' : h' < st'.top := by
    have hN2 := hN'
    simp only [Store.node?, Option.map_eq_some_iff] at hN2
    obtain ⟨ent, he, -⟩ := hN2
    exact hwf'.toWF.lt_top he
  obtain ⟨e1, l12, n1, s1, b1⟩ := ls_other_none hn
  obtain ⟨e2, l2, n2, s2, b2⟩ := ls_other_none hN'
  exact { wf := hwf', ext := hxn.trans hx', keeps := KeepsBelow.trans' hkn hkeep' hxn.top,
          packed := (PromotedList.packed hl).trans (fun hp => Store.TiledS2.of_internC2_below (Store.WF2.nodesBelow2 hwfn) hi hp),
          grows := (PromotedList.grows hl).trans (ConLecheX86.Link.Kept.intern_growsC2 hwfn.toWF hk hi), live := hlive',
          agree := ⟨by rw [e1, e2], by rw [l12, l2], by rw [hlus, hdl'], by rw [n1, n2],
            by rw [s1, s2], by rw [b1, b2]⟩ }

/-! ## The name word, the declaration table, and the scratch tier's cells -/

section Tier

open X86WP X86WP.Heap SepProp ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

variable [XHost]

theorem nw_keep {g1 : Store} {img1 img2 : StoreImg2} (hok : StoreImgOK2 g1 img1) (hgrow : Grow2 img1 img2)
    {h : Nat} {v : NodeN} (hn : g1.node? h = some (.n v)) :
    F2.Prove.Env.nw img2.us h = F2.Prove.Env.nw img1.us h :=
  ConLecheX86.F2.Prove.Env.nw_grow hok hgrow hn

/-- **The name-word clause composes**: a name node of the later store that the first store lacked was made
by one of the two steps, and a name node the middle store already had keeps its word. -/
theorem nw_chain {x0 g1 g2 : Store} {img1 img2 : StoreImg2} (hok1 : StoreImgOK2 g1 img1)
    (hext : Store.Ext g1 g2) (hgrow : Grow2 img1 img2)
    (h1 : ∀ (h : Handle) (v : NodeN), g1.node? h = some (.n v) → x0.node? h = none →
      F2.Prove.Env.nw img1.us h = 0)
    (h2 : ∀ (h : Handle) (v : NodeN), g2.node? h = some (.n v) → g1.node? h = none →
      F2.Prove.Env.nw img2.us h = 0) :
    ∀ (h : Handle) (v : NodeN), g2.node? h = some (.n v) → x0.node? h = none →
      F2.Prove.Env.nw img2.us h = 0 := by
  intro h v hn hx
  cases hg : g1.node? h with
  | none => exact h2 h v hn hg
  | some w =>
    have hw := hext.node? hg
    rw [hn] at hw
    cases hw
    rw [nw_keep hok1 hgrow hg]
    exact h1 h v hg hx

theorem join_scr (B : BitVec 64) (us sus : List (BitVec 32)) (lim : Nat) (hl : lim = us.length)
    (X A1 A2 A3 A4 A5 : SepProp) :
    ((X86WP.Heap.pointsToWords32 B us) ∗ X) ∗
        (A1 ∗ (A2 ∗ (A3 ∗ (A4 ∗ (A5 ∗ ConLecheX86.F2.Flush.Promote.ScratchCells2 B lim sus))))) =
      ((X86WP.Heap.pointsToWords32 B (us ++ sus)) ∗ X) ∗ (A1 ∗ (A2 ∗ (A3 ∗ (A4 ∗ A5)))) := by
  unfold ConLecheX86.F2.Flush.Promote.ScratchCells2
  rw [X86WP.Heap.WordList.words32_append, hl]
  ac_rfl

end Tier

end ConLecheX86.F2.Prove.Cap16.LList120
