import ConLecheX86.FlushCone.Cap16.PromoArgsCM
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Flush.Rehash.Test2
import ConLecheX86.F2.Flush.Rehash.Stage2
import ConLecheX86.F2.Flush.FlushWF2
import ConLecheX86.F2.FlushCone.Cap16.ScratchCarry
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.PartPromoArgs

open_if_ns ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.PartPromoArgs
open ConLecheX86.F2.Flush.Promote
open ConLecheX86.F2.Prove.Cap16.Scratch (FootAgree FootAgree.u64 FootAgree.node)

variable [XHost]

/-! ## No node crosses `P` -/

/-- **No node below `P` crosses `P`** (units), from a tiling with pads of `[2, P)` (`TiledTo2`) under `WF2`. -/
theorem no_straddle2 {st : Store} {us : List (BitVec 32)} {P : Nat} (hwf : st.WF2) (hT : TiledTo2 st us P) :
    ∀ (q : Handle) (e : Entry), st.nodes[q]? = some e → q < P → q + e.node.units ≤ P :=
  ConLecheX86.F2.Flush.Rehash.Tiles2.below hwf hT
    (fun q e hq hlt => absurd (hwf.span q e hq).1 (by ((try simp only [Handle] at *); omega)))

/-! ## BeforeRehash -/

/-- **What the flush held before step 1** (`BeforeRehash2`), from the uncut images, the tiling at `P` and the two
tier words. -/
theorem before_rehash {V : Tables2} (x : PromoArgs2 V) (himgs : GenImgsOK2 x.st x.img0 x.g0)
    (hstc : x.stc = cutTo x.st x.P) (hT : TiledTo2 x.st x.img0.us x.P) (hP1 : 1 ≤ x.P) (htier : x.P ≤ x.sb)
    (hsb : x.sb ≤ 2 ^ 32) (htop : x.P ≤ x.img0.top) : BeforeRehash2 x where
  imgs := himgs
  cut := by
    rw [hstc]
    have hPt : x.P ≤ x.st.top := by rw [← himgs.1.top]; exact htop
    exact ConLecheX86.F2.Flush.Rehash.cutAt_cutTo2 himgs.1.wf2 (no_straddle2 himgs.1.wf2 hT) hPt hP1
  tiled := hT
  tier := htier
  top := htop
  sb_lt := hsb
  sb_pos := by ((try simp only [Handle] at *); omega)

/-! ## The zone store -/

/-- **The zone store is well formed** (`WF2`). -/
theorem zone_wf {st : Store} {us : List (BitVec 32)} {P pl : Nat} (hwf : st.WF2) (hT : TiledTo2 st us P)
    (hP2 : 2 ≤ P) (hPpl : P ≤ pl) (hpl : pl ≤ st.cap) : ({ cutTo st P with cap := pl } : Store).WF2 := by
  rw [zone_eq]
  exact ConLecheX86.Model.Store.restrict_lt_WF2 hwf (no_straddle2 hwf hT) (Nat.le_refl P) hP2 hPpl
    (Nat.le_trans hpl hwf.cap_le)

/-- A unit below the cut is the same in the prefix. -/
theorem getD_take32 {us : List (BitVec 32)} {n j : Nat} (hj : j < n) : (us.take n).getD j 0 = us.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, if_true]

/-- A node of the cut store is a node of the store below `P`. -/
theorem cut_nodes_some {st : Store} {P : Nat} {h : Handle} {ent : Entry} (he : (cutTo st P).nodes[h]? = some ent) :
    h < P ∧ st.nodes[h]? = some ent := by
  by_cases hh : h < P
  · exact ⟨hh, by rw [← cut_nodes hh]; exact he⟩
  · exfalso
    unfold cutTo at he
    rw [ConLecheX86.Link.restrict_nodes] at he
    simp [hh] at he

/-- **The zone prefix agrees on every node's footprint** of the cut store, when no node crosses `P ≤ pl`. -/
theorem foot_take {st : Store} {us : List (BitVec 32)} {P pl : Nat}
    (hb : ∀ (q : Handle) (e : Entry), st.nodes[q]? = some e → q < P → q + e.node.units ≤ P) (hPpl : P ≤ pl) :
    FootAgree (cutTo st P) us (us.take pl) := by
  intro h ent hent j h1 h2
  obtain ⟨hh, hs⟩ := cut_nodes_some hent
  have := hb h ent hs hh
  exact getD_take32 (by ((try simp only [Handle] at *); omega))

/-- **The arena of the zone image**: the first `pl` units of step 1's arena stand for the zone store. -/
theorem zone_arena {st : Store} {P pl : Nat} {us : List (BitVec 32)} (hwf : st.WF)
    (hb : ∀ (q : Handle) (e : Entry), st.nodes[q]? = some e → q < P → q + e.node.units ≤ P)
    (hP2 : 2 ≤ P) (hPpl : P ≤ pl) (hpl : pl ≤ st.cap) (har : ArenaOK2 (cutTo st P) us) :
    ArenaOK2 ({ cutTo st P with cap := pl } : Store) (us.take pl) := by
  have hlen : us.length = st.cap := har.len
  have hag := foot_take (us := us) hb hPpl
  refine ⟨?_, ?_, ?_, fun h ent hent => ?_, fun h ent hent => ?_⟩
  · show (us.take pl).length = pl
    rw [List.length_take, hlen]
    exact Nat.min_eq_left hpl
  · rw [getD_take32 (by ((try simp only [Handle] at *); omega))]; exact har.unit0
  · rw [getD_take32 (by ((try simp only [Handle] at *); omega))]; exact har.unit1
  · have hent' : (cutTo st P).nodes[h]? = some ent := hent
    obtain ⟨hh, hf⟩ := har.node h ent hent'
    have hu := Node.units_pos ent.node
    refine ⟨?_, ConLecheX86.F2.Prove.Env.fieldsOK_inside
      (fun m hm1 hm2 => hag h ent hent' m (Nat.le_of_lt hm1) hm2) hf⟩
    have e : hdrAt (us.take pl) h = hdrAt us h := by
      unfold hdrAt; rw [hag h ent hent' h (Nat.le_refl _) (by ((try simp only [Handle] at *); omega))]
    rw [e]
    exact hh
  ·
    have hent' : (cutTo st P).nodes[h]? = some ent := hent
    obtain ⟨hh, hs⟩ := cut_nodes_some hent'
    refine FvrW.congr (top5_of_getD (getD_take32 (by ((try simp only [Handle] at *); omega))))
      ((fvrKids_of_node hwf hs).mono fun c hc => top5_of_getD (getD_take32 (by
        have := hc.1; ((try simp only [Handle] at *); omega)))) (har.fvr h ent hent')

/-- **The payload of the zone image.** -/
theorem zone_payload {st : Store} {P pl : Nat} {us : List (BitVec 32)}
    (hb : ∀ (q : Handle) (e : Entry), st.nodes[q]? = some e → q < P → q + e.node.units ≤ P) (hPpl : P ≤ pl)
    (hp : PayloadOK2 (cutTo st P) us) :
    PayloadOK2 ({ cutTo st P with cap := pl } : Store) (us.take pl) := by
  have hp' : PayloadOK2 ({ cutTo st P with cap := pl } : Store) us := ⟨hp.fixW2, hp.key2, hp.bigLink2, hp.natBit2⟩
  exact ConLecheX86.F2.Prove.Cap16.Scratch.PayloadOK.of_foot hp' (foot_take (us := us) hb hPpl)

/-- **Behind the persistent nodes, in the zone**: what stood there at the entry stands there still, or the scan has cleared
it, and the last node of three units has the three units behind it in the zone (`TiledW.pt_room`). -/
theorem zone_behind {st : Store} {P pl sb : Nat} {us0 us : List (BitVec 32)} (hP : P ≤ st.top) (hPpl : P ≤ pl)
    (hpl : pl ≤ st.cap) (hb : BehindOK st us0) (har : ArenaOK2 (cutTo st P) us)
    (hlow : ∀ j, j < P → ConLecheX86.Prove.Cap16.HalfCut sb (us0.getD j 0).toNat (us.getD j 0).toNat)
    (hrm : RoomAt st P pl) : BehindOK ({ cutTo st P with cap := pl } : Store) (us.take pl) := by
  have hlen : us.length = st.cap := har.len
  refine hb.cut hP rfl (fun g hg => cut_node? hg) (fun g v hv => (cut_node?_some hv).1) ?_ (fun j hj => ?_)
  · rw [List.length_take, hlen, Nat.min_eq_left hpl]
    exact hrm
  · rw [getD_take32 (Nat.lt_of_lt_of_le hj hPpl)]
    rcases hlow j hj with h | ⟨h, -⟩
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)

/-- **The zone image stands for the zone store.** -/
theorem zone_imgok {st : Store} {P pl : Nat} {img0 img : StoreImg2} {g0 g : GenImg} (hwf : st.WF2)
    (hT : TiledTo2 st img0.us P) (hP2 : 2 ≤ P) (hPpl : P ≤ pl) (hpl : pl ≤ st.cap)
    (htab : ConLecheX86.F2.Flush.Rehash.TablesCut2 (cutTo st P) img0 img g0 g)
    (har : ArenaOK2 (cutTo st P) img.us) (hP : P ≤ st.top) (hb : BehindOK st img0.us) {sb : Nat}
    (hlow : ∀ j, j < P → ConLecheX86.Prove.Cap16.HalfCut sb (img0.us.getD j 0).toNat (img.us.getD j 0).toNat)
    (hrm : RoomAt st P pl) (hfl : img.fl ≤ P) (htie : ∀ h v, (cutTo st P).node? h = some v → h < img.fl → img.old.node? h = some v) :
    StoreImgOK2 ({ cutTo st P with cap := pl } : Store) { img with us := img.us.take pl, top := P, limit := pl } where
  wf2 := zone_wf hwf hT hP2 hPpl hpl
  arena := zone_arena hwf.toWF (no_straddle2 hwf hT) hP2 hPpl hpl har
  top := rfl
  limit := rfl
  tapp := htab.tapp.congr (fun _ => rfl)
  tlam := htab.tlam.congr (fun _ => rfl)
  tpi := htab.tpi.congr (fun _ => rfl)
  behind := zone_behind hP hPpl hpl hb har hlow hrm
  floor := hfl
  tie := htie

/-- A 64-bit read at or above `P` is the entry's. -/
theorem u64At_high {us0 us : List (BitVec 32)} {P j : Nat} (hhigh : ∀ j, P ≤ j → us.getD j 0 = us0.getD j 0)
    (hj : P ≤ j) : u64At us j = u64At us0 j := by
  unfold u64At; rw [hhigh j hj, hhigh (j + 1) (by ((try simp only [Handle] at *); omega))]

/-- **Step 1's arena units stand for the uncut store.** -/
theorem arena_uncut {st : Store} {P : Nat} {us0 us : List (BitVec 32)} (hwf : st.WF2) (har0 : ArenaOK2 st us0)
    (hlen : us.length = us0.length) (hhigh : ∀ j, P ≤ j → us.getD j 0 = us0.getD j 0)
    (har : ArenaOK2 (cutTo st P) us) : ArenaOK2 st us := by
  have hagree := top5_agree_below hwf.toWF (us := us0) (us' := us) (P := P)
    (fun g e hg _ => har0.fvr g e hg) (fun g e hg hgP => har.fvr g e (by rw [cut_nodes hgP]; exact hg))
  refine ⟨hlen.trans har0.len, har.unit0, har.unit1, fun h ent hent => ?_, fun h ent hent => ?_⟩
  by_cases hh : h < P
  · have hent' : (cutTo st P).nodes[h]? = some ent := by rw [cut_nodes hh]; exact hent
    obtain ⟨hd, hf⟩ := har.node h ent hent'
    rw [cut_resBit hh] at hd
    exact ⟨hd, hf⟩
  · have hP : P ≤ h := Nat.le_of_not_lt hh
    obtain ⟨hd, hf⟩ := har0.node h ent hent
    refine ⟨?_, ConLecheX86.F2.Prove.Env.fieldsOK_inside
      (fun m h1 _ => hhigh m (by ((try simp only [Handle] at *); omega))) hf⟩
    have e : hdrAt us h = hdrAt us0 h := by unfold hdrAt; rw [hhigh h hP]
    rw [e]
    exact hd
  by_cases hh : h < P
  · exact har.fvr h ent (by rw [cut_nodes hh]; exact hent)
  · have hP : P ≤ h := Nat.le_of_not_lt hh
    refine FvrW.congr (by unfold hdrAt; rw [hhigh h hP]) ((fvrKids_of_node hwf.toWF hent).mono fun c hc => ?_)
      (har0.fvr h ent hent)
    by_cases hcP : c < P
    · exact hagree c hcP hc.2
    · exact top5_of_getD (hhigh c (Nat.le_of_not_lt hcP))

/-- **Step 1's payload units stand for the uncut store.** -/
theorem payload_uncut {st : Store} {P : Nat} {us0 us : List (BitVec 32)} (hp0 : PayloadOK2 st us0)
    (hhigh : ∀ j, P ≤ j → us.getD j 0 = us0.getD j 0) (hp : PayloadOK2 (cutTo st P) us) :
    PayloadOK2 st us := by
  refine ⟨fun h v hv hf => ?_, fun h v hv hg => ?_, fun h n hv hn => ?_, fun h v hv => ?_⟩
  · by_cases hh : h < P
    · exact hp.fixW2 h v (by rw [cut_node? hh]; exact hv) hf
    · have hP := Nat.le_of_not_lt hh
      obtain ⟨h1, h3⟩ := hp0.fixW2 h v hv hf
      exact ⟨by rw [u64At_high hhigh (by ((try simp only [Handle] at *); omega))]; exact h1,
        fun hk => by rw [u64At_high hhigh (by ((try simp only [Handle] at *); omega))]; exact h3 hk⟩
  · by_cases hh : h < P
    · exact hp.key2 h v (by rw [cut_node? hh]; exact hv) hg
    · have hP := Nat.le_of_not_lt hh
      intro j hj
      rw [u64At_high hhigh (by ((try simp only [Handle] at *); omega))]
      exact hp0.key2 h v hv hg j hj
  · by_cases hh : h < P
    · exact hp.bigLink2 h n (by rw [cut_node? hh]; exact hv) hn
    · have hP := Nat.le_of_not_lt hh
      obtain ⟨h1, h3⟩ := hp0.bigLink2 h n hv hn
      exact ⟨by rw [u64At_high hhigh (by ((try simp only [Handle] at *); omega))]; exact h1,
        by rw [u64At_high hhigh (by ((try simp only [Handle] at *); omega))]; exact h3⟩
  · by_cases hh : h < P
    · exact hp.natBit2 h v (by rw [cut_node? hh]; exact hv)
    · have hP := Nat.le_of_not_lt hh
      have e : hdrAt us h = hdrAt us0 h := by unfold hdrAt; rw [hhigh h hP]
      rw [e]
      exact hp0.natBit2 h v hv

open ConLecheX86.Prove.Env (EnvImg)
open ConLecheX86.F2.Prove.Env (EnvRep nw)

/-- **A name node's declaration word is kept by step 1**, below `P` by `ArenaCut2.decl`, at or above by `.high`. -/
theorem nw_keep {st : Store} {P : Nat} {us0 us : List (BitVec 32)}
    (hdecl : ∀ (h : Handle) (nm : NodeN), (cutTo st P).node? h = some (.n nm) →
      u64At us (h + 4) = u64At us0 (h + 4))
    (hhigh : ∀ j, P ≤ j → us.getD j 0 = us0.getD j 0) :
    ∀ (h : Handle) (v : NodeN), st.node? h = some (.n v) → nw us h = nw us0 h := by
  intro h v hv
  unfold nw
  by_cases hh : h < P
  · rw [hdecl h v (by rw [cut_node? hh]; exact hv)]
  · rw [u64At_high hhigh (by ((try simp only [Handle] at *); omega))]

/-- **`EnvRep` moves to an image whose name declaration words agree.** -/
theorem envRep_of_nw {st : Store} {V : EnvV} {img img' : StoreImg2} {e : EnvImg} (hr : EnvRep st V img e)
    (hnw : ∀ (h : Handle) (v : NodeN), st.node? h = some (.n v) → nw img'.us h = nw img.us h) :
    EnvRep st V img' e :=
  { hr with
    word := fun h v hv => by rw [hnw h v hv]; exact hr.word h v hv
    own := fun k c o hc ho => by
      obtain ⟨v, hv⟩ := hr.decl_name c.cv.name (by rw [hr.own_decl k c hc]; omega)
      rw [hnw _ v hv]; exact hr.own k c o hc ho
    fresh := fun j hj => by
      obtain ⟨h1, h2, v, hv⟩ := hr.fresh j hj
      exact ⟨h1, by rw [hnw _ v hv]; exact h2, v, hv⟩ }

theorem envRep_cut {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {P pl : Nat}
    (hr : EnvRep st V img e)
    (hb : ∀ (q : Handle) (en : Entry), st.nodes[q]? = some en → q < P → q + en.node.units ≤ P)
    (hPpl : P ≤ pl) (hn : e.n = 0)
    (hname : ∀ (k : Nat) (c : CInfoH), V.base.consts[k]? = some c → c.cv.name < P) :
    EnvRep (cutTo st P) V { img with us := img.us.take pl, top := P, limit := pl } e := by
  have cnw : ∀ (h : Handle) (v : NodeN), (cutTo st P).node? h = some (.n v) →
      nw (img.us.take pl) h = nw img.us h := by
    intro h v hv
    have hv' : ((cutTo st P).nodes[h]?).map Entry.node = some (.n v) := hv
    rw [Option.map_eq_some_iff] at hv'
    obtain ⟨ent, hent, hnode⟩ := hv'
    obtain ⟨hh, hs⟩ := cut_nodes_some hent
    have hsp := hb h ent hs hh
    have h3 := three_le_words_n v
    have hu : ent.node.units = 2 * (Node.n v).words := by rw [hnode]; rfl
    unfold nw u64At
    rw [getD_take32 (by ((try simp only [Handle] at *); omega)), getD_take32 (by ((try simp only [Handle] at *); omega))]
  exact
  { hr with
    word := fun h v hv => by
      obtain ⟨hh, hv'⟩ := cut_node?_some hv
      show ((cutTo st P).declOf h = 0 ↔ nw (img.us.take pl) h = 0) ∧
        ∀ k : Nat, (cutTo st P).declOf h = k + 1 → e.off[k]? = some (nw (img.us.take pl) h)
      rw [cut_declOf hh, cnw h v hv]
      exact hr.word h v hv'
    decl_name := fun h hd => by
      by_cases hh : h < P
      · rw [cut_declOf hh] at hd
        obtain ⟨v, hv⟩ := hr.decl_name h hd
        exact ⟨v, by rw [cut_node? hh]; exact hv⟩
      · exact absurd (cut_declOf_ge hh) hd
    own_decl := fun k c hc => by rw [cut_declOf (hname k c hc)]; exact hr.own_decl k c hc
    name := fun h v k c hv hd hc => by
      obtain ⟨hh, hv'⟩ := cut_node?_some hv
      rw [cut_declOf hh] at hd
      exact hr.name h v k c hv' hd hc
    own := fun k c o hc ho => by
      have hlt := hname k c hc
      obtain ⟨v, hv⟩ := hr.decl_name c.cv.name (by rw [hr.own_decl k c hc]; omega)
      have hvc : (cutTo st P).node? c.cv.name = some (.n v) := by rw [cut_node? hlt]; exact hv
      show nw (img.us.take pl) c.cv.name = o
      rw [cnw _ v hvc]; exact hr.own k c o hc ho
    fresh := fun j hj => by rw [hn] at hj; exact absurd hj (Nat.not_lt_zero _) }

/-! ## The names' declaration words at the zone store -/

theorem zone_declWord {st : Store} {P pl : Nat} {V : EnvV} {img : StoreImg2} {e : EnvImg}
    (hr : EnvRep (cutTo st P) V { img with us := img.us.take pl, top := P, limit := pl } e) :
    DeclWordOK2 ({ cutTo st P with cap := pl } : Store) (img.us.take pl) := by
  intro h hd
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hd
  have hv : ∃ v, ({ cutTo st P with cap := pl } : Store).node? h = some (.n v) := by
    rw [Store.decodeN] at hN
    cases hv : ({ cutTo st P with cap := pl } : Store).node? h with
    | none => simp [Store.viewN?, hv] at hN
    | some nd =>
      cases nd with
      | n v => exact ⟨v, rfl⟩
      | _ => simp [Store.viewN?, hv] at hN
  obtain ⟨v, hv⟩ := hv
  have hw := (hr.word h v hv).1
  have e1 : (u64At (img.us.take pl) (h + 4)).toNat % 2 ^ 32 = nw (img.us.take pl) h := by
    simp [nw, fld]
  rw [e1]
  exact hw.symm

end ConLecheX86.F2.Prove.Cap16.PartPromoArgs
