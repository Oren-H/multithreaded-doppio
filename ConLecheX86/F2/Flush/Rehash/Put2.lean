import ConLecheX86.F2.Flush.Rehash.Hot2
import ConLecheX86.FlushCone.Prove.Cap16.RehashStep
import ConLecheX86.F2.Store.FvrFacts2

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

/-- A put leaves the ranges of the first homes. -/
theorem hput_near (t : HotImg) (i h : Nat) : (t.put i h).near = t.near := rfl

theorem gput_flg (t : GenImg) (i : Nat) (w : BitVec 64) : (t.put i w).flg = t.flg := rfl

/-- **The cut store is well formed** (M1's `WF`), from `below` of the invariant. -/
theorem cutTo_wf2 {st : Store} {i : Nat} (hwf : st.WF2)
    (hb : ∀ (q : Handle) (e : Entry), st.nodes[q]? = some e → q < i → q + e.node.units ≤ i)
    (hi : i ≤ st.cap) (h1 : 1 ≤ i) : (cutTo st i).WF :=
  (ConLecheX86.Link.restrict_lt_cut hwf.toWF
    (fun q e he hq => Nat.le_trans (Nat.add_le_add_left (Node.words_le_units e.node) q) (hb q e he hq))
    (Nat.le_refl i) h1 hi hwf.cap_le).1

/-- The two cuts of a step agree away from the walk's handle (units). -/
theorem cutTo_step_nodes2 {st : Store} {i sz : Nat} {ent : Entry} (hwf : st.WF2)
    (hP : st.nodes[i]? = some ent) (hsz : ent.node.units = sz) (q : Nat) (hne : q ≠ i) :
    (cutTo st (i + sz)).nodes[q]? = (cutTo st i).nodes[q]? := by
  by_cases h1 : q < i
  · have h2 : q < i + sz := by omega
    simp [cutTo, ConLecheX86.Link.restrict_nodes, h1, h2]
  · by_cases h2 : q < i + sz
    · have hq : st.nodes[q]? = none := by
        rcases hn : st.nodes[q]? with _ | e
        · rfl
        · exfalso
          have hiq : i < q := by omega
          have hap : i + ent.node.units ≤ q := hwf.apart i ent q e hP hn hiq
          omega
      simp [cutTo, ConLecheX86.Link.restrict_nodes, h1, h2, hq]
    · simp [cutTo, ConLecheX86.Link.restrict_nodes, h1, h2]

theorem cutTo_step_node?2 {st : Store} {i sz : Nat} {ent : Entry} (hwf : st.WF2)
    (hP : st.nodes[i]? = some ent) (hsz : ent.node.units = sz) (q : Nat) (hne : q ≠ i) :
    (cutTo st (i + sz)).node? q = (cutTo st i).node? q := by
  unfold ConLecheX86.Model.Store.node?
  rw [cutTo_step_nodes2 hwf hP hsz q hne]

theorem ScanInv2.step_tabled {st : Store} {sb i ia sz : Nat} {ent : Entry}
    {img0 img img' : StoreImg2} {g0 g g' : GenImg}
    (hs : ScanInv2 st sb i ia img0 img g0 g) (hwf : st.WF2) (hA : ArenaOK2 st img0.us)
    (hP : st.nodes[i]? = some ent) (hsz : ent.node.units = sz) (hia : ia = i + sz)
    (hus : img'.us = img.us) (htop' : img'.top = img.top) (hlim' : img'.limit = img.limit)
    (htapp : ConLecheX86.Hand.Prove.Store.HotSeq.HotOKs keyApp
      (ConLecheX86.Hand.Prove.Store.HotNear.BehindEx placeApp) (cutTo st (i + sz)) img'.tapp)
    (htlam : ConLecheX86.Hand.Prove.Store.HotWay.HotOKw .bin keyLam (ConLecheX86.Hand.Prove.Store.HotNear.BehindEx placeApp) (cutTo st (i + sz)) img'.tlam)
    (htpi : ConLecheX86.Hand.Prove.Store.HotWay.HotOKw .bin keyPi (ConLecheX86.Hand.Prove.Store.HotNear.BehindEx placeApp) (cutTo st (i + sz)) img'.tpi)
    (htgen : GenOKx (cutTo st (i + sz)) g')
    (hba : img'.tapp.base = img.tapp.base ∧ img'.tapp.lg = img.tapp.lg)
    (hbl : img'.tlam.base = img.tlam.base ∧ img'.tlam.lg = img.tlam.lg)
    (hbp : img'.tpi.base = img.tpi.base ∧ img'.tpi.lg = img.tpi.lg)
    (hbg : g'.base = g.base ∧ g'.lg = g.lg)
    (hfix : genFixed ent.node = true → u64At img.us (i + 2) = genW1 ent.node ∧
      (genKey3 ent.node = true → u64At img.us (i + 6) = genW3 ent.node))
    (hkey : genVar ent.node = true → ChunkKeyAt2 img.us i ent.node)
    (hbig : ∀ n, ent.node = .e (.natLit n) → 2 ^ 64 ≤ n →
      u64At img.us (i + 2) = BitVec.ofNat 64 (i + 6) ∧ u64At img.us (i + 6) = 29#64)
    (hnat : NatBitOK (hdrAt img.us i) ent.node)
    (hkeep : img'.fl = img.fl ∧ img'.old = img.old := by exact ⟨rfl, rfl⟩)
    (hroom : RoomOK2 st (i + sz) img0 img' g0 g')
    (hnear : img'.tapp.near = img.tapp.near ∧ img'.tlam.near = img.tlam.near ∧ img'.tpi.near = img.tpi.near ∧ g'.flg = g.flg := by
      exact ⟨rfl, rfl, rfl, rfl⟩) :
    ScanInv2 st sb (i + sz) (i + sz) img0 img' g0 g' := by
  have hsz1 : 1 ≤ sz := by have := Node.units_pos ent.node; omega
  have hat : (cutTo st (i + sz)).node? i = some ent.node := by
    unfold ConLecheX86.Model.Store.node?
    rw [cutTo_step_at hsz1 hP]
    rfl
  have hagree : ∀ q : Nat, q ≠ i → (cutTo st (i + sz)).node? q = (cutTo st i).node? q :=
    fun q hq => cutTo_step_node?2 hwf hP hsz q hq
  have hsame : ∀ v, (cutTo st (i + sz)).node? i = some v → v = ent.node := by
    intro v hv
    rw [hat] at hv
    exact (Option.some.inj hv).symm
  have hhigh : ∀ j, i + sz ≤ j → img'.us.getD j 0 = img0.us.getD j 0 := by
    intro j hj
    rw [hus]
    exact hs.arena.high j (by omega)
  refine
    { tables :=
        { tapp := htapp
          tlam := htlam
          tpi := htpi
          tgen := htgen
          base_app := ⟨hba.1.trans hs.tables.base_app.1, hba.2.trans hs.tables.base_app.2⟩
          base_lam := ⟨hbl.1.trans hs.tables.base_lam.1, hbl.2.trans hs.tables.base_lam.2⟩
          base_pi := ⟨hbp.1.trans hs.tables.base_pi.1, hbp.2.trans hs.tables.base_pi.2⟩
          base_gen := ⟨hbg.1.trans hs.tables.base_gen.1, hbg.2.trans hs.tables.base_gen.2⟩
          kept := ⟨⟨hroom.limit_app, hnear.1.trans hs.tables.kept.1.2⟩, ⟨hroom.limit_lam, hnear.2.1.trans hs.tables.kept.2.1.2⟩,
            ⟨hroom.limit_pi, hnear.2.2.1.trans hs.tables.kept.2.2.1.2⟩, ⟨hroom.limit_gen, hnear.2.2.2.trans hs.tables.kept.2.2.2.2⟩⟩
          keep := ⟨hkeep.1.trans hs.tables.keep.1, hkeep.2.trans hs.tables.keep.2⟩ }
      room := hroom
      tiled := by
        have ht := Tiles2.snoc_node hs.tiled hP
        rwa [hsz] at ht
      below := ?_
      arena := ?_
      arena_ok := ?_
      payload := ?_
      arena_at := ?_
      top := by rw [htop']; exact hs.top
      limit := by rw [hlim']; exact hs.limit }
  · intro q e hq hlt
    rcases Nat.lt_trichotomy q i with h1 | h1 | h1
    · have := hs.below q e hq h1; ((try simp only [Handle] at *); omega)
    · have h1' : q = i := h1
      rw [h1', hP] at hq
      obtain rfl := Option.some.inj hq
      rw [h1', hsz]
      exact Nat.le_refl _
    · exfalso
      have hap := hwf.apart i ent q e hP hq h1
      ((try simp only [Handle] at *); omega)
  · rw [hus]; exact hia ▸ hs.arena
  · refine { len := ?_, unit0 := ?_, unit1 := ?_, node := ?_, fvr := ?_ }
    rotate_left 4
    ·
      have hhdr : ∀ (c : Handle) (ec : Entry), st.nodes[c]? = some ec → c < i + sz →
          img.us.getD c 0 = img0.us.getD c 0 := by
        intro c ec hc hlt
        refine hs.arena.hdr c ec.node ?_
        have hc' : (cutTo st ia).nodes[c]? = some ec := by
          rw [hia]; simp [cutTo, ConLecheX86.Link.restrict_nodes, hlt, hc]
        unfold ConLecheX86.Model.Store.node?; rw [hc']; rfl
      intro q ent' hq
      obtain ⟨hlt, hq'⟩ := ConLecheX86.Prove.Cap16.cutTo_entry hq
      rw [hus]
      refine FvrW.congr (top5_of_getD (hhdr q ent' hq' hlt))
        ((fvrKids_of_node hwf.toWF hq').mono fun c hc => ?_) (hA.fvr q ent' hq')
      obtain ⟨ec, hec, -⟩ := lt_top_of_decodeE hwf.toWF hc.2
      exact top5_of_getD (hhdr c ec hec (Nat.lt_trans hc.1 hlt))
    · rw [hus]; exact hs.arena_ok.len
    · rw [hus]; exact hs.arena_ok.unit0
    · rw [hus]; exact hs.arena_ok.unit1
    · intro q ent' hq
      by_cases hi : q = i
      · subst hi
        have heq : ent' = ent := Option.some.inj (hq.symm.trans (cutTo_step_at hsz1 hP))
        subst heq
        obtain ⟨hh, hf⟩ := hs.arena_at ent' hP
        rw [cutTo_step_resBit hsz1, hus]
        exact ⟨hh, hf⟩
      · rw [cutTo_step_nodes2 hwf hP hsz q hi] at hq
        have hlt : q < i := by
          rcases Nat.lt_or_ge q i with hq1 | hq1
          · exact hq1
          · exfalso
            simp [cutTo, ConLecheX86.Link.restrict_nodes, Nat.not_lt.mpr hq1] at hq
        rw [cutTo_step_resBit_lt hlt, hus]
        exact hs.arena_ok.node q ent' hq
  · refine { fixW2 := ?_, key2 := ?_, bigLink2 := ?_, natBit2 := ?_ }
    · intro q v hv hf
      by_cases hi : q = i
      · subst hi
        rw [hsame v hv] at hf ⊢
        rw [hus]
        exact hfix hf
      · rw [hagree q hi] at hv
        rw [hus]
        exact hs.payload.fixW2 q v hv hf
    · intro q v hv hk
      by_cases hi : q = i
      · subst hi
        rw [hsame v hv] at hk ⊢
        rw [hus]
        exact hkey hk
      · rw [hagree q hi] at hv
        rw [hus]
        exact hs.payload.key2 q v hv hk
    · intro q n hv hb
      by_cases hi : q = i
      · subst hi
        have hvn : (Node.e (NodeE.natLit n)) = ent.node := hsame _ hv
        rw [hus]
        exact hbig n hvn.symm hb
      · rw [hagree q hi] at hv
        rw [hus]
        exact hs.payload.bigLink2 q n hv hb
    · intro q v hv
      by_cases hi : q = i
      · subst hi
        rw [hsame v hv, hus]
        exact hnat
      · rw [hagree q hi] at hv
        rw [hus]
        exact hs.payload.natBit2 q v hv
  · intro ent' hent'
    obtain ⟨hh, hf⟩ := hA.node (i + sz) ent' hent'
    refine ⟨?_, FieldsOK2.congr_ge (fun j hj => hhigh j hj) hf⟩
    rw [hdrAt_congr (hhigh (i + sz) (Nat.le_refl _))]
    exact hh

/-- One taken off the room left: `limit - count` less one is `limit - (count + 1)` while `count < limit`. -/
theorem ofNat64_room_pred (l c : Nat) (h : c < l) :
    BitVec.ofNat 64 (l - c) - 1#64 = BitVec.ofNat 64 (l - (c + 1)) := by
  rw [show l - c = (l - (c + 1)) + 1 by omega]
  rw [show BitVec.ofNat 64 (l - (c + 1) + 1) = BitVec.ofNat 64 (l - (c + 1)) + 1#64 from
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      exact Nat.add_mod (l - (c + 1)) 1 (2 ^ 64))]
  exact BitVec.add_sub_cancel _ _

end ConLecheX86.F2.Flush.Rehash
