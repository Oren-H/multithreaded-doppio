import ConLecheX86.F2.Flush.Rehash.L3C4
import ConLecheX86.F2.Store.FvrFacts2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store.GenVar
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

local macro "hom" : tactic => `(tactic| ((try simp only [Handle] at *); omega))

/-- **The arena cut moves over the first six units of a node that is not 12 bytes**, units `h + 4`, `h + 5`
each kept or zeroed as `HalfCut` allows (the forced facts are `hat`'s), every other unit as it was. -/
theorem ArenaCut2.widen_bigH {st : Store} {sb h : Nat} {us0 us us' : List (BitVec 32)} {ent : Entry}
    (hwf : st.WF2) (hA : ArenaCut2 (cutTo st h) h sb us0 us)
    (hbelow : ∀ (q : Handle) (e : Entry), st.nodes[q]? = some e → q < h → q + e.node.units ≤ h)
    (hent : st.nodes[h]? = some ent) (hu6 : 6 ≤ ent.node.units) (hns : ent.node.small = false)
    (hlen : us'.length = us.length)
    (hkeep : ∀ j, j ≠ h + 4 → j ≠ h + 5 → us'.getD j 0 = us.getD j 0)
    (hf4 : HalfCut sb (us0.getD (h + 4) 0).toNat (us'.getD (h + 4) 0).toNat)
    (hf5 : HalfCut sb (us0.getD (h + 5) 0).toNat (us'.getD (h + 5) 0).toNat)
    (hnm : ∀ nm, ent.node ≠ .n nm)
    (hvar : genVar ent.node = true → 2 ≤ genOff ent.node)
    (hat : NodeCutF2 (cutTo st (h + 6)) (h + 6) sb us0 us' h) :
    ArenaCut2 (cutTo st (h + 6)) (h + 6) sb us0 us' := by
  have hk : ∀ j, h ≤ j → us.getD j 0 = us0.getD j 0 := hA.high
  have hk' : ∀ j, h ≤ j → j ≠ h + 4 → j ≠ h + 5 → us'.getD j 0 = us0.getD j 0 := fun j h1 h2 h3 =>
    (hkeep j h2 h3).trans (hk j h1)
  have hl4 : ∀ j, j < h + 4 → us'.getD j 0 = us.getD j 0 := fun j hj => hkeep j (by omega) (by omega)
  have hu4 : ∀ j, j + 1 < h + 4 → u64At us' j = u64At us j := fun j hj =>
    u64At_congr (hl4 j (by omega)) (hl4 (j + 1) hj)
  have huk : ∀ j, h ≤ j → j + 1 < h + 4 ∨ h + 6 ≤ j → u64At us' j = u64At us0 j := fun j h1 h2 =>
    u64At_congr (hk' j h1 (by omega) (by omega)) (hk' (j + 1) (by omega) (by omega) (by omega))
  have hnone : ∀ q : Nat, h < q → q < h + 6 → st.nodes[q]? = none := by
    intro q h1 h2
    cases hq : st.nodes[q]? with
    | none => rfl
    | some e =>
      exfalso
      have := hwf.apart h ent q e hent hq h1
      hom
  have hsplit : ∀ (q : Handle) (v : Node), (cutTo st (h + 6)).node? q = some v →
      ((q : Nat) < h ∧ (cutTo st h).node? q = some v ∧ ∃ e, st.nodes[q]? = some e ∧ e.node = v ∧
        q + e.node.units ≤ h) ∨ ((q : Nat) = h ∧ v = ent.node) := by
    intro q v hv
    obtain ⟨e, he, hen⟩ := cut_entry hv
    have hlt := cut_lt hv
    rcases Nat.lt_or_ge q h with h1 | h1
    · exact Or.inl ⟨h1, cut_narrow h1 hv, e, he, hen, hbelow q e he h1⟩
    · rcases Nat.lt_or_ge h q with h2 | h2
      · rw [hnone q h2 hlt] at he; cases he
      · have hq : (q : Nat) = h := by hom
        refine Or.inr ⟨hq, ?_⟩
        rw [hq, hent] at he
        cases he
        exact hen.symm
  refine
    { len := hlen.trans hA.len
      high := ?_
      low := ?_
      hdr := ?_
      w1 := ?_
      w3 := ?_
      chunk := ?_
      decl := ?_
      big := ?_
      hdrHi := ?_
      kids := ?_
      nodes := ?_ }
  · intro j hj; exact hk' j (by omega) (by omega) (by omega)
  · intro j hj
    rcases Nat.lt_or_ge j h with h1 | h1
    · rw [hl4 j (by omega)]; exact hA.low j h1
    · by_cases e4 : j = h + 4
      · rw [e4]; exact hf4
      · by_cases e5 : j = h + 5
        · rw [e5]; exact hf5
        · rw [hk' j h1 e4 e5]; exact Or.inl rfl
  · intro q v hv
    rcases hsplit q v hv with ⟨h1, hn, -⟩ | ⟨h1, -⟩
    · rw [hl4 q (by hom)]; exact hA.hdr q v hn
    · rw [h1]; exact hk' h (Nat.le_refl _) (by omega) (by omega)
  · intro q v hv hs
    rcases hsplit q v hv with ⟨h1, hn, -⟩ | ⟨h1, -⟩
    · rw [hu4 _ (by hom)]; exact hA.w1 q v hn hs
    · rw [h1]; exact huk _ (by omega) (Or.inl (by omega))
  · intro q v hv hs
    rcases hsplit q v hv with ⟨h1, hn, e, -, hen, hsp⟩ | ⟨h1, -⟩
    · have h8 := units_of_key3 hs
      rw [hen] at hsp
      rw [hu4 _ (by hom)]; exact hA.w3 q v hn hs
    · rw [h1]; exact huk _ (by omega) (Or.inr (by omega))
  · intro q v hv hs j hj
    rcases hsplit q v hv with ⟨h1, hn, e, -, hen, hsp⟩ | ⟨h1, hve⟩
    · have hc := chunk_in hs hj
      rw [hen] at hsp
      rw [hu4 _ (by hom)]; exact hA.chunk q v hn hs j hj
    · rw [h1]
      have h2 := hvar (by rw [← hve]; exact hs)
      rw [← hve] at h2
      exact huk _ (by omega) (Or.inr (by omega))
  · intro q nm hv
    rcases hsplit q _ hv with ⟨h1, hn, e, -, hen, hsp⟩ | ⟨h1, hve⟩
    · have h6 := units_name nm
      rw [hen] at hsp
      rw [hu4 _ (by hom)]; exact hA.decl q nm hn
    · exact absurd hve.symm (hnm nm)
  · intro q n hv hn
    rcases hsplit q _ hv with ⟨h1, hn', e, -, hen, hsp⟩ | ⟨h1, -⟩
    · have h8 := units_big hn
      rw [hen] at hsp
      rw [hu4 _ (by hom)]; exact hA.big q n hn' hn
    · rw [h1]; exact huk _ (by omega) (Or.inr (by omega))
  · intro q v hv hs
    rcases hsplit q v hv with ⟨h1, hn, e, -, hen, hsp⟩ | ⟨h1, -⟩
    · have h4 := units_ge_four hs
      rw [hen] at hsp
      rw [hl4 _ (by hom)]; exact hA.hdrHi q v hn hs
    · rw [h1]; exact hk' _ (by omega) (by omega) (by omega)
  · intro q v hv hs
    rcases hsplit q v hv with ⟨h1, hn, -⟩ | ⟨h1, hve⟩
    · rw [hl4 _ (by hom), hl4 _ (by hom)]; exact hA.kids q v hn hs
    · rw [hve, hns] at hs; cases hs
  · intro q
    rcases Nat.lt_or_ge q h with hqh | hqh
    · refine { cache2 := ?_, cache2lo := ?_, cache3 := ?_ }
      · intro n hv hs hlt
        rcases hsplit q _ hv with ⟨h1, hn, e, -, hen, hsp⟩ | ⟨h1, -⟩
        · have h6 := units_ge_six_e hs
          rw [hen] at hsp
          rw [hu4 _ (by hom)]
          exact (hA.nodes q).cache2 n hn hs (by hom)
        · exact absurd h1 (by hom)
      · intro l hv hlt
        rcases hsplit q _ hv with ⟨h1, hn, e, -, hen, hsp⟩ | ⟨h1, -⟩
        · have h6 := units_l l
          rw [hen] at hsp
          rw [hu4 _ (by hom)]
          exact (hA.nodes q).cache2lo l hn (by hom)
        · exact absurd h1 (by hom)
      · intro nm us1 hv hlt
        rcases hsplit q _ hv with ⟨h1, hn, e, -, hen, hsp⟩ | ⟨h1, -⟩
        · have h8 := units_const nm us1
          rw [hen] at hsp
          rw [hu4 _ (by hom)]
          exact (hA.nodes q).cache3 nm us1 hn (by hom)
        · exact absurd h1 (by hom)
    · rcases Nat.lt_or_ge h q with hqh' | hqh'
      · refine { cache2 := ?_, cache2lo := ?_, cache3 := ?_ }
        · intro n hv _ _
          rcases hsplit q _ hv with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact absurd h1 (by hom)
        · intro l hv _
          rcases hsplit q _ hv with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact absurd h1 (by hom)
        · intro nm us1 hv _
          rcases hsplit q _ hv with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact absurd h1 (by hom)
      · have hq : q = h := by hom
        rw [hq]; exact hat

/-- **The step over the two cache units, on the whole invariant.** The image's units become `us'`; the tables,
the counts and the tiling stay at `h`; the arena cut moves to `h + 6`. -/
theorem ScanInv2.write_bigH {st : Store} {sb h : Nat} {img0 img : StoreImg2} {g0 g : GenImg} {ent : Entry}
    {us' : List (BitVec 32)}
    (hs : ScanInv2 st sb h h img0 img g0 g) (hwf : st.WF2) (hh2 : 2 ≤ h)
    (hent : st.nodes[h]? = some ent) (hu6 : 6 ≤ ent.node.units) (hns : ent.node.small = false)
    (hlen : us'.length = img.us.length)
    (hkeep : ∀ j, j ≠ h + 4 → j ≠ h + 5 → us'.getD j 0 = img.us.getD j 0)
    (hf4 : HalfCut sb (img0.us.getD (h + 4) 0).toNat (us'.getD (h + 4) 0).toNat)
    (hf5 : HalfCut sb (img0.us.getD (h + 5) 0).toNat (us'.getD (h + 5) 0).toNat)
    (hkind : (∃ n, ent.node = .e n) ∨ (∃ l, ent.node = .l l))
    (hvar : genVar ent.node = true → 2 ≤ genOff ent.node)
    (hat : NodeCutF2 (cutTo st (h + 6)) (h + 6) sb img0.us us' h) :
    ScanInv2 st sb h (h + 6) img0 { img with us := us' } g0 g := by
  have hl4 : ∀ j, j < h + 4 → us'.getD j 0 = img.us.getD j 0 := fun j hj => hkeep j (by omega) (by omega)
  have hnm : ∀ nm, ent.node ≠ .n nm := by
    intro nm he
    rcases hkind with ⟨n, hn⟩ | ⟨l, hl⟩
    · rw [hn] at he; cases he
    · rw [hl] at he; cases he
  refine
    { tables :=
        { tapp := hs.tables.tapp
          tlam := hs.tables.tlam
          tpi := hs.tables.tpi
          tgen := hs.tables.tgen
          base_app := hs.tables.base_app
          base_lam := hs.tables.base_lam
          base_pi := hs.tables.base_pi
          base_gen := hs.tables.base_gen
          kept := hs.tables.kept
          keep := hs.tables.keep }
      room :=
        { count_app := hs.room.count_app
          count_lam := hs.room.count_lam
          count_pi := hs.room.count_pi
          count_gen := hs.room.count_gen
          limit_app := hs.room.limit_app
          limit_lam := hs.room.limit_lam
          limit_pi := hs.room.limit_pi
          limit_gen := hs.room.limit_gen }
      tiled := hs.tiled
      below := hs.below
      arena := ArenaCut2.widen_bigH hwf hs.arena hs.below hent hu6 hns hlen hkeep hf4 hf5 hnm hvar hat
      arena_ok := ?_
      payload := ?_
      arena_at := ?_
      top := hs.top
      limit := hs.limit }
  · refine { len := hlen.trans hs.arena_ok.len
             unit0 := ?_
             unit1 := ?_
             node := ?_
             fvr := by
               intro q e he
               obtain ⟨hq, he'⟩ := ConLecheX86.Prove.Cap16.cutTo_entry he
               exact FvrW.congr (top5_of_getD (hl4 q (Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _))))
                 ((fvrKids_of_node hwf.toWF he').mono fun c hc =>
                   top5_of_getD (hl4 c (Nat.lt_of_lt_of_le (Nat.lt_trans hc.1 hq) (Nat.le_add_right _ _))))
                 (hs.arena_ok.fvr q e he) }
    · show us'.getD 0 0 = 0
      rw [hl4 0 (by omega)]; exact hs.arena_ok.unit0
    · show us'.getD 1 0 = 0
      rw [hl4 1 (by omega)]; exact hs.arena_ok.unit1
    · intro q e he
      have hq : (q : Nat) < h := by
        rcases Nat.lt_or_ge q h with h1 | h1
        · exact h1
        · exfalso
          have : (cutTo st h).nodes[q]? = none := by
            simp [cutTo, ConLecheX86.Link.restrict_nodes, Nat.not_lt.mpr h1]
          rw [this] at he; cases he
      have he' : st.nodes[q]? = some e := by
        have : (cutTo st h).nodes[q]? = st.nodes[q]? := by
          simp [cutTo, ConLecheX86.Link.restrict_nodes, hq]
        rw [← this]; exact he
      have hsp := hs.below q e he' hq
      obtain ⟨hhd, hfo⟩ := hs.arena_ok.node q e he
      refine ⟨?_, FieldsOK2.congr_in (fun c hc => hl4 _ (by hom)) hfo⟩
      show HdrOK (hdrAt us' q) _ _ _
      rw [hdrAt_congr (hl4 q (by hom))]; exact hhd
  · have hsplit : ∀ (q : Handle) (v : Node), (cutTo st h).node? q = some v →
        (q : Nat) < h ∧ ∃ e, st.nodes[q]? = some e ∧ e.node = v ∧ q + e.node.units ≤ h := by
      intro q v hv
      obtain ⟨e, he, hen⟩ := cut_entry hv
      have h1 := cut_lt hv
      exact ⟨h1, e, he, hen, hs.below q e he h1⟩
    refine { fixW2 := ?_, key2 := ?_, bigLink2 := ?_, natBit2 := ?_ }
    · intro q v hv hfx
      obtain ⟨h1, e, -, hen, hsp⟩ := hsplit q v hv
      have h4 := units_ge_four (small_false_of_fixed hfx)
      rw [hen] at hsp
      obtain ⟨a, b⟩ := hs.payload.fixW2 q v hv hfx
      refine ⟨?_, fun hk3 => ?_⟩
      · show u64At us' (q + 2) = _
        rw [u64At_congr (hl4 _ (by hom)) (hl4 _ (by hom))]; exact a
      · have h8 := units_of_key3 hk3
        show u64At us' (q + 6) = _
        rw [u64At_congr (hl4 _ (by hom)) (hl4 _ (by hom))]; exact b hk3
    · intro q v hv hvr j hj
      obtain ⟨h1, e, -, hen, hsp⟩ := hsplit q v hv
      have hc := chunk_in hvr hj
      rw [hen] at hsp
      show u64At us' _ = _
      rw [u64At_congr (hl4 _ (by hom)) (hl4 _ (by hom))]; exact hs.payload.key2 q v hv hvr j hj
    · intro q n hv hn
      obtain ⟨h1, e, -, hen, hsp⟩ := hsplit q _ hv
      have h8 := units_big hn
      rw [hen] at hsp
      obtain ⟨a, b⟩ := hs.payload.bigLink2 q n hv hn
      refine ⟨?_, ?_⟩
      · show u64At us' (q + 2) = _
        rw [u64At_congr (hl4 _ (by hom)) (hl4 _ (by hom))]; exact a
      · show u64At us' (q + 6) = _
        rw [u64At_congr (hl4 _ (by hom)) (hl4 _ (by hom))]; exact b
    · intro q v hv
      obtain ⟨h1, -⟩ := hsplit q v hv
      show NatBitOK (hdrAt us' q) v
      rw [hdrAt_congr (hl4 q (by hom))]; exact hs.payload.natBit2 q v hv
  · intro e he
    obtain ⟨hhd, hfo⟩ := hs.arena_at e he
    rw [hent] at he; cases he
    refine ⟨?_, FieldsOK2.congr_off45 hkind hkeep hfo⟩
    show HdrOK (hdrAt us' h) _ _ _
    rw [hdrAt_congr (hkeep h (by omega) (by omega))]; exact hhd

theorem level_of_tag {v : Node} (h1 : 16 ≤ tagOf v) (h2 : tagOf v ≤ 20) : ∃ l, v = .l l := by
  cases v with
  | e e => cases e <;> simp only [tagOf] at h1 <;> omega
  | l l => exact ⟨l, rfl⟩
  | ls us => simp only [tagOf] at h2; omega
  | n n => cases n <;> simp only [tagOf] at h2 <;> omega
  | s y => simp only [tagOf] at h2; omega
  | bs y => simp only [tagOf] at h2; omega

/-- No node has a tag from 12 to 15. -/
theorem tag_gap {v : Node} (h : 11 < tagOf v) : 16 ≤ tagOf v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_|_) <;> simp only [tagOf] at h ⊢ <;> omega

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_notexpr {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.notexpr img g h v) := by
  xenter hk
  obtain ⟨⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩,
    hinv, hv, hlt, ⟨hnra, hnrc⟩, h11⟩ := hpre
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP2, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hinv.arena.len]; exact hwB
  have hK := hok.1.kept haccF.1
  have h14 : s.regs.r14 = t.regs.r14 := hsaved.2.2.2.2.1
  have h15 : s.regs.r15 = t.regs.r15 := hsaved.2.2.2.2.2
  have hlen : img.us.length = x.st.cap := hinv.arena_ok.len
  have htop : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have htopi : x.img.top = x.st.top := hok.1.top
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have htag : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = tagOf v :=
    tag32' hnrc (ConLecheX86.Prove.F10.B3.rd_tagOf_lt v)
  simp only [cutCells2, StoreCells2]
  xrun hk
  ·
    exfalso
    rename_i hu1
    have h1 : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat < 16 := by simpa [BitVec.ult] using hu1
    rw [htag] at h1
    have := tag_gap h11
    omega
  ·
    rename_i hu1 hu2
    xcut (Cut2.notlevel img g h v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv, hv, hlt, ⟨hnra, hnrc⟩, by rw [← htag]; simpa [BitVec.ult] using hu2⟩
    · first
        | exact hm
        | (simp only [cutCells2, StoreCells2]; xsep hm)
    · exact room_lt (by omega)
  ·
    rename_i hu1 hu2
    have h16 : 16 ≤ tagOf v := by
      have h1 : ¬ ((BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat < 16) := by
        simpa [BitVec.ult] using hu1
      rw [htag] at h1
      omega
    have h20 : tagOf v ≤ 20 := by
      have h1 : ¬ (20 < (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat) := by
        simpa [BitVec.ult] using hu2
      rw [htag] at h1
      omega
    obtain ⟨l, hl⟩ := level_of_tag h16 h20
    have hns' : entv.node.small = false := by rw [hnodev]; exact not_small_of_tag (by omega)
    have hu6 : 6 ≤ entv.node.units := by rw [hnodev, hl, units_l]; exact Nat.le_refl 6
    have hspan : h + entv.node.units ≤ x.P := Tiles2.le (Tiles2.at_node htiles hlt hentv)
    have hj4 : s.regs.rdi.toBitVec.toNat + 4 < img.us.length := by rw [hrdi]; omega
    have hh2 : 2 ≤ h := (hok.1.wf2.span h entv hentv).1
    have hhigh4 : img.us.getD (h + 4) 0#32 = x.img.us.getD (h + 4) 0#32 := hinv.arena.high _ (by omega)
    have hhigh5 : img.us.getD (h + 5) 0#32 = x.img.us.getD (h + 5) 0#32 := hinv.arena.high _ (by omega)
    have hhigh4o : img.us.getD (h + 4) 0 = x.img.us.getD (h + 4) 0 := hhigh4
    have hhigh5o : img.us.getD (h + 5) 0 = x.img.us.getD (h + 5) 0 := hhigh5
    have hvar : genVar entv.node = true → 2 ≤ genOff entv.node := fun hg => by
      rw [hnodev, (level_not_var_name h16 h20).1] at hg; cases hg
    have hkind : (∃ n, entv.node = .e n) ∨ (∃ l, entv.node = .l l) := Or.inr ⟨l, by rw [hnodev, hl]⟩
    have hw4 := hK.lvl (hl ▸ hv) hrdi
    xrun hk
    ·
      rename_i c4
      have hc4 : (x.img.us.getD (h + 4) 0#32).toNat < x.sb := by
        have hc := c4
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, hr9, hrdi, hhigh4] at hc
        have hb := (x.img.us.getD (h + 4) 0#32).isLt
        omega
      have e4 : (img.us).getD (h + 4) 0 = x.img.us.getD (h + 4) 0 := hhigh4o
      have hf4 : HalfCut x.sb (x.img.us.getD (h + 4) 0).toNat ((img.us).getD (h + 4) 0).toNat :=
        Or.inl (by rw [e4])
      have hlo : HalfCutF x.sb (x.img.us.getD (h + 4) 0).toNat ((img.us).getD (h + 4) 0).toNat := by
        rw [e4]; exact halfF_keep hc4
      have e5 : (img.us).getD (h + 5) 0 = x.img.us.getD (h + 5) 0 := hhigh5o
      have hlen' : (img.us).length = img.us.length := rfl
      have hkeep : ∀ j, j ≠ h + 4 → j ≠ h + 5 → (img.us).getD j 0 = img.us.getD j 0 := fun j _ _ => rfl
      have hf5 : HalfCut x.sb (x.img.us.getD (h + 5) 0).toNat ((img.us).getD (h + 5) 0).toNat :=
        Or.inl (by rw [e5])
      have hat : NodeCutF2 (cutTo x.st (h + 6)) (h + 6) x.sb x.img.us (img.us) h :=
        { cache2 := fun n hv' _ _ => by
            obtain ⟨e, he, hen⟩ := cut_entry hv'
            rw [hentv] at he; cases he
            rw [hnodev, hl] at hen; cases hen
          cache2lo := fun _ _ _ => by
            refine ⟨?_, ?_⟩
            · simp only [u64At_low]; exact hlo
            · simp only [u64At_high]; rw [e5]
          cache3 := fun _ _ _ hlt' => absurd hlt' (Nat.lt_irrefl _) }
      have hinv' := ScanInv2.write_bigH (us' := img.us) hinv hok.1.wf2 hh2 hentv hu6 hns' hlen' hkeep
        hf4 hf5 hkind hvar hat
      xcut (Cut2.l3 { img with us := img.us } g h v)
      · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
          hinv', hv, hlt, ⟨hnra, hnrc⟩, h16, h20⟩
      · simp only [cutCells2, StoreCells2]
        (try rw [hrdi] at hm)
        first
          | exact hm
          | xsep hm
      · exact room_lt (by omega)
    ·
      rename_i c4
      have hc4 : x.sb ≤ (x.img.us.getD (h + 4) 0#32).toNat := by
        have hc := c4
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth, hr9, hrdi,
          hhigh4] at hc
        have hb := (x.img.us.getD (h + 4) 0#32).isLt
        omega
      have e4 : (img.us.set (h + 4) 0#32).getD (h + 4) 0 = 0 := getD_set_self32 (by omega)
      have hf4 : HalfCut x.sb (x.img.us.getD (h + 4) 0).toNat ((img.us.set (h + 4) 0#32).getD (h + 4) 0).toNat :=
        Or.inr ⟨by rw [e4]; rfl, hc4⟩
      have hlo : HalfCutF x.sb (x.img.us.getD (h + 4) 0).toNat
          ((img.us.set (h + 4) 0#32).getD (h + 4) 0).toNat := by
        rw [e4]; exact halfF_zero hc4
      have e5 : (img.us.set (h + 4) 0#32).getD (h + 5) 0 = x.img.us.getD (h + 5) 0 :=
        (getD_set_ne32 (by omega)).trans hhigh5
      have hlen' : (img.us.set (h + 4) 0#32).length = img.us.length := List.length_set
      have hkeep : ∀ j, j ≠ h + 4 → j ≠ h + 5 → (img.us.set (h + 4) 0#32).getD j 0 = img.us.getD j 0 :=
        fun j h4 _ => getD_set_ne32 (Ne.symm h4)
      have hf5 : HalfCut x.sb (x.img.us.getD (h + 5) 0).toNat ((img.us.set (h + 4) 0#32).getD (h + 5) 0).toNat :=
        Or.inl (by rw [e5])
      have hat : NodeCutF2 (cutTo x.st (h + 6)) (h + 6) x.sb x.img.us (img.us.set (h + 4) 0#32) h :=
        { cache2 := fun n hv' _ _ => by
            obtain ⟨e, he, hen⟩ := cut_entry hv'
            rw [hentv] at he; cases he
            rw [hnodev, hl] at hen; cases hen
          cache2lo := fun _ _ _ => by
            refine ⟨?_, ?_⟩
            · simp only [u64At_low]; exact hlo
            · simp only [u64At_high]; rw [e5]
          cache3 := fun _ _ _ hlt' => absurd hlt' (Nat.lt_irrefl _) }
      have hinv' := ScanInv2.write_bigH (us' := img.us.set (h + 4) 0#32) hinv hok.1.wf2 hh2 hentv hu6 hns' hlen' hkeep
        hf4 hf5 hkind hvar hat
      xcut (Cut2.l3 { img with us := img.us.set (h + 4) 0#32 } g h v)
      · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
          hinv', hv, hlt, ⟨hnra, hnrc⟩, h16, h20⟩
      · simp only [cutCells2, StoreCells2]
        (try rw [hrdi] at hm)
        first
          | exact hm
          | xsep hm
      · exact room_lt (by omega)

end ConLecheX86.F2.Flush.Rehash
