import ConLecheX86.F2.Flush.Rehash.NotLevel2
import ConLecheX86.F2.Store.FvrFacts2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store.GenVar
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

local macro "hom" : tactic => `(tactic| ((try simp only [Handle] at *); omega))

/-- **The arena cut moves over units `h + 6`, `h + 7` of a const node at `h`** (from `h + 6` to `h + 8`), each kept or
zeroed as `HalfCut` allows, the word forced as `hat3` says (`NodeCutF2.cache3`). -/
theorem ArenaCut2.widen_c3 {st : Store} {sb h : Nat} {us0 us us' : List (BitVec 32)} {ent : Entry}
    (hwf : st.WF2) (hA : ArenaCut2 (cutTo st (h + 6)) (h + 6) sb us0 us)
    (hbelow : ∀ (q : Handle) (e : Entry), st.nodes[q]? = some e → q < h → q + e.node.units ≤ h)
    (hent : st.nodes[h]? = some ent) (nm us1 : Handle) (hc : ent.node = .e (.const nm us1))
    (hlen : us'.length = us.length)
    (hkeep : ∀ j, j ≠ h + 6 → j ≠ h + 7 → us'.getD j 0 = us.getD j 0)
    (hf6 : HalfCut sb (us0.getD (h + 6) 0).toNat (us'.getD (h + 6) 0).toNat)
    (hf7 : HalfCut sb (us0.getD (h + 7) 0).toNat (us'.getD (h + 7) 0).toNat)
    (hat3 : WordCutF sb (u64At us0 (h + 6)) (u64At us' (h + 6))) :
    ArenaCut2 (cutTo st (h + 8)) (h + 8) sb us0 us' := by
  have hu8 : ent.node.units = 8 := by rw [hc]; rfl
  have hk : ∀ j, h + 6 ≤ j → us.getD j 0 = us0.getD j 0 := hA.high
  have hl6 : ∀ j, j < h + 6 → us'.getD j 0 = us.getD j 0 := fun j hj => hkeep j (by omega) (by omega)
  have hu6 : ∀ j, j + 1 < h + 6 → u64At us' j = u64At us j := fun j hj =>
    u64At_congr (hl6 j (by omega)) (hl6 (j + 1) hj)
  have hnone : ∀ q : Nat, h < q → q < h + 8 → st.nodes[q]? = none := by
    intro q h1 h2
    cases hq : st.nodes[q]? with
    | none => rfl
    | some e =>
      exfalso
      have := hwf.apart h ent q e hent hq h1
      hom
  have he : ∀ q : Nat, (cutTo st (h + 8)).node? q = (cutTo st (h + 6)).node? q :=
    cutTo_widen_node? (by omega) (fun q h1 h2 => hnone q (by omega) h2)
  have hsplit : ∀ (q : Handle) (v : Node), (cutTo st (h + 8)).node? q = some v →
      ((cutTo st (h + 6)).node? q = some v) ∧
      (((q : Nat) < h ∧ ∃ e, st.nodes[q]? = some e ∧ e.node = v ∧ q + e.node.units ≤ h) ∨
        ((q : Nat) = h ∧ v = .e (.const nm us1))) := by
    intro q v hv
    refine ⟨(he q).symm.trans hv, ?_⟩
    obtain ⟨e, he', hen⟩ := cut_entry hv
    have hlt := cut_lt hv
    rcases Nat.lt_or_ge q h with h1 | h1
    · exact Or.inl ⟨h1, e, he', hen, hbelow q e he' h1⟩
    · rcases Nat.lt_or_ge h q with h2 | h2
      · rw [hnone q h2 hlt] at he'; cases he'
      · have hq : (q : Nat) = h := by hom
        refine Or.inr ⟨hq, ?_⟩
        rw [hq, hent] at he'
        cases he'
        rw [← hen, hc]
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
  · intro j hj; rw [hkeep j (by omega) (by omega)]; exact hk j (by omega)
  · intro j hj
    rcases Nat.lt_or_ge j (h + 6) with h1 | h1
    · rw [hl6 j h1]; exact hA.low j h1
    · by_cases e6 : j = h + 6
      · rw [e6]; exact hf6
      · have e7 : j = h + 7 := by omega
        rw [e7]; exact hf7
  · intro q v hv
    obtain ⟨hn, hc'⟩ := hsplit q v hv
    rcases hc' with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [hl6 q (by hom)]; exact hA.hdr q v hn
    · rw [h1, hl6 h (by omega)]; rw [h1] at hn; exact hA.hdr h v hn
  · intro q v hv hs
    obtain ⟨hn, hc'⟩ := hsplit q v hv
    rcases hc' with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [hu6 _ (by hom)]; exact hA.w1 q v hn hs
    · rw [h1, hu6 _ (by omega)]; rw [h1] at hn; exact hA.w1 h v hn hs
  · intro q v hv hs
    obtain ⟨hn, hc'⟩ := hsplit q v hv
    rcases hc' with ⟨h1, e, -, hen, hsp⟩ | ⟨h1, hve⟩
    · have h8 := units_of_key3 hs
      rw [hen] at hsp
      rw [hu6 _ (by hom)]; exact hA.w3 q v hn hs
    · rw [hve] at hs; cases hs
  · intro q v hv hs j hj
    obtain ⟨hn, hc'⟩ := hsplit q v hv
    rcases hc' with ⟨h1, e, -, hen, hsp⟩ | ⟨h1, hve⟩
    · have hcc := chunk_in hs hj
      rw [hen] at hsp
      rw [hu6 _ (by hom)]; exact hA.chunk q v hn hs j hj
    · rw [hve] at hs; cases hs
  · intro q nm' hv
    obtain ⟨hn, hc'⟩ := hsplit q _ hv
    rcases hc' with ⟨h1, e, -, hen, hsp⟩ | ⟨h1, hve⟩
    · have h6 := units_name nm'
      rw [hen] at hsp
      rw [hu6 _ (by hom)]; exact hA.decl q nm' hn
    · cases hve
  · intro q n hv hn
    obtain ⟨hn', hc'⟩ := hsplit q _ hv
    rcases hc' with ⟨h1, e, -, hen, hsp⟩ | ⟨h1, hve⟩
    · have h8 := units_big hn
      rw [hen] at hsp
      rw [hu6 _ (by hom)]; exact hA.big q n hn' hn
    · cases hve
  · intro q v hv hs
    obtain ⟨hn, hc'⟩ := hsplit q v hv
    rcases hc' with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [hl6 _ (by hom)]; exact hA.hdrHi q v hn hs
    · rw [h1, hl6 _ (by omega)]; rw [h1] at hn; exact hA.hdrHi h v hn hs
  · intro q v hv hs
    obtain ⟨hn, hc'⟩ := hsplit q v hv
    rcases hc' with ⟨h1, -⟩ | ⟨h1, hve⟩
    · rw [hl6 _ (by hom), hl6 _ (by hom)]; exact hA.kids q v hn hs
    · rw [hve] at hs; cases hs
  · intro q
    refine { cache2 := ?_, cache2lo := ?_, cache3 := ?_ }
    · intro n hv hs hlt
      obtain ⟨hn, hc'⟩ := hsplit q _ hv
      rcases hc' with ⟨h1, e, -, hen, hsp⟩ | ⟨h1, hve⟩
      · have h6 := units_ge_six_e hs
        rw [hen] at hsp
        rw [hu6 _ (by hom)]
        exact (hA.nodes q).cache2 n hn hs (by hom)
      · rw [h1, hu6 _ (by omega)]
        rw [h1] at hn
        exact (hA.nodes h).cache2 n hn hs (by hom)
    · intro l hv hlt
      obtain ⟨hn, hc'⟩ := hsplit q _ hv
      rcases hc' with ⟨h1, e, -, hen, hsp⟩ | ⟨h1, hve⟩
      · have h6 := units_l l
        rw [hen] at hsp
        rw [hu6 _ (by hom)]
        exact (hA.nodes q).cache2lo l hn (by hom)
      · cases hve
    · intro nm' us2 hv hlt
      obtain ⟨hn, hc'⟩ := hsplit q _ hv
      rcases hc' with ⟨h1, e, -, hen, hsp⟩ | ⟨h1, hve⟩
      · have h8 := units_const nm' us2
        rw [hen] at hsp
        rw [hu6 _ (by hom)]
        exact (hA.nodes q).cache3 nm' us2 hn (by hom)
      · rw [h1]; exact hat3

/-- **The const step on the whole invariant** (units `h + 6`, `h + 7`). -/
theorem ScanInv2.write_c3 {st : Store} {sb h : Nat} {img0 img : StoreImg2} {g0 g : GenImg} {ent : Entry}
    {us' : List (BitVec 32)}
    (hs : ScanInv2 st sb h (h + 6) img0 img g0 g) (hwf : st.WF2) (hh2 : 2 ≤ h)
    (hent : st.nodes[h]? = some ent) (nm us1 : Handle) (hc : ent.node = .e (.const nm us1))
    (hlen : us'.length = img.us.length)
    (hkeep : ∀ j, j ≠ h + 6 → j ≠ h + 7 → us'.getD j 0 = img.us.getD j 0)
    (hf6 : HalfCut sb (img0.us.getD (h + 6) 0).toNat (us'.getD (h + 6) 0).toNat)
    (hf7 : HalfCut sb (img0.us.getD (h + 7) 0).toNat (us'.getD (h + 7) 0).toNat)
    (hat3 : WordCutF sb (u64At img0.us (h + 6)) (u64At us' (h + 6))) :
    ScanInv2 st sb h (h + 8) img0 { img with us := us' } g0 g := by
  have hl4 : ∀ j, j < h + 6 → us'.getD j 0 = img.us.getD j 0 := fun j hj => hkeep j (by omega) (by omega)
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
      arena := ArenaCut2.widen_c3 hwf hs.arena hs.below hent nm us1 hc hlen hkeep hf6 hf7 hat3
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
    refine ⟨?_, ?_⟩
    · show HdrOK (hdrAt us' h) _ _ _
      rw [hdrAt_congr (hkeep h (by omega) (by omega))]; exact hhd
    · rw [hc] at hfo ⊢
      simp only [FieldsOK2] at hfo ⊢
      rw [u64At_congr (hkeep _ (by omega) (by omega)) (hkeep _ (by omega) (by omega))]
      exact hfo

theorem const_of_tag {v : Node} (h : tagOf v = 4) : ∃ nm us, v = .e (.const nm us) := by
  cases v with
  | e e => cases e <;> simp only [tagOf] at h <;> first | omega | exact ⟨_, _, rfl⟩
  | l l => cases l <;> simp only [tagOf] at h <;> omega
  | ls us => simp only [tagOf] at h; omega
  | n n => cases n <;> simp only [tagOf] at h <;> omega
  | s y => simp only [tagOf] at h; omega
  | bs y => simp only [tagOf] at h; omega

variable [XHost]

/-- **The const arm**: units `h + 6` and `h + 7`, each
read as 32 bits, compared with `S_SCR_BASE` (`r9`) and zeroed at or above it; then `cap_rehash__c4`. -/
theorem r_const {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.const img g h v) := by
  xenter hk
  obtain ⟨⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩,
    hinv, hv, hlt, ⟨hnra, hnrc⟩, hrsi, h4⟩ := hpre
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP2, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hinv.arena.len]; exact hwB
  have hK := hok.1.kept haccF.1
  have hlen : img.us.length = x.st.cap := hinv.arena_ok.len
  have htop : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have htopi : x.img.top = x.st.top := hok.1.top
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  obtain ⟨nm, us1, hcv⟩ := const_of_tag h4
  have hc : entv.node = .e (.const nm us1) := by rw [hnodev, hcv]
  have hu8 : entv.node.units = 8 := by rw [hc]; rfl
  have hspan : h + entv.node.units ≤ x.P := Tiles2.le (Tiles2.at_node htiles hlt hentv)
  have hj6 : s.regs.rdi.toBitVec.toNat + 6 < img.us.length := by rw [hrdi]; omega
  have hj7 : s.regs.rdi.toBitVec.toNat + 7 < img.us.length := by rw [hrdi]; omega
  have hh2 : 2 ≤ h := (hok.1.wf2.span h entv hentv).1
  have hhigh6 : img.us.getD (h + 6) 0#32 = x.img.us.getD (h + 6) 0#32 := hinv.arena.high _ (by omega)
  have hhigh7 : img.us.getD (h + 7) 0#32 = x.img.us.getD (h + 7) 0#32 := hinv.arena.high _ (by omega)
  obtain ⟨hw6, hw7⟩ := hK.c3 (hcv ▸ hv) hrdi
  simp only [cutCells2, StoreCells2]
  xrun hk
  ·
    rename_i c6 c7
    have hc6 : (x.img.us.getD (h + 6) 0#32).toNat < x.sb := by
      have hc := c6
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, hr9, hrdi, hhigh6] at hc
      have hb := (x.img.us.getD (h + 6) 0#32).isLt
      omega
    have hc7 : (x.img.us.getD (h + 7) 0#32).toNat < x.sb := by
      have hc := c7
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, hr9, hrdi] at hc
      rw [hhigh7] at hc
      have hb := (x.img.us.getD (h + 7) 0#32).isLt
      omega
    have hlen' : (img.us).length = img.us.length := rfl
    have hf6 : HalfCutF x.sb (x.img.us.getD (h + 6) 0#32).toNat ((img.us).getD (h + 6) 0#32).toNat :=
      by rw [show (img.us).getD (h + 6) 0#32 = x.img.us.getD (h + 6) 0#32 from hhigh6]; exact halfF_keep hc6
    have hf7 : HalfCutF x.sb (x.img.us.getD (h + 7) 0#32).toNat ((img.us).getD (h + 7) 0#32).toNat :=
      by rw [show (img.us).getD (h + 7) 0#32 = x.img.us.getD (h + 7) 0#32 from hhigh7]; exact halfF_keep hc7
    have hat3 : WordCutF x.sb (u64At x.img.us (h + 6)) (u64At (img.us) (h + 6)) :=
      ⟨by rw [u64At_low, u64At_low]; exact hf6, by rw [u64At_high, u64At_high]; exact hf7⟩
    have hinv' := ScanInv2.write_c3 (us' := (img.us)) hinv hok.1.wf2 hh2 hentv nm us1 hc hlen'
      (fun j _ _ => rfl) (halfCut_of_F hf6) (halfCut_of_F hf7) hat3
    xcut (Cut2.c4 { img with us := (img.us) } g h v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv', hv, hlt, ⟨hnra, hnrc⟩, h4⟩
    · simp only [cutCells2, StoreCells2]
      (try rw [hrdi] at hm)
      first
        | exact hm
        | xsep hm
    · exact room_lt (by omega)
  ·
    rename_i c6 c7
    have hc6 : (x.img.us.getD (h + 6) 0#32).toNat < x.sb := by
      have hc := c6
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, hr9, hrdi, hhigh6] at hc
      have hb := (x.img.us.getD (h + 6) 0#32).isLt
      omega
    have hc7 : x.sb ≤ (x.img.us.getD (h + 7) 0#32).toNat := by
      have hc := c7
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth, hr9, hrdi] at hc
      rw [hhigh7] at hc
      have hb := (x.img.us.getD (h + 7) 0#32).isLt
      omega
    have hlen' : (img.us.set (h + 7) 0#32).length = img.us.length := List.length_set
    have hf6 : HalfCutF x.sb (x.img.us.getD (h + 6) 0#32).toNat ((img.us.set (h + 7) 0#32).getD (h + 6) 0#32).toNat :=
      by rw [show (img.us.set (h + 7) 0#32).getD (h + 6) 0#32 = x.img.us.getD (h + 6) 0#32 from (getD_set_ne32 (by omega)).trans hhigh6]; exact halfF_keep hc6
    have hf7 : HalfCutF x.sb (x.img.us.getD (h + 7) 0#32).toNat ((img.us.set (h + 7) 0#32).getD (h + 7) 0#32).toNat :=
      by rw [show (img.us.set (h + 7) 0#32).getD (h + 7) 0#32 = 0#32 from getD_set_self32 (by omega)]; exact halfF_zero hc7
    have hat3 : WordCutF x.sb (u64At x.img.us (h + 6)) (u64At (img.us.set (h + 7) 0#32) (h + 6)) :=
      ⟨by rw [u64At_low, u64At_low]; exact hf6, by rw [u64At_high, u64At_high]; exact hf7⟩
    have hinv' := ScanInv2.write_c3 (us' := (img.us.set (h + 7) 0#32)) hinv hok.1.wf2 hh2 hentv nm us1 hc hlen'
      (fun j _ h7 => getD_set_ne32 (Ne.symm h7)) (halfCut_of_F hf6) (halfCut_of_F hf7) hat3
    xcut (Cut2.c4 { img with us := (img.us.set (h + 7) 0#32) } g h v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv', hv, hlt, ⟨hnra, hnrc⟩, h4⟩
    · simp only [cutCells2, StoreCells2]
      (try rw [hrdi] at hm)
      first
        | exact hm
        | xsep hm
    · exact room_lt (by omega)
  ·
    rename_i c6 c7
    have hc6 : x.sb ≤ (x.img.us.getD (h + 6) 0#32).toNat := by
      have hc := c6
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth, hr9, hrdi, hhigh6] at hc
      have hb := (x.img.us.getD (h + 6) 0#32).isLt
      omega
    have hc7 : (x.img.us.getD (h + 7) 0#32).toNat < x.sb := by
      have hc := c7
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, hr9, hrdi] at hc
      rw [getD_set_ne32 (by omega)] at hc
      rw [hhigh7] at hc
      have hb := (x.img.us.getD (h + 7) 0#32).isLt
      omega
    have hlen' : (img.us.set (h + 6) 0#32).length = img.us.length := List.length_set
    have hf6 : HalfCutF x.sb (x.img.us.getD (h + 6) 0#32).toNat ((img.us.set (h + 6) 0#32).getD (h + 6) 0#32).toNat :=
      by rw [show (img.us.set (h + 6) 0#32).getD (h + 6) 0#32 = 0#32 from getD_set_self32 (by omega)]; exact halfF_zero hc6
    have hf7 : HalfCutF x.sb (x.img.us.getD (h + 7) 0#32).toNat ((img.us.set (h + 6) 0#32).getD (h + 7) 0#32).toNat :=
      by rw [show (img.us.set (h + 6) 0#32).getD (h + 7) 0#32 = x.img.us.getD (h + 7) 0#32 from (getD_set_ne32 (by omega)).trans hhigh7]; exact halfF_keep hc7
    have hat3 : WordCutF x.sb (u64At x.img.us (h + 6)) (u64At (img.us.set (h + 6) 0#32) (h + 6)) :=
      ⟨by rw [u64At_low, u64At_low]; exact hf6, by rw [u64At_high, u64At_high]; exact hf7⟩
    have hinv' := ScanInv2.write_c3 (us' := (img.us.set (h + 6) 0#32)) hinv hok.1.wf2 hh2 hentv nm us1 hc hlen'
      (fun j h6 _ => getD_set_ne32 (Ne.symm h6)) (halfCut_of_F hf6) (halfCut_of_F hf7) hat3
    xcut (Cut2.c4 { img with us := (img.us.set (h + 6) 0#32) } g h v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv', hv, hlt, ⟨hnra, hnrc⟩, h4⟩
    · simp only [cutCells2, StoreCells2]
      (try rw [hrdi] at hm)
      first
        | exact hm
        | xsep hm
    · exact room_lt (by omega)
  ·
    rename_i c6 c7
    have hc6 : x.sb ≤ (x.img.us.getD (h + 6) 0#32).toNat := by
      have hc := c6
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth, hr9, hrdi, hhigh6] at hc
      have hb := (x.img.us.getD (h + 6) 0#32).isLt
      omega
    have hc7 : x.sb ≤ (x.img.us.getD (h + 7) 0#32).toNat := by
      have hc := c7
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth, hr9, hrdi] at hc
      rw [getD_set_ne32 (by omega)] at hc
      rw [hhigh7] at hc
      have hb := (x.img.us.getD (h + 7) 0#32).isLt
      omega
    have hlen' : ((img.us.set (h + 6) 0#32).set (h + 7) 0#32).length = img.us.length := by simp only [List.length_set]
    have hf6 : HalfCutF x.sb (x.img.us.getD (h + 6) 0#32).toNat (((img.us.set (h + 6) 0#32).set (h + 7) 0#32).getD (h + 6) 0#32).toNat :=
      by rw [show ((img.us.set (h + 6) 0#32).set (h + 7) 0#32).getD (h + 6) 0#32 = 0#32 from (getD_set_ne32 (by omega)).trans (getD_set_self32 (by omega))]; exact halfF_zero hc6
    have hf7 : HalfCutF x.sb (x.img.us.getD (h + 7) 0#32).toNat (((img.us.set (h + 6) 0#32).set (h + 7) 0#32).getD (h + 7) 0#32).toNat :=
      by rw [show ((img.us.set (h + 6) 0#32).set (h + 7) 0#32).getD (h + 7) 0#32 = 0#32 from getD_set_self32 (by simp only [List.length_set]; omega)]; exact halfF_zero hc7
    have hat3 : WordCutF x.sb (u64At x.img.us (h + 6)) (u64At ((img.us.set (h + 6) 0#32).set (h + 7) 0#32) (h + 6)) :=
      ⟨by rw [u64At_low, u64At_low]; exact hf6, by rw [u64At_high, u64At_high]; exact hf7⟩
    have hinv' := ScanInv2.write_c3 (us' := ((img.us.set (h + 6) 0#32).set (h + 7) 0#32)) hinv hok.1.wf2 hh2 hentv nm us1 hc hlen'
      (fun j h6 h7 => (getD_set_ne32 (Ne.symm h7)).trans (getD_set_ne32 (Ne.symm h6))) (halfCut_of_F hf6) (halfCut_of_F hf7) hat3
    xcut (Cut2.c4 { img with us := ((img.us.set (h + 6) 0#32).set (h + 7) 0#32) } g h v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv', hv, hlt, ⟨hnra, hnrc⟩, h4⟩
    · simp only [cutCells2, StoreCells2]
      (try rw [hrdi] at hm)
      first
        | exact hm
        | xsep hm
    · exact room_lt (by omega)

end ConLecheX86.F2.Flush.Rehash
