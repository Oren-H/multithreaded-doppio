import ConLecheX86.F2.Flush.Rehash.Entry2
import ConLecheX86.F2.Store.FvrFacts2

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store.GenVar
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

local macro "hom" : tactic => `(tactic| ((try simp only [Handle] at *); omega))

/-- The high half of `u64At us j` is unit `j + 1`. -/
theorem u64At_high (us : List (BitVec 32)) (j : Nat) :
    (u64At us j).toNat / 2 ^ 32 = (us.getD (j + 1) 0).toNat := by
  unfold u64At
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (us.getD j 0).isLt, Nat.shiftLeft_eq]
  have h1 := (us.getD j 0).isLt
  omega

/-- A forced half is an allowed half. -/
theorem halfCut_of_F {sb a b : Nat} (h : HalfCutF sb a b) : HalfCut sb a b := by
  rcases Nat.lt_or_ge a sb with h1 | h1
  · exact Or.inl (h.2 h1)
  · exact Or.inr ⟨h.1 h1, h1⟩

/-- A 12-byte node is three words. -/
theorem words_of_small {v : Node} (hs : v.small = true) : v.words = 3 := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_) <;> simp_all [Node.small, Node.words]

theorem units_ge_three (v : Node) : 3 ≤ v.units := by
  unfold Node.units; split
  · exact Nat.le_refl 3
  · have := gen_two_le_words v; omega

theorem units_ge_four {v : Node} (hs : v.small = false) : 4 ≤ v.units := by
  rw [units_not_small hs]; have := gen_two_le_words v; omega

theorem small_false_of_words {v : Node} (hw : v.words ≠ 3) : v.small = false := by
  cases hs : v.small
  · rfl
  · exact absurd (words_of_small hs) hw

theorem units_of_key3 {v : Node} (hk : genKey3 v = true) : v.units = 8 := by
  have hw := genKey3_words hk
  rw [units_not_small (small_false_of_words (by omega)), hw]

theorem small_false_of_var {v : Node} (hv : genVar v = true) : v.small = false := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_) <;> simp_all [Node.small, genVar]

theorem small_false_of_fixed {v : Node} (hv : genFixed v = true) : v.small = false := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_) <;> simp_all [Node.small, genFixed]

theorem units_name (nm : NodeN) : 6 ≤ (Node.n nm).units := by
  cases nm <;> simp [Node.units, Node.small, Node.words]

theorem units_big {n : Nat} (hn : 2 ^ 64 ≤ n) : 8 ≤ (Node.e (.natLit n)).units := by
  have := gen_big_words hn
  rw [units_not_small rfl]; omega

theorem chunk_in {v : Node} (hv : genVar v = true) {j : Nat} (hj : j < (genKeyWords v).length) :
    2 * (genOff v + 1 + j) + 2 ≤ v.units := by
  have := gen_chunk_span hv
  rw [units_not_small (small_false_of_var hv)]; omega

/-! ## What the fields read -/

/-- **`FieldsOK2` reads only units inside the node.** -/
theorem FieldsOK2.congr_in {us us' : List (BitVec 32)} {h : Nat} {v : Node}
    (heq : ∀ c, c < v.units → us'.getD (h + c) 0 = us.getD (h + c) 0) (hf : FieldsOK2 us h v) :
    FieldsOK2 us' h v := by
  have hu : ∀ c, c + 1 < v.units → u64At us' (h + c) = u64At us (h + c) := fun c hc =>
    u64At_congr (heq c (by omega)) (by rw [Nat.add_assoc]; exact heq (c + 1) hc)
  cases v with
  | e e =>
    cases e with
    | bvar i => simp only [FieldsOK2] at hf ⊢; rw [hu 2 (by simp [Node.units, Node.small, Node.words])]; exact hf
    | fvar i ty => simp only [FieldsOK2] at hf ⊢; rw [hu 2 (by simp [Node.units, Node.small, Node.words])]; exact hf
    | sort u => simp only [FieldsOK2] at hf ⊢; rw [hu 2 (by simp [Node.units, Node.small, Node.words])]; exact hf
    | const n us0 => simp only [FieldsOK2] at hf ⊢; rw [hu 2 (by simp [Node.units, Node.small, Node.words])]; exact hf
    | app f a => simp only [FieldsOK2] at hf ⊢; rw [heq 1 (by simp [Node.units, Node.small, Node.words]), heq 2 (by simp [Node.units, Node.small, Node.words])]; exact hf
    | lam f a => simp only [FieldsOK2] at hf ⊢; rw [heq 1 (by simp [Node.units, Node.small, Node.words]), heq 2 (by simp [Node.units, Node.small, Node.words])]; exact hf
    | forallE f a => simp only [FieldsOK2] at hf ⊢; rw [heq 1 (by simp [Node.units, Node.small, Node.words]), heq 2 (by simp [Node.units, Node.small, Node.words])]; exact hf
    | letE t w b => simp only [FieldsOK2] at hf ⊢; rw [hu 2 (by simp [Node.units, Node.small, Node.words]), hu 6 (by simp [Node.units, Node.small, Node.words])]; exact hf
    | natLit n =>
      simp only [FieldsOK2] at hf ⊢
      intro hn
      have h6 : 6 ≤ (Node.e (.natLit n)).units := units_ge_six_e rfl
      rw [hu 2 (by omega)]; exact hf hn
    | strLit x => simp only [FieldsOK2] at hf ⊢; rw [hu 2 (by simp [Node.units, Node.small, Node.words])]; exact hf
    | proj sn i e => simp only [FieldsOK2] at hf ⊢; rw [hu 2 (by simp [Node.units, Node.small, Node.words]), hu 6 (by simp [Node.units, Node.small, Node.words])]; exact hf
  | l l =>
    cases l with
    | zero => exact hf
    | succ u => simp only [FieldsOK2] at hf ⊢; rw [hu 2 (by simp [Node.units, Node.small, Node.words])]; exact hf
    | max u w => simp only [FieldsOK2] at hf ⊢; rw [hu 2 (by simp [Node.units, Node.small, Node.words])]; exact hf
    | imax u w => simp only [FieldsOK2] at hf ⊢; rw [hu 2 (by simp [Node.units, Node.small, Node.words])]; exact hf
    | param n => simp only [FieldsOK2] at hf ⊢; rw [hu 2 (by simp [Node.units, Node.small, Node.words])]; exact hf
  | ls hs =>
    simp only [FieldsOK2] at hf ⊢
    have hU : (Node.ls hs).units = 2 * (2 + (hs.length + 1) / 2) := rfl
    refine ⟨by rw [hu 2 (by omega)]; exact hf.1, ?_⟩
    intro i hi
    rw [show h + 4 + i = h + (4 + i) by omega, heq (4 + i) (by omega), ← show h + 4 + i = h + (4 + i) by omega]
    exact hf.2 i hi
  | n nm =>
    cases nm with
    | anonymous => exact hf
    | str p x => simp only [FieldsOK2] at hf ⊢; rw [hu 2 (by simp [Node.units, Node.small, Node.words])]; exact hf
    | num p k => simp only [FieldsOK2] at hf ⊢; rw [hu 2 (by simp [Node.units, Node.small, Node.words]), hu 6 (by simp [Node.units, Node.small, Node.words])]; exact hf
  | s x =>
    simp only [FieldsOK2] at hf ⊢
    have hU : (Node.s x).units = 2 * (2 + (x.utf8ByteSize + 7) / 8) := rfl
    refine ⟨by rw [hu 2 (by omega)]; exact hf.1, ?_⟩
    intro j hj
    rw [show h + 4 + 2 * j = h + (4 + 2 * j) by omega, hu (4 + 2 * j) (by omega),
      ← show h + 4 + 2 * j = h + (4 + 2 * j) by omega]
    exact hf.2 j hj
  | bs x =>
    simp only [FieldsOK2] at hf ⊢
    have hU : (Node.bs x).units = 2 * (2 + (x.size + 7) / 8) := rfl
    refine ⟨by rw [hu 2 (by omega)]; exact hf.1, ?_⟩
    intro j hj
    rw [show h + 4 + 2 * j = h + (4 + 2 * j) by omega, hu (4 + 2 * j) (by omega),
      ← show h + 4 + 2 * j = h + (4 + 2 * j) by omega]
    exact hf.2 j hj

/-- **An expression or level node's fields do not read units `h + 4`, `h + 5`.** -/
theorem FieldsOK2.congr_off45 {us us' : List (BitVec 32)} {h : Nat} {v : Node}
    (hv : (∃ n, v = .e n) ∨ (∃ l, v = .l l))
    (heq : ∀ j, j ≠ h + 4 → j ≠ h + 5 → us'.getD j 0 = us.getD j 0) (hf : FieldsOK2 us h v) :
    FieldsOK2 us' h v := by
  have hg1 : us'.getD (h + 1) 0 = us.getD (h + 1) 0 := heq _ (by omega) (by omega)
  have hg2 : us'.getD (h + 2) 0 = us.getD (h + 2) 0 := heq _ (by omega) (by omega)
  have hu2 : u64At us' (h + 2) = u64At us (h + 2) :=
    u64At_congr hg2 (heq _ (by omega) (by omega))
  have hu6 : u64At us' (h + 6) = u64At us (h + 6) :=
    u64At_congr (heq _ (by omega) (by omega)) (heq _ (by omega) (by omega))
  rcases hv with ⟨n, rfl⟩ | ⟨l, rfl⟩
  · cases n <;> simp only [FieldsOK2, hg1, hg2, hu2, hu6] at hf ⊢ <;> exact hf
  · cases l <;> simp only [FieldsOK2, hu2] at hf ⊢ <;> exact hf

/-- **The arena cut moves over the first six units of a node that is not 12 bytes**, units `h + 4`, `h + 5`
decided (written to 0 or kept) as `HalfCutF` says, every other unit as it was. -/
theorem ArenaCut2.widen_big {st : Store} {sb h : Nat} {us0 us us' : List (BitVec 32)} {ent : Entry}
    (hwf : st.WF2) (hA : ArenaCut2 (cutTo st h) h sb us0 us)
    (hbelow : ∀ (q : Handle) (e : Entry), st.nodes[q]? = some e → q < h → q + e.node.units ≤ h)
    (hent : st.nodes[h]? = some ent) (hu6 : 6 ≤ ent.node.units) (hns : ent.node.small = false)
    (hlen : us'.length = us.length)
    (hkeep : ∀ j, j ≠ h + 4 → j ≠ h + 5 → us'.getD j 0 = us.getD j 0)
    (hf4 : HalfCutF sb (us0.getD (h + 4) 0).toNat (us'.getD (h + 4) 0).toNat)
    (hf5 : HalfCutF sb (us0.getD (h + 5) 0).toNat (us'.getD (h + 5) 0).toNat)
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
      · rw [e4]; exact halfCut_of_F hf4
      · by_cases e5 : j = h + 5
        · rw [e5]; exact halfCut_of_F hf5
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
theorem ScanInv2.write_big {st : Store} {sb h : Nat} {img0 img : StoreImg2} {g0 g : GenImg} {ent : Entry}
    {us' : List (BitVec 32)}
    (hs : ScanInv2 st sb h h img0 img g0 g) (hwf : st.WF2) (hh2 : 2 ≤ h)
    (hent : st.nodes[h]? = some ent) (hu6 : 6 ≤ ent.node.units) (hns : ent.node.small = false)
    (hlen : us'.length = img.us.length)
    (hkeep : ∀ j, j ≠ h + 4 → j ≠ h + 5 → us'.getD j 0 = img.us.getD j 0)
    (hf4 : HalfCutF sb (img0.us.getD (h + 4) 0).toNat (us'.getD (h + 4) 0).toNat)
    (hf5 : HalfCutF sb (img0.us.getD (h + 5) 0).toNat (us'.getD (h + 5) 0).toNat)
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
      arena := ArenaCut2.widen_big hwf hs.arena hs.below hent hu6 hns hlen hkeep hf4 hf5 hnm hvar hat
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

end ConLecheX86.F2.Flush.Rehash
