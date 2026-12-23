import ConLecheX86.F2.Store.Tag2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Roots.ViewE

theorem entry_of_viewE {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .e v := by
  unfold Store.viewE? Store.node? at hv
  cases hn : st.nodes[h]? with
  | none => simp [hn] at hv
  | some ent =>
    simp only [hn, Option.map_some] at hv
    refine ⟨ent, rfl, ?_⟩
    revert hv
    cases ent.node <;> simp

theorem entry_of_viewLs {st : Store} {h : Handle} {l : List Handle} (hv : st.viewLs? h = some l) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .ls l := by
  unfold Store.viewLs? Store.node? at hv
  cases hn : st.nodes[h]? with
  | none => simp [hn] at hv
  | some ent =>
    simp only [hn, Option.map_some] at hv
    refine ⟨ent, rfl, ?_⟩
    revert hv
    cases ent.node <;> simp

/-- A live expression node's units stand for its fields. -/
theorem fields_of_view2 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {e : NodeE}
    (hv : st.viewE? h = some e) : FieldsOK2 us h (.e e) := by
  obtain ⟨ent, hn, he⟩ := entry_of_viewE hv
  have := (har.node h ent hn).2
  rw [he] at this
  exact this

/-- The low byte of a live expression node's first unit is its tag. -/
theorem tag_word2 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {e : NodeE}
    (hv : st.viewE? h = some e) : (us.getD h 0).toNat % 256 = tagOf (.e e) := by
  obtain ⟨ent, hn, he⟩ := entry_of_viewE hv
  have := har.tag_byte hn
  rw [he] at this
  exact this

/-- The tag as the byte the code compares (`movzbl`). -/
theorem tag8_2 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {e : NodeE}
    (hv : st.viewE? h = some e) : BitVec.setWidth 8 (us.getD h 0) = BitVec.ofNat 8 (tagOf (.e e)) := by
  have ht := tag_word2 har hv
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ← ht]
  omega

/-- A live expression node lies inside the arena's units, above the two zero units. -/
theorem viewE_span2 {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Handle}
    {v : NodeE} (hv : st.viewE? h = some v) : 2 ≤ h ∧ h + (Node.e v).units ≤ us.length := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
  obtain ⟨h1, h2⟩ := hwf.span h ent he
  rw [hn] at h2
  rw [har.len]
  exact ⟨h1, Nat.le_trans h2 hwf.top_le⟩

theorem lsnode2 {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Handle}
    {ls : List Handle} (hv : st.viewLs? h = some ls) :
    u64At us (h + 2) = BitVec.ofNat 64 ls.length ∧
      (∀ i (hi : i < ls.length), (us.getD (h + 4 + i) 0).toNat = ls[i]) ∧
      h + 4 + ls.length ≤ us.length ∧ ls.length < 2 ^ 32 ∧ 2 ≤ h := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewLs hv
  have hfl := (har.node h ent he).2
  rw [hn] at hfl
  obtain ⟨h1, h2⟩ := hwf.span h ent he
  rw [hn] at h2
  have hfit := hwf.fits h ent he
  rw [hn] at hfit
  have hcap := hwf.top_le
  rw [← har.len] at hcap
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at h2
  simp only [Node.fits, decide_eq_true_eq] at hfit
  exact ⟨hfl.1, hfl.2, by simp only [Handle] at *; omega, hfit, h1⟩

end ConLecheX86.F2.Roots.ViewE
