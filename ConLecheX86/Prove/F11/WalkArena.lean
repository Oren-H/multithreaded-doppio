import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.M1.LinkBase
import ConLecheX86.M1.LinkInternAux
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.Prove.Walk.Memo

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11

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

theorem node_of_viewE {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    st.node? h = some (.e v) := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
  unfold Store.node?; rw [he]; simp [hn]

/-- An expression node has 3 words or more (R0's footprint). -/
theorem words_e_ge (v : NodeE) : 3 ≤ (Node.e v).words := by
  cases v <;> simp only [Node.words] <;> (try split) <;> omega

/-- An expression node lies inside the arena: its 3 first words are words of `ws`, and it is not word 0. -/
theorem viewE_span {st : Store} {ws : List (BitVec 64)} (hwf : st.WF) (har : ArenaOK st ws) {h : Handle}
    {v : NodeE} (hv : st.viewE? h = some v) : 1 ≤ h ∧ h + (Node.e v).words ≤ ws.length := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
  obtain ⟨h1, h2⟩ := hwf.span h ent he
  rw [hn] at h2
  rw [har.len]
  exact ⟨h1, Nat.le_trans h2 hwf.top_le⟩

/-- The header word of an expression node: its tag byte. -/
theorem viewE_tag {st : Store} {ws : List (BitVec 64)} (har : ArenaOK st ws) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : (ws.getD h 0).toNat % 256 = tagOf (.e v) := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
  have := (har.node h ent he).1.tag
  rw [hn] at this
  simpa [fld] using this

/-- The fields of an expression node. -/
theorem viewE_fields {st : Store} {ws : List (BitVec 64)} (har : ArenaOK st ws) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : FieldsOK ws h (.e v) := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
  have := (har.node h ent he).2
  rwa [hn] at this

/-- A child the walks enter is an expression node at least 3 words below its parent. -/
theorem viewE_child {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    {c : Handle} (hc : c ∈ (Node.e v).kids) (hce : (st.viewE? c).isSome) : c + 3 ≤ h := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hce
  obtain ⟨entc, hec, hnc⟩ := entry_of_viewE hw
  obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
  have hlt : c < h := hwf.kids_lt (node_of_viewE hv) c hc
  have ha := hwf.apart c entc h ent hec he hlt
  rw [hnc] at ha
  exact Nat.le_trans (Nat.add_le_add_left (words_e_ge w) c) ha

theorem viewE_of_decodeE {st : Store} {c : Handle} (hd : (st.decodeE c).isSome) : (st.viewE? c).isSome := by
  rw [Store.decodeE.eq_def] at hd
  cases hc : st.viewE? c with
  | none => rw [hc] at hd; simp at hd
  | some _ => rfl

theorem opt2_isSome_iff {α β γ : Type} (f : α → β → γ) (a : Option α) (b : Option β) :
    (opt2 f a b).isSome ↔ a.isSome ∧ b.isSome := by
  cases a <;> cases b <;> simp [opt2]

theorem opt3_isSome_iff {α β γ δ : Type} (f : α → β → γ → δ) (a : Option α) (b : Option β) (c : Option γ) :
    (opt3 f a b c).isSome ↔ a.isSome ∧ b.isSome ∧ c.isSome := by
  cases a <;> cases b <;> cases c <;> simp [opt3]

/-- The two expression children of an `app`, `lam` or `forallE` node: expression nodes, 3 words below. -/
theorem echild2 {st : Store} (hwf : st.WF) {h f a : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hk : v = .app f a ∨ v = .lam f a ∨ v = .forallE f a) :
    (st.viewE? f).isSome ∧ (st.viewE? a).isSome ∧ f + 3 ≤ h ∧ a + 3 ≤ h := by
  have hd := Link.decodeE_isSome_of_view hwf hv
  rw [Link.decodeE_of_view hwf hv] at hd
  have hfa : (st.decodeE f).isSome ∧ (st.decodeE a).isSome := by
    rcases hk with rfl | rfl | rfl <;> exact (opt2_isSome_iff _ _ _).1 hd
  have hf := viewE_of_decodeE hfa.1
  have ha := viewE_of_decodeE hfa.2
  have hmf : f ∈ (Node.e v).kids := by rcases hk with rfl | rfl | rfl <;> simp [Node.kids]
  have hma : a ∈ (Node.e v).kids := by rcases hk with rfl | rfl | rfl <;> simp [Node.kids]
  exact ⟨hf, ha, viewE_child hwf hv hmf hf, viewE_child hwf hv hma ha⟩

/-- The three expression children of a `letE` node. -/
theorem echild3 {st : Store} (hwf : st.WF) {h t w b : Handle} (hv : st.viewE? h = some (.letE t w b)) :
    (st.viewE? t).isSome ∧ (st.viewE? w).isSome ∧ (st.viewE? b).isSome ∧ t + 3 ≤ h ∧ w + 3 ≤ h ∧ b + 3 ≤ h := by
  have hd := Link.decodeE_isSome_of_view hwf hv
  rw [Link.decodeE_of_view hwf hv] at hd
  obtain ⟨h1, h2, h3⟩ := (opt3_isSome_iff _ _ _ _).1 hd
  have e1 := viewE_of_decodeE h1
  have e2 := viewE_of_decodeE h2
  have e3 := viewE_of_decodeE h3
  exact ⟨e1, e2, e3, viewE_child hwf hv (by simp [Node.kids]) e1, viewE_child hwf hv (by simp [Node.kids]) e2,
    viewE_child hwf hv (by simp [Node.kids]) e3⟩

/-- The expression child of a `proj` node. -/
theorem echildP {st : Store} (hwf : st.WF) {h sn x : Handle} {i : Nat} (hv : st.viewE? h = some (.proj sn i x)) :
    (st.viewE? x).isSome ∧ x + 3 ≤ h := by
  have hd := Link.decodeE_isSome_of_view hwf hv
  rw [Link.decodeE_of_view hwf hv] at hd
  have e1 := viewE_of_decodeE ((opt2_isSome_iff _ _ _).1 hd).2
  exact ⟨e1, viewE_child hwf hv (by simp [Node.kids]) e1⟩

/-- The expression child (the annotation) of an `fvar` node. -/
theorem echildF {st : Store} (hwf : st.WF) {h ty : Handle} {i : Nat} (hv : st.viewE? h = some (.fvar i ty)) :
    (st.viewE? ty).isSome ∧ ty + 3 ≤ h := by
  have hd := Link.decodeE_isSome_of_view hwf hv
  rw [Link.decodeE_of_view hwf hv] at hd
  have e1 := viewE_of_decodeE (by simpa using hd)
  exact ⟨e1, viewE_child hwf hv (by simp [Node.kids]) e1⟩

/-- The mask `-16` clears the low four bits. -/
theorem and_m16_toNat' (y : BitVec 64) : (y &&& 18446744073709551600#64).toNat = 16 * (y.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551600#64).toNat = (2 ^ 60 - 1) <<< 4 := by decide
  rw [hm, ConLecheX86.Prove.Store.and_mask]
  have := y.isLt
  omega

/-- **The text's slot offset** `((key * HC) >> 44) & -16` is `16 * slotOf key`. -/
theorem slot_off (key : BitVec 64) :
    ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64) =
      BitVec.ofNat 64 (16 * ConLecheX86.Prove.Walk.slotOf key) := by
  apply BitVec.eq_of_toNat_eq
  have hs := ConLecheX86.Prove.Walk.slotOf_lt key
  rw [and_m16_toNat', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  unfold ConLecheX86.Prove.Walk.slotOf ConLecheX86.Prove.Walk.WHC
  rw [BitVec.mul_comm, Nat.div_div_eq_div_mul]
  unfold ConLecheX86.Prove.Walk.slotOf ConLecheX86.Prove.Walk.WHC at hs
  rw [BitVec.mul_comm] at hs
  simp only [ConLecheX86.Prove.Walk.kSlots] at hs
  omega

end ConLecheX86.Prove.F11
