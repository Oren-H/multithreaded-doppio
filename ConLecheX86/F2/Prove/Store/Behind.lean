import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.F2.Prove.Store.MkApp2Kids

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.Behind

theorem node_of_entry {st : Store} {h : Handle} {e : Entry} (he : st.nodes[h]? = some e) : st.node? h = some e.node := by
  unfold Store.node?; rw [he]; rfl

/-- A node whose tag is 5 is an application. -/
theorem app_of_tag {v : Node} (h : tagOf v = 5) : ∃ f a, v = .e (.app f a) := by
  cases v with
  | e w => cases w <;> simp_all [tagOf]
  | l w => cases w <;> simp_all [tagOf]
  | n w => cases w <;> simp_all [tagOf]
  | ls w => simp_all [tagOf]
  | s w => simp_all [tagOf]
  | bs w => simp_all [tagOf]

/-- A node whose tag is 5, 6 or 7 has 3 units. -/
theorem small_of_tag {v : Node} (h : 5 ≤ tagOf v ∧ tagOf v ≤ 7) : v.small = true := by
  cases v with
  | e w => cases w <;> simp_all [tagOf, Node.small]
  | l w => cases w <;> simp_all [tagOf]
  | n w => cases w <;> simp_all [tagOf]
  | ls w => simp_all [tagOf]
  | s w => simp_all [tagOf]
  | bs w => simp_all [tagOf]

/-- A node of 3 units has tag 5, 6 or 7. -/
theorem tag_of_small {v : Node} (h : v.small = true) : 5 ≤ tagOf v ∧ tagOf v ≤ 7 := by
  cases v with
  | e w => cases w <;> first | (simp [tagOf]; done) | exact absurd h (by simp [Node.small])
  | _ => exact absurd h (by simp [Node.small])

theorem units_ge (v : Node) : 3 ≤ v.units := by
  unfold Node.units; split
  · omega
  · have := two_le_words v; omega

/-- An expression node that has not 3 units has at least 6. -/
theorem units_expr {v : NodeE} (h : (Node.e v).small = false) : 6 ≤ (Node.e v).units := by
  unfold Node.units; rw [h]
  have : 3 ≤ (Node.e v).words := by
    cases v with
    | natLit n => simp only [Node.words]; split <;> omega
    | _ => simp [Node.words]
  simp only [Bool.false_eq_true, if_false]; omega

/-- A decodable expression's entry. -/
theorem entry_of_decodeE {st : Store} {h : Nat} (hd : (st.decodeE h).isSome) :
    ∃ (ent : Entry) (v : NodeE), st.nodes[h]? = some ent ∧ ent.node = .e v := by
  obtain ⟨v, hv⟩ := live_of_decodeE hd
  obtain ⟨ent, hent, he⟩ := node?_eq_some hv
  exact ⟨ent, v, hent, he⟩

/-- The younger child's entry. -/
theorem entry_max {st : Store} {f a : Nat} (hf : (st.decodeE f).isSome) (ha : (st.decodeE a).isSome) :
    ∃ (ent : Entry) (v : NodeE), st.nodes[max f a]? = some ent ∧ ent.node = .e v := by
  rcases Nat.le_total f a with h | h
  · rw [Nat.max_eq_right h]; exact entry_of_decodeE ha
  · rw [Nat.max_eq_left h]; exact entry_of_decodeE hf

/-! ## The three kinds of nodes with two children and 3 units -/

/-- What the look-ups use of a kind of node with two children: its tag, its children, its two units. -/
structure Two (mk : Handle → Handle → NodeE) (t : Nat) : Prop where
  range : 5 ≤ t ∧ t ≤ 7
  tag : ∀ f a, tagOf (.e (mk f a)) = t
  kids : ∀ f a, f ∈ (Node.e (mk f a)).kids ∧ a ∈ (Node.e (mk f a)).kids
  fields : ∀ (us : List (BitVec 32)) (h f a : Nat), FieldsOK2 us h (.e (mk f a)) ↔
    (us.getD (h + 1) 0 = BitVec.ofNat 32 f ∧ us.getD (h + 2) 0 = BitVec.ofNat 32 a)
  only : ∀ v : Node, tagOf v = t → ∃ f a, v = .e (mk f a)

theorem two_app : Two .app 5 where
  range := by omega
  tag _ _ := rfl
  kids f a := by simp [Node.kids]
  fields _ _ _ _ := Iff.rfl
  only _ h := app_of_tag h

theorem two_lam : Two .lam 6 where
  range := by omega
  tag _ _ := rfl
  kids f a := by simp [Node.kids]
  fields _ _ _ _ := Iff.rfl
  only v h := by
    cases v with
    | e w => cases w <;> simp_all [tagOf]
    | l w => cases w <;> simp_all [tagOf]
    | n w => cases w <;> simp_all [tagOf]
    | ls w => simp_all [tagOf]
    | s w => simp_all [tagOf]
    | bs w => simp_all [tagOf]

theorem two_pi : Two .forallE 7 where
  range := by omega
  tag _ _ := rfl
  kids f a := by simp [Node.kids]
  fields _ _ _ _ := Iff.rfl
  only v h := by
    cases v with
    | e w => cases w <;> simp_all [tagOf]
    | l w => cases w <;> simp_all [tagOf]
    | n w => cases w <;> simp_all [tagOf]
    | ls w => simp_all [tagOf]
    | s w => simp_all [tagOf]
    | bs w => simp_all [tagOf]

/-- A node with the children `f` and `a` stands behind both. -/
theorem two_after {mk : Handle → Handle → NodeE} {t : Nat} (h2 : Two mk t) {st : Store} (hwf : st.WF2) {f a h : Nat}
    (hn : st.node? h = some (.e (mk f a))) : f < h ∧ a < h := by
  have := hwf.toWF.kids_lt hn
  exact ⟨this f (h2.kids f a).1, this a (h2.kids f a).2⟩

/-! ## The two tags as the text tests them -/

/-- `movl %eax, %ecx; cmpl %ebx, %ecx; cmovbl %ebx, %ecx`: the younger of two handles. -/
theorem max_reg {x y : BitVec 64} {f a : Nat} (hx : x.toNat = a) (hy : y.toNat = f) (hf : f < 2 ^ 32) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (if (BitVec.setWidth 32 x).ult (BitVec.setWidth 32 y) = true then BitVec.setWidth 32 y
      else BitVec.setWidth 32 x)).toNat = max f a := by
  have e1 : (BitVec.setWidth 32 x).toNat = a := by rw [BitVec.toNat_setWidth, hx]; exact Nat.mod_eq_of_lt ha
  have e2 : (BitVec.setWidth 32 y).toNat = f := by rw [BitVec.toNat_setWidth, hy]; exact Nat.mod_eq_of_lt hf
  have h : (BitVec.setWidth 32 x).ult (BitVec.setWidth 32 y) = decide (a < f) := by simp only [BitVec.ult, e1, e2]
  rw [h]
  by_cases hc : a < f
  · rw [if_pos (by simpa using hc), BitVec.toNat_setWidth, e2]; omega
  · rw [if_neg (by simpa using hc), BitVec.toNat_setWidth, e1]; omega

/-- `movzbl -12(.., rcx, 4)` with `rcx = y + 3` reads the first byte of the unit `y`. -/
theorem unit_back {M : BitVec 64} {y : Nat} (hM : M.toNat = y) (hy : y < 2 ^ 32) :
    ((M + 3#64) * 4#64 - 12#64).toNat / 4 = y := by
  simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, hM]; omega

/-- `subl $5, %eax; cmpl $2, %eax; ja`: not taken exactly for the tags 5, 6 and 7. -/
theorem tag_range (u : BitVec 32) : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 u) - 5#32) =
    !decide (5 ≤ u.toNat % 256 ∧ u.toNat % 256 ≤ 7) := by
  have h : (BitVec.setWidth 32 (BitVec.setWidth 8 u)).toNat = u.toNat % 256 := by
    simp only [BitVec.toNat_setWidth]; omega
  have h2 : (BitVec.setWidth 32 (BitVec.setWidth 8 u) - 5#32).toNat = (2 ^ 32 - 5 + u.toNat % 256) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, h]; rfl
  simp only [BitVec.ult, h2, BitVec.toNat_ofNat]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- `cmpb $5`: the tag of an application. -/
theorem tag_five {u : BitVec 32} : BitVec.setWidth 8 u = 5#8 ↔ u.toNat % 256 = 5 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] using this
  · intro h
    apply BitVec.eq_of_toNat_eq
    simpa only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] using h

variable {st : Store} {img : StoreImg2}

/-- **The arena ends right behind `y`**: no node of the store has the children `f` and `a`. -/
theorem behind_none_of {mk : Handle → Handle → NodeE} {t : Nat} (h2 : Two mk t) (hok : StoreImgOK2 st img) {f a : Nat} (hf : (st.decodeE f).isSome) (ha : (st.decodeE a).isSome)
    (htop : max f a + 3 = img.top) : ∀ h, st.node? h ≠ some (.e (mk f a)) := by
  intro h hn
  obtain ⟨g1, g2⟩ := two_after h2 hok.wf2 hn
  obtain ⟨eh, heh, hev⟩ := node?_eq_some hn
  obtain ⟨ey, vy, hey, hvy⟩ := entry_max hf ha
  have h3 : max f a < h := Nat.max_lt.mpr ⟨g1, g2⟩
  have h4 := hok.wf2.apart _ _ _ _ hey heh h3
  have h5 := (hok.wf2.span _ _ heh).2
  have h6 := units_ge ey.node
  have h7 := units_ge eh.node
  rw [hok.top] at htop
  simp only [Handle] at h4 h5
  omega

/-- **The arena ends right behind `y`**: no node of the store is `app f a`. -/
theorem behind_none (hok : StoreImgOK2 st img) {f a : Nat} (hf : (st.decodeE f).isSome) (ha : (st.decodeE a).isSome)
    (htop : max f a + 3 = img.top) : ∀ h, st.node? h ≠ some (.e (.app f a)) := behind_none_of two_app hok hf ha htop

/-- **The eight bytes behind `y`'s first three units may be read.** -/
theorem behind_read (hok : StoreImgOK2 st img) {f a : Nat} (hf : (st.decodeE f).isSome)
    (ha : (st.decodeE a).isSome) (hne : max f a + 3 ≠ img.top) : max f a + 6 ≤ img.us.length := by
  obtain ⟨ey, vy, hey, hvy⟩ := entry_max hf ha
  have h1 := (hok.wf2.span _ _ hey).2
  have h2 := hok.wf2.top_le
  have h3 := hok.arena.len
  rw [hok.top] at hne
  simp only [Handle] at h1
  cases hs : ey.node.small with
  | true =>
    have h4 := units_ge ey.node
    exact (hok.behind.three _ _ (node_of_entry hey) hs (by simp only [Handle]; omega)).1
  | false =>
    have h4 : 6 ≤ ey.node.units := by rw [hvy] at hs ⊢; exact units_expr hs
    omega

/-- **A hit behind the younger child**: `y`'s tag is 5, 6 or 7, the tag behind it is the
kind's, the two units there are `f` and `a`: the node stands there. -/
theorem behind_hit_of {mk : Handle → Handle → NodeE} {t : Nat} (h2t : Two mk t) (hok : StoreImgOK2 st img) {f a : Nat} (hf : (st.decodeE f).isSome)
    (ha : (st.decodeE a).isSome) (hne : max f a + 3 ≠ img.top)
    (hy7 : 5 ≤ (img.us.getD (max f a) 0).toNat % 256 ∧ (img.us.getD (max f a) 0).toNat % 256 ≤ 7)
    (h5 : (img.us.getD (max f a + 3) 0).toNat % 256 = t)
    (h1 : img.us.getD (max f a + 3 + 1) 0 = BitVec.ofNat 32 f) (h2 : img.us.getD (max f a + 3 + 2) 0 = BitVec.ofNat 32 a) :
    st.node? (max f a + 3) = some (.e (mk f a)) := by
  have hf32 := (MkApp.kid_facts2 hok hf).2.2
  have ha32 := (MkApp.kid_facts2 hok ha).2.2
  obtain ⟨ey, vy, hey, hvy⟩ := entry_max hf ha
  rw [hok.arena.tag_byte hey] at hy7
  have hs := small_of_tag hy7
  have h3 := (hok.wf2.span _ _ hey).2
  have h4 := units_ge ey.node
  rw [hok.top] at hne
  simp only [Handle] at h3
  obtain ⟨-, ⟨w, hw⟩ | h0⟩ := hok.behind.three _ _ (node_of_entry hey) hs (by simp only [Handle]; omega)
  · obtain ⟨e', he', -⟩ := node?_eq_some hw
    have ht := hok.arena.tag_byte he'
    rw [h5] at ht
    obtain ⟨f1, a1, hv⟩ := h2t.only _ ht.symm
    have hfo := (hok.arena.node _ _ he').2
    rw [hv] at hfo
    obtain ⟨g1, g2⟩ := (h2t.fields _ _ _ _).mp hfo
    have hn : st.node? (max f a + 3) = some (.e (mk f1 a1)) := by rw [← hv]; exact node_of_entry he'
    obtain ⟨l1, l2⟩ := two_after h2t hok.wf2 hn
    have hx : max f a + 3 < 2 ^ 32 := by
      have h6 := (hok.wf2.span _ _ he').2
      have h7 := units_ge e'.node
      have h8 := hok.wf2.top_le
      have h9 := hok.wf2.cap_le
      simp only [Handle] at h6
      omega
    have ef : f1 = f := by
      have := congrArg BitVec.toNat (g1.symm.trans h1)
      simp only [BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hf32] at this
    have ea : a1 = a := by
      have := congrArg BitVec.toNat (g2.symm.trans h2)
      simp only [BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha32] at this
    subst ef; subst ea
    exact hn
  · have := h2t.range; omega

/-- **A hit behind the younger child**: `y`'s tag is 5, 6 or 7, the tag behind it is 5, the two units there are `f` and `a`. -/
theorem behind_hit (hok : StoreImgOK2 st img) {f a : Nat} (hf : (st.decodeE f).isSome)
    (ha : (st.decodeE a).isSome) (hne : max f a + 3 ≠ img.top)
    (hy7 : 5 ≤ (img.us.getD (max f a) 0).toNat % 256 ∧ (img.us.getD (max f a) 0).toNat % 256 ≤ 7)
    (h5 : (img.us.getD (max f a + 3) 0).toNat % 256 = 5)
    (h1 : img.us.getD (max f a + 3 + 1) 0 = BitVec.ofNat 32 f) (h2 : img.us.getD (max f a + 3 + 2) 0 = BitVec.ofNat 32 a) :
    st.mkApp2 f a = some (max f a + 3, st) :=
  mkApp2_hit hok.wf (behind_hit_of two_app hok hf ha hne hy7 h5 h1 h2)

/-- **No hit behind the younger child**: a node that stands there passes all the tests, so where one fails it is not
the node with the children `f` and `a`. -/
theorem behind_miss_of {mk : Handle → Handle → NodeE} {t : Nat} (h2t : Two mk t) (hok : StoreImgOK2 st img) {f a : Nat} (hf : (st.decodeE f).isSome) (ha : (st.decodeE a).isSome)
    (hno : ¬ ((5 ≤ (img.us.getD (max f a) 0).toNat % 256 ∧ (img.us.getD (max f a) 0).toNat % 256 ≤ 7) ∧
      (img.us.getD (max f a + 3) 0).toNat % 256 = t ∧
      img.us.getD (max f a + 3 + 1) 0 = BitVec.ofNat 32 f ∧ img.us.getD (max f a + 3 + 2) 0 = BitVec.ofNat 32 a)) :
    st.node? (max f a + 3) ≠ some (.e (mk f a)) := by
  intro hn
  obtain ⟨e', he', hev⟩ := node?_eq_some hn
  obtain ⟨ey, vy, hey, hvy⟩ := entry_max hf ha
  refine hno ⟨?_, ?_, ?_⟩
  · rw [hok.arena.tag_byte hey]
    have h1 := hok.wf2.apart _ _ _ _ hey he' (by simp only [Handle]; omega)
    cases hs : ey.node.small with
    | true =>
      exact tag_of_small hs
    | false =>
      have h2 : 6 ≤ ey.node.units := by rw [hvy] at hs ⊢; exact units_expr hs
      simp only [Handle] at h1
      omega
  · rw [hok.arena.tag_byte he', hev]; exact h2t.tag _ _
  · have hfo := (hok.arena.node _ _ he').2
    rw [hev] at hfo
    exact (h2t.fields _ _ _ _).mp hfo

/-- **No hit behind the younger child**: a node that stands there passes all the tests, so one that fails is not `app f a`. -/
theorem behind_miss (hok : StoreImgOK2 st img) {f a : Nat} (hf : (st.decodeE f).isSome) (ha : (st.decodeE a).isSome)
    (hno : ¬ ((5 ≤ (img.us.getD (max f a) 0).toNat % 256 ∧ (img.us.getD (max f a) 0).toNat % 256 ≤ 7) ∧
      (img.us.getD (max f a + 3) 0).toNat % 256 = 5 ∧
      img.us.getD (max f a + 3 + 1) 0 = BitVec.ofNat 32 f ∧ img.us.getD (max f a + 3 + 2) 0 = BitVec.ofNat 32 a)) :
    st.node? (max f a + 3) ≠ some (.e (.app f a)) := behind_miss_of two_app hok hf ha hno

end ConLecheX86.F2.Prove.Store.Behind
