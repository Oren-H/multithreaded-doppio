import ConLecheX86.F2.Store.GenBehind
import ConLecheX86.F2.Store.GenHit2
import ConLecheX86.F2.Store.FixLemmas2
import ConLecheX86.F2.Prove.Store.Behind

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.BehindLet

variable {st : Store} {us : List (BitVec 32)}

/-- The place behind `y` for a node that begins at an even unit. -/
def placeL (y : Nat) (n : Node) : Nat := y + n.units + (y + n.units) % 2

/-- The children of a live let lie below it. -/
theorem kids_lt (hwf : st.WF2) {a b c h : Nat} (hn : st.node? h = some (.e (.letE a b c))) : a < h ∧ b < h ∧ c < h := by
  obtain ⟨ent, he, hen⟩ := node?_eq_some hn
  have hd := hwf.decodes h ent he
  rw [hen] at hd
  have hview : st.viewE? h = some (.letE a b c) := viewE?_some.mpr hn
  simp only [Store.Decodes] at hd
  rw [Store.decodeE, hview] at hd
  simp only at hd
  by_cases h1 : a < h
  · by_cases h2 : b < h
    · by_cases h3 : c < h
      · exact ⟨h1, h2, h3⟩
      · rw [dite_eq_left h1, dite_eq_left h2, dite_eq_right h3] at hd; simp at hd
    · rw [dite_eq_left h1, dite_eq_right h2] at hd; simp at hd
  · rw [dite_eq_right h1] at hd; simp at hd

/-- A live let stands behind the end of each of its children, and has eight units below the top. -/
theorem after_kid (hwf : st.WF2) {a b c h : Nat} {n : Node} (hn : st.node? h = some (.e (.letE a b c)))
    (hy : st.node? (max (max a b) c) = some n) : max (max a b) c + n.units ≤ h ∧ h + 8 ≤ st.top := by
  obtain ⟨h1, h2, h3⟩ := kids_lt hwf hn
  obtain ⟨eh, heh, hev⟩ := node?_eq_some hn
  obtain ⟨ey, hey, hyv⟩ := node?_eq_some hy
  have hlt : max (max a b) c < h := Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨h1, h2⟩, h3⟩
  have h4 := hwf.apart _ _ _ _ hey heh hlt
  have h5 := (hwf.span _ _ heh).2
  have h6 : eh.node.units = 8 := by rw [hev]; rfl
  rw [hyv] at h4
  rw [h6] at h5
  simp only [Handle] at *
  exact ⟨h4, h5⟩

/-- **The place is not below the top**: no node of the store is that let. -/
theorem none_of_top (hwf : st.WF2) {a b c : Nat} {n : Node} (hy : st.node? (max (max a b) c) = some n)
    (htop : st.top ≤ placeL (max (max a b) c) n) : ∀ h, st.node? h ≠ some (.e (.letE a b c)) := by
  intro h hn
  obtain ⟨h1, h2⟩ := after_kid hwf hn hy
  unfold placeL at htop
  omega

/-- The let at `LetBehind`'s place, read at the youngest child's node. -/
theorem behind_eq {a b c h : Nat} {n : Node} (hy : st.node? (max (max a b) c) = some n)
    (hb : LetBehind st h (.e (.letE a b c))) : (n.small = true ∨ n.isLet = true) ∧ h = placeL (max (max a b) c) n := by
  obtain ⟨a', b', c', n', hv, hy', hk, he⟩ := hb
  injection hv with hv
  injection hv with h1 h2 h3
  subst h1; subst h2; subst h3
  obtain rfl : n = n' := Option.some.inj (hy.symm.trans hy')
  exact ⟨hk, he⟩

/-- **The youngest child is of another kind**: the let does not stand behind it. -/
theorem miss_kind {a b c : Nat} {n : Node} (hy : st.node? (max (max a b) c) = some n)
    (hk : ¬ (n.small = true ∨ n.isLet = true)) : ∀ h, st.node? h = some (.e (.letE a b c)) → ¬ LetBehind st h (.e (.letE a b c)) :=
  fun _ _ hb => hk (behind_eq hy hb).1

/-- **The unit at the odd end is not 0**: a node begins there, over which no let can stand. -/
theorem miss_odd (hwf : st.WF2) (hgap : BehindOK st us) {a b c : Nat} {n : Node} (hy : st.node? (max (max a b) c) = some n)
    (hk : n.small = true ∨ n.isLet = true) (hodd : (max (max a b) c + n.units) % 2 = 1)
    (hlt : max (max a b) c + n.units < st.top) (hne : us.getD (max (max a b) c + n.units) 0 ≠ 0) :
    ∀ h, st.node? h = some (.e (.letE a b c)) → ¬ LetBehind st h (.e (.letE a b c)) := by
  intro h hn hb
  obtain ⟨-, he⟩ := behind_eq hy hb
  rcases hgap.lets _ n hy hk hlt with ⟨w, hw⟩ | ⟨h0, -⟩
  · obtain ⟨ew, hew, -⟩ := node?_eq_some hw
    obtain ⟨eh, heh, -⟩ := node?_eq_some hn
    have h1 := hwf.apart _ _ _ _ hew heh (by unfold placeL at he; simp only [Handle] at *; omega)
    have h2 := Store.two_le_units ew.node
    unfold placeL at he
    simp only [Handle] at *
    omega
  · exact hne h0

/-- **The words at the place are not the let's**: the let does not stand there. -/
theorem miss_words (har : ArenaOK2 st us) (hp : PayloadOK2 st us) {a b c : Nat} {n : Node}
    (hy : st.node? (max (max a b) c) = some n)
    (hne : (us.getD (placeL (max (max a b) c) n) 0).toNat % 256 ≠ 8 ∨
      u64At us (placeL (max (max a b) c) n + 2) ≠ genW1 (.e (.letE a b c)) ∨
      u64At us (placeL (max (max a b) c) n + 6) ≠ genW3 (.e (.letE a b c))) :
    ∀ h, st.node? h = some (.e (.letE a b c)) → ¬ LetBehind st h (.e (.letE a b c)) := by
  intro h hn hb
  obtain ⟨-, he⟩ := behind_eq hy hb
  rw [← he] at hne
  obtain ⟨hw1, hw3⟩ := hp.fixW2 _ _ hn rfl
  rcases hne with h1 | h1 | h1
  · obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
    have := har.tag_byte hent
    rw [hev] at this
    exact h1 this
  · exact h1 hw1
  · exact h1 (hw3 rfl)

/-- A node with the tag of a let is a let. -/
theorem let_of_tag {v : Node} (h : tagOf v = 8) : ∃ a b c, v = .e (.letE a b c) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp_all [tagOf]

/-- **The tag of a let at the place**, below the top, an odd end's unit being 0: a let begins there. -/
theorem let_at (har : ArenaOK2 st us) (hgap : BehindOK st us) {a b c : Nat} {n : Node}
    (hy : st.node? (max (max a b) c) = some n) (hk : n.small = true ∨ n.isLet = true)
    (hlt : placeL (max (max a b) c) n < st.top)
    (hodd : (max (max a b) c + n.units) % 2 = 1 → us.getD (max (max a b) c + n.units) 0 = 0)
    (htag : (us.getD (placeL (max (max a b) c) n) 0).toNat % 256 = 8) :
    ∃ a' b' c', st.node? (placeL (max (max a b) c) n) = some (.e (.letE a' b' c')) := by
  have hlt' : max (max a b) c + n.units < st.top := by unfold placeL at hlt; omega
  obtain ⟨w, hw⟩ : ∃ w, st.node? (placeL (max (max a b) c) n) = some w := by
    rcases Nat.mod_two_eq_zero_or_one (max (max a b) c + n.units) with h2 | h2
    · have he : placeL (max (max a b) c) n = max (max a b) c + n.units := by unfold placeL; omega
      rw [he] at htag ⊢
      rcases hgap.lets _ n hy hk hlt' with h | ⟨h0, -⟩
      · exact h
      · rw [h0] at htag; simp at htag
    · have he : placeL (max (max a b) c) n = max (max a b) c + n.units + 1 := by unfold placeL; omega
      rw [he] at htag hlt ⊢
      rcases hgap.lets _ n hy hk hlt' with ⟨w, hw⟩ | ⟨-, h1⟩
      · exfalso
        obtain ⟨ew, hew, -⟩ := node?_eq_some hw
        have h0 := hodd h2
        have ht := har.tag_byte hew
        rw [h0] at ht
        have := tagOf_pos ew.node
        simp at ht
        omega
      · rcases h1 h2 hlt with h | h
        · exact h
        · omega
  obtain ⟨ew, hew, hwv⟩ := node?_eq_some hw
  have ht := har.tag_byte hew
  rw [htag] at ht
  obtain ⟨a', b', c', hv⟩ := let_of_tag ht.symm
  exact ⟨a', b', c', by rw [hw, ← hwv, hv]⟩

/-- **A hit behind the youngest child**: the place lies below the top; an odd end's unit is 0; the tag of a let and the three handles stand at
the place. -/
theorem hit (hwf : st.WF2) (har : ArenaOK2 st us) (hp : PayloadOK2 st us) (hgap : BehindOK st us) {a b c : Nat} {n : Node}
    (hy : st.node? (max (max a b) c) = some n) (hk : n.small = true ∨ n.isLet = true)
    (hb : FixBounds (.e (.letE a b c))) (hlt : placeL (max (max a b) c) n < st.top)
    (hodd : (max (max a b) c + n.units) % 2 = 1 → us.getD (max (max a b) c + n.units) 0 = 0)
    (htag : (us.getD (placeL (max (max a b) c) n) 0).toNat % 256 = 8)
    (hw1 : u64At us (placeL (max (max a b) c) n + 2) = genW1 (.e (.letE a b c)))
    (hw3 : u64At us (placeL (max (max a b) c) n + 6) = genW3 (.e (.letE a b c))) :
    st.node? (placeL (max (max a b) c) n) = some (.e (.letE a b c)) := by
  obtain ⟨a', b', c', hw'⟩ := let_at har hgap hy hk hlt hodd htag
  obtain ⟨h1, h3⟩ := hp.fixW2 _ _ hw' rfl
  have heq := fix_inj (v := .e (.letE a b c)) (v' := .e (.letE a' b' c')) rfl rfl hb
    (fixBounds_of_live hwf.toWF hw' rfl) rfl (h1.symm.trans hw1) (fun _ => (h3 rfl).symm.trans hw3)
  rw [hw', heq]

end ConLecheX86.F2.Prove.Store.BehindLet
