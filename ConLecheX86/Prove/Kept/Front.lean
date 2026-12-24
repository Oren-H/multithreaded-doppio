import ConLecheX86.Prove.Kept.XView

open Kraken.X64

namespace ConLecheX86.Prove.Kept.XImg

variable {X : XImg} {h p : Nat}

/-- Place `p` holds another node. -/
def Other (X : XImg) (h p : Nat) : Prop := X.slot p ≠ 0#64 ∧ lo32 (X.slot p) ≠ h

instance (X : XImg) (h p : Nat) : Decidable (Other X h p) := inferInstanceAs (Decidable (_ ∧ _))

theorem not_other : ¬ Other X h p ↔ X.slot p = 0#64 ∨ lo32 (X.slot p) = h := by
  unfold Other
  constructor
  · intro hn
    by_cases h0 : X.slot p = 0#64
    · exact .inl h0
    · exact .inr (Classical.byContradiction fun h1 => hn ⟨h0, h1⟩)
  · rintro (h0 | h1) ⟨h2, h3⟩
    · exact h2 h0
    · exact h3 h1

/-- An empty place: every walk ends. -/
def Free (X : XImg) : Prop := ∃ i, i < X.n ∧ X.slot i = 0#64

def turn (X : XImg) : Nat := X.ord.getD 0

theorem turn_of {c : Nat} (h : X.ord = some c) : X.turn = c := by unfold turn; rw [h]; rfl

/-- **The loop in the first group stands at `p`.** -/
def Front (X : XImg) (h p : Nat) : Prop := ∃ d, d < Path.head X.turn X.lg h ∧ p = X.place h d ∧ ∀ e, e < d → Other X h (X.place h e)

/-- **The first group holds other nodes alone.** -/
def Behind (X : XImg) (h : Nat) : Prop := ∀ e, e < Path.head X.turn X.lg h → Other X h (X.place h e)

/-! ## The steps -/

theorem Front.lt (hf : Front X h p) : p < X.n := by
  obtain ⟨d, -, rfl, -⟩ := hf
  exact X.place_lt h d

/-- **The first look.** -/
theorem front_home (X : XImg) (h : Nat) : Front X h (X.place h 0) :=
  ⟨0, Path.head_pos _ _ _, rfl, fun e he => absurd he (Nat.not_lt_zero e)⟩

theorem front_place {c : Nat} (hord : X.ord = some c) (h4 : 4 ≤ X.lg) {d : Nat} (hd : d < Path.head X.turn X.lg h) : X.place h d = Path.own X.turn X.lg h + d := by
  unfold place; rw [turn_of hord] at hd ⊢; rw [hord]; exact Path.node_head h4 hd

/-- **One place further**, inside the group. -/
theorem front_next {c : Nat} (hord : X.ord = some c) (h4 : 4 ≤ X.lg) (hf : Front X h p) (ho : Other X h p) (hp : (p + 1) % 16 ≠ 0) : Front X h (p + 1) := by
  obtain ⟨d, hd, rfl, hb⟩ := hf
  have e := front_place hord h4 hd
  rw [e] at hp
  have hd' : d + 1 < Path.head X.turn X.lg h := by unfold Path.head at hd ⊢; lia
  refine ⟨d + 1, hd', by rw [front_place hord h4 hd', e]; lia, fun e' he' => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp he' with h1 | h1
  · exact hb e' h1
  · subst h1; exact ho

/-- **The end of the group.** -/
theorem front_end {c : Nat} (hord : X.ord = some c) (h4 : 4 ≤ X.lg) (hf : Front X h p) (ho : Other X h p) (hp : (p + 1) % 16 = 0) : Behind X h := by
  obtain ⟨d, hd, rfl, hb⟩ := hf
  have e := front_place hord h4 hd
  rw [e] at hp
  have hd' : d + 1 = Path.head X.turn X.lg h := by unfold Path.head at hd ⊢; lia
  intro e' he'
  rcases Nat.lt_succ_iff_lt_or_eq.mp (show e' < d + 1 by lia) with h1 | h1
  · exact hb e' h1
  · subst h1; exact ho

/-- The walk stops at the first place that does not hold another node. -/
theorem stop_of_first {d : Nat} (hd : d < X.len) (hb : ∀ e, e < d → Other X h (X.place h e)) (hs : ¬ Other X h (X.place h d)) : X.stop h = X.place h d := by
  obtain ⟨ds, -, -, h3, h4, h5⟩ := stopAux_path X h X.len 0
  have hst : X.stop h = X.place h ds := h3
  rcases Nat.lt_trichotomy ds d with hlt | heq | hgt
  · exact absurd (hb ds hlt) (not_other.mpr (h4 (by lia)))
  · rw [hst, heq]
  · exact absurd (h5 d (Nat.zero_le _) hgt) hs

/-- **The loop ends**: here the walk stops. -/
theorem front_stop (hf : Front X h p) (hs : ¬ Other X h p) : X.stop h = p := by
  obtain ⟨d, hd, rfl, hb⟩ := hf
  exact stop_of_first (by have := Path.head_le X.turn X.lg h; unfold len; lia) hb hs

/-- **The rest of the path**: with the first group behind it, the walk stops at the first of the other places that does not hold another node. -/
theorem stop_far (hbh : Behind X h) {i : Nat} (hi : i < 1024 + X.n) (hb : ∀ j, j < i → Other X h (X.place h (Path.head X.turn X.lg h + j)))
    (hs : ¬ Other X h (X.place h (Path.head X.turn X.lg h + i))) : X.stop h = X.place h (Path.head X.turn X.lg h + i) := by
  refine stop_of_first (by have := Path.head_le X.turn X.lg h; unfold len; lia) (fun e he => ?_) hs
  by_cases h1 : e < Path.head X.turn X.lg h
  · exact hbh e h1
  · have := hb (e - Path.head X.turn X.lg h) (by lia)
    rwa [show Path.head X.turn X.lg h + (e - Path.head X.turn X.lg h) = e by lia] at this

/-! ## Where the walk stops -/

/-- **At the place where the walk stops no other node stands.** -/
theorem stop_dec (hfree : Free X) (h : Nat) : ¬ Other X h (X.stop h) := by
  obtain ⟨ds, -, h1, h2, -⟩ := stop_path hfree h
  exact not_other.mpr h2

/-- **What the walk finds is read where it stops.** -/
theorem find_stop (hfree : Free X) (h : Nat) : X.find h = if X.slot (X.stop h) = 0#64 then none else some (X.stop h) := by
  split
  · rename_i hz; exact find_none_of_stop hz
  · rename_i hz
    obtain ⟨ds, hds, h1, h2, h3⟩ := stop_path hfree h
    have hl := h2.resolve_left hz
    rw [h1] at hz hl
    have := findAux_reach X hz hl h3 ds (X.len - ds - 1) 0 (by lia)
    rw [show X.len - ds - 1 + ds + 1 = X.len by lia] at this
    rw [h1]; exact this

theorem _root_.ConLecheX86.Prove.Kept.XOK.free (hok : XOK X) : Free X := ConLecheX86.Prove.Kept.XGet.XL.free hok

end ConLecheX86.Prove.Kept.XImg
