module

public import ConLecheX86.M1.Store
public import Std.Data.HashMap

@[expose] public section

namespace ConLecheX86.Model.RuleSpare

abbrev Places := Std.HashMap Nat ((Handle × Handle × Handle) × Handle)

def next (p : Nat) : Nat := p / 16 * 16 + (p + 1) % 16

def start (i : Nat) : Nat := i % 32768

def find (t : Places) (k : Handle × Handle × Handle) : Nat → Nat → Option Handle
  | 0, _ => none
  | n + 1, p => match t[p]? with
    | none => none
    | some (k', v) => if k' = k then some v else find t k n (next p)

def keep (t : Places) (k : Handle × Handle × Handle) (v : Handle) : Nat → Nat → Option Places
  | 0, _ => none
  | n + 1, p => match t[p]? with
    | none => some (t.insert p (k, v))
    | some (k', _) => if k' = k then some t else keep t k v n (next p)

theorem next_lt {p : Nat} (h : p < 32768) : next p < 32768 := by unfold next; lia

theorem start_lt (i : Nat) : start i < 32768 := Nat.mod_lt _ (by decide)

theorem find_stands {t : Places} {k : Handle × Handle × Handle} {v : Handle} : ∀ {n p : Nat}, find t k n p = some v → ∃ q : Nat, t[q]? = some (k, v)
  | 0, _, h => by simp [find] at h
  | n + 1, p, h => by
    unfold find at h
    split at h
    · cases h
    · rename_i k' v' hp
      split at h
      · rename_i e
        cases h
        exact ⟨p, by rw [hp, e]⟩
      · exact find_stands h

theorem keep_eq {t t' : Places} {k : Handle × Handle × Handle} {v : Handle} : ∀ {n p : Nat}, keep t k v n p = some t' → t' = t ∨ ∃ q : Nat, t[q]? = none ∧ t' = t.insert q (k, v)
  | 0, _, h => by simp [keep] at h
  | n + 1, p, h => by
    unfold keep at h
    split at h
    · rename_i hp
      cases h
      exact .inr ⟨p, hp, rfl⟩
    · split at h
      · cases h; exact .inl rfl
      · exact keep_eq h

theorem keep_stands {t t' : Places} {k : Handle × Handle × Handle} {v : Handle} {n p : Nat} (h : keep t k v n p = some t') {q : Nat} {e : (Handle × Handle × Handle) × Handle}
    (he : t'[q]? = some e) : e = (k, v) ∨ t[q]? = some e := by
  rcases keep_eq h with rfl | ⟨r, -, rfl⟩
  · exact .inr he
  · rw [Std.HashMap.getElem?_insert] at he
    split at he
    · exact .inl (Option.some.inj he).symm
    · exact .inr he

theorem find_insert {t : Places} {k k' : Handle × Handle × Handle} {v w : Handle} {q : Nat} (hq : t[q]? = none) :
    ∀ {n p : Nat}, find t k' n p = some w → find (t.insert q (k, v)) k' n p = some w
  | 0, _, h => by simp [find] at h
  | n + 1, p, h => by
    unfold find at h ⊢
    rw [Std.HashMap.getElem?_insert]
    by_cases e : q = p
    · subst e; rw [hq] at h; cases h
    · rw [if_neg (by simpa using e)]
      split at h
      · cases h
      · rename_i k₁ v₁ hp
        rw [hp]
        dsimp only
        split at h
        · rename_i e₁; rw [if_pos e₁]; exact h
        · rename_i e₁; rw [if_neg e₁]; exact find_insert hq h

theorem keep_old {t t' : Places} {k k' : Handle × Handle × Handle} {v w : Handle} {n p n' p' : Nat} (h : keep t k v n p = some t') (hf : find t k' n' p' = some w) : find t' k' n' p' = some w := by
  rcases keep_eq h with rfl | ⟨r, hr, rfl⟩
  · exact hf
  · exact find_insert hr hf

theorem keep_new {t t' : Places} {k : Handle × Handle × Handle} {v : Handle} : ∀ {n p : Nat}, keep t k v n p = some t' → ∃ w, find t' k n p = some w ∧ (w = v ∨ find t k n p = some w)
  | 0, _, h => by simp [keep] at h
  | n + 1, p, h => by
    have h0 := h
    unfold keep at h
    split at h
    · cases h
      exact ⟨v, by unfold find; rw [Std.HashMap.getElem?_insert]; simp, .inl rfl⟩
    · rename_i k₁ v₁ hp
      split at h
      · rename_i e
        cases h
        have hf : find t k (n + 1) p = some v₁ := by unfold find; rw [hp]; simp [e]
        exact ⟨v₁, hf, .inr hf⟩
      · rename_i e
        obtain ⟨w, hw, ho⟩ := keep_new h
        have hp' : t'[p]? = some (k₁, v₁) := by
          rcases keep_eq h0 with rfl | ⟨r, hr, rfl⟩
          · exact hp
          · rw [Std.HashMap.getElem?_insert, if_neg, hp]
            intro e'
            have e' : r = p := by simpa using e'
            rw [e', hp] at hr; cases hr
        refine ⟨w, by unfold find; rw [hp']; simp only [if_neg e]; exact hw, ho.imp id fun ho => ?_⟩
        unfold find; rw [hp]; simp only [if_neg e]; exact ho

end ConLecheX86.Model.RuleSpare
