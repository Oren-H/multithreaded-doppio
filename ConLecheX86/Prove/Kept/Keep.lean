import Std.Data.HashMap.Lemmas

namespace ConLecheX86.Prove.Kept.Keep

variable {K V : Type}

/-- What the paths of a table of `N` places give. -/
structure WayOK (N len : Nat) (way : K → Nat → Nat) : Prop where
  lt : ∀ k d, way k d < N
  meets : ∀ k i, i < N → ∃ d, d < len ∧ way k d = i

/-- The place `i` holds a key other than `k`. -/
def Other (U : List (Option (K × V))) (k : K) (i : Nat) : Prop := ∃ k' v, U.getD i none = some (k', v) ∧ k' ≠ k

/-- **The walk's state**: the first `d` places of the path hold other keys. -/
def At (U : List (Option (K × V))) (way : K → Nat → Nat) (k : K) (d : Nat) : Prop := ∀ e, e < d → Other U k (way k e)

/-- **The table holds the map `M`.** -/
structure KeepOK (N : Nat) (way : K → Nat → Nat) (U : List (Option (K × V))) (M : K → Option V) (n : Nat) : Prop where
  len : U.length = N
  sound : ∀ i k v, U.getD i none = some (k, v) → M k = some v ∧ ∃ d, way k d = i ∧ At U way k d
  full : ∀ k v, M k = some v → ∃ i, i < N ∧ U.getD i none = some (k, v)
  count : U.countP Option.isSome = n

theorem at_zero (U : List (Option (K × V))) (way : K → Nat → Nat) (k : K) : At U way k 0 := fun _ h => absurd h (Nat.not_lt_zero _)

theorem at_next {U : List (Option (K × V))} {way : K → Nat → Nat} {k : K} {d : Nat} (h : At U way k d) (ho : Other U k (way k d)) : At U way k (d + 1) := by
  intro e he
  rcases Nat.lt_succ_iff_lt_or_eq.mp he with h' | rfl
  · exact h e h'
  · exact ho

variable {N len n : Nat} {way : K → Nat → Nat} {U : List (Option (K × V))} {M : K → Option V} {k : K} {v : V} {d : Nat}

/-- With fewer keys than places one place is empty. -/
theorem KeepOK.empty_place (h : KeepOK N way U M n) (hn : n < N) : ∃ i, i < N ∧ U.getD i none = none := by
  apply Classical.byContradiction
  intro hc
  have hall : ∀ a ∈ U, a.isSome = true := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    cases hx : U[i] with
    | some _ => rfl
    | none => exact absurd ⟨i, h.len ▸ hi, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hx]; rfl⟩ hc
  have := h.count
  rw [List.countP_eq_length.mpr hall, h.len] at this
  omega

/-- **A walk ends**: while a place is empty, it is met within `len` steps, and no walk goes past it. -/
theorem KeepOK.at_lt (h : KeepOK N way U M n) (hw : WayOK N len way) (hn : n < N) (ha : At U way k d) : d < len := by
  obtain ⟨i, hi, he⟩ := h.empty_place hn
  obtain ⟨e, hel, rfl⟩ := hw.meets k i hi
  apply Classical.byContradiction
  intro hc
  obtain ⟨k', v', hs, -⟩ := ha e (by omega)
  rw [he] at hs; cases hs

/-- **The place holds the key.** -/
theorem KeepOK.hit (h : KeepOK N way U M n) (hp : U.getD (way k d) none = some (k, v)) : M k = some v := (h.sound _ _ _ hp).1

/-- **The place is empty**: the key is not in the table. -/
theorem KeepOK.miss (h : KeepOK N way U M n) (ha : At U way k d) (hp : U.getD (way k d) none = none) : M k = none := by
  cases hM : M k with
  | none => rfl
  | some v =>
    exfalso
    obtain ⟨i, -, hi⟩ := h.full k v hM
    obtain ⟨-, d0, rfl, h0⟩ := h.sound _ _ _ hi
    rcases Nat.lt_trichotomy d0 d with hlt | rfl | hlt
    · obtain ⟨k', v', hs, hne⟩ := ha d0 hlt
      rw [hi] at hs; cases hs; exact hne rfl
    · rw [hp] at hi; cases hi
    · obtain ⟨k', v', hs, -⟩ := h0 d hlt
      rw [hp] at hs; cases hs

/-- A place written: the others stay. -/
theorem getD_set {i j : Nat} (x : Option (K × V)) (hi : i < U.length) : (U.set i x).getD j none = if i = j then x else U.getD j none := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, ite_eq_left hi, ite_eq_left rfl]; rfl
  · rw [ite_eq_right hij, ite_eq_right hij]

/-- A walk over other keys does not see a write to a place that is empty or holds a third key. -/
theorem at_set {i : Nat} {k' : K} (hi : i < U.length) (ha : At U way k d) (hne : k' ≠ k ∨ ∀ e, e < d → way k e ≠ i) : At (U.set i (some (k', v))) way k d := by
  intro e he
  obtain ⟨k1, v1, h1, h2⟩ := ha e he
  by_cases hij : i = way k e
  · rcases hne with h | h
    · exact ⟨k', v, by rw [getD_set _ hi, ite_eq_left hij], h⟩
    · exact absurd hij.symm (h e he)
  · exact ⟨k1, v1, by rw [getD_set _ hi, ite_eq_right hij]; exact h1, h2⟩

variable [DecidableEq K]

/-- The map with one more key, or with a key's value written over. -/
def upd (M : K → Option V) (k : K) (v : V) : K → Option V := fun k' => if k = k' then some v else M k'

/-- A key's place, as the walk that ends there meets it, is not one of the places before. -/
theorem at_ne (ha : At U way k d) {i : Nat} (hp : U.getD i none = none ∨ ∃ v, U.getD i none = some (k, v)) : ∀ e, e < d → way k e ≠ i := by
  rintro e he rfl
  obtain ⟨k', v', hs, hne⟩ := ha e he
  rcases hp with hp | ⟨v, hp⟩
  · rw [hp] at hs; cases hs
  · rw [hp] at hs; cases hs; exact hne rfl

/-- What a write at the walk's end does to the places. -/
theorem KeepOK.write (h : KeepOK N way U M n) (hw : WayOK N len way) (ha : At U way k d) (hp : U.getD (way k d) none = none ∨ ∃ v, U.getD (way k d) none = some (k, v)) (v : V) {n' : Nat}
    (hc : (U.set (way k d) (some (k, v))).countP Option.isSome = n') : KeepOK N way (U.set (way k d) (some (k, v))) (upd M k v) n' := by
  have hi : way k d < U.length := by rw [h.len]; exact hw.lt k d
  refine ⟨by rw [List.length_set]; exact h.len, ?_, ?_, hc⟩
  · intro j k1 v1 hj
    rw [getD_set _ hi] at hj
    split at hj
    · rename_i hij
      cases hj
      exact ⟨ite_eq_left rfl, d, hij, at_set hi ha (.inr (at_ne ha hp))⟩
    · rename_i hij
      obtain ⟨h1, d1, h2, h3⟩ := h.sound _ _ _ hj
      have hk : k ≠ k1 := by
        rintro rfl
        rcases hp with hp | ⟨v2, hp⟩
        · rw [h.miss ha hp] at h1; cases h1
        ·
          subst h2
          rcases Nat.lt_trichotomy d1 d with hlt | rfl | hlt
          · obtain ⟨k', v', hs, hne⟩ := ha d1 hlt
            rw [hj] at hs; cases hs; exact hne rfl
          · exact hij rfl
          · obtain ⟨k', v', hs, hne⟩ := h3 d hlt
            rw [hp] at hs; cases hs; exact hne rfl
      exact ⟨by unfold upd; rw [ite_eq_right hk]; exact h1, d1, h2, at_set hi h3 (.inl hk)⟩
  · intro k1 v1 hM
    unfold upd at hM
    split at hM
    · rename_i hk
      cases hk; cases hM
      exact ⟨way k d, hw.lt k d, by rw [getD_set _ hi, ite_eq_left rfl]⟩
    · rename_i hk
      obtain ⟨i, h1, h2⟩ := h.full _ _ hM
      refine ⟨i, h1, ?_⟩
      rw [getD_set _ hi, ite_eq_right]
      · exact h2
      · rintro rfl
        rcases hp with hp | ⟨v2, hp⟩
        · rw [hp] at h2; cases h2
        · rw [hp] at h2; cases h2; exact hk rfl

/-- **The key is there: its value is written over.** -/
theorem KeepOK.over (h : KeepOK N way U M n) (hw : WayOK N len way) (ha : At U way k d) {v0 : V} (hp : U.getD (way k d) none = some (k, v0)) (v : V) :
    KeepOK N way (U.set (way k d) (some (k, v))) (upd M k v) n := by
  have hi : way k d < U.length := by rw [h.len]; exact hw.lt k d
  refine h.write hw ha (.inr ⟨v0, hp⟩) v ?_
  have hx : U[way k d] = some (k, v0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hp; exact hp
  have hpos : 0 < U.countP Option.isSome := List.countP_pos_iff.mpr ⟨_, List.getElem_mem hi, by rw [hx]; rfl⟩
  rw [List.countP_set hi, hx, ← h.count]
  simp only [Option.isSome_some, ↓reduceIte]
  omega

/-- **The key is not there: it takes the empty place.** -/
theorem KeepOK.new (h : KeepOK N way U M n) (hw : WayOK N len way) (ha : At U way k d) (hp : U.getD (way k d) none = none) (v : V) :
    KeepOK N way (U.set (way k d) (some (k, v))) (upd M k v) (n + 1) := by
  have hi : way k d < U.length := by rw [h.len]; exact hw.lt k d
  refine h.write hw ha (.inl hp) v ?_
  have hx : U[way k d] = none := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hp; exact hp
  rw [List.countP_set hi, hx, ← h.count]
  simp

omit [DecidableEq K] in
/-- **The emptied table.** -/
theorem KeepOK.empty (N : Nat) (way : K → Nat → Nat) : KeepOK N way (List.replicate N (none : Option (K × V))) (fun _ => none) 0 := by
  have hg : ∀ i, (List.replicate N (none : Option (K × V))).getD i none = none := by
    intro i
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  exact ⟨List.length_replicate, fun i k v h => by rw [hg] at h; (cases h), (fun _ _ h => nomatch h), by rw [List.countP_replicate]; rfl⟩

/-! ## With a hash map -/

variable [BEq K] [LawfulBEq K] [Hashable K]

/-- **The table holds the hash map**, and as many places are taken as it has keys. -/
def KeepRel (N : Nat) (way : K → Nat → Nat) (U : List (Option (K × V))) (m : Std.HashMap K V) : Prop := KeepOK N way U (fun k => m[k]?) m.size

/-- **The model's put**: a new key over a table at its bound begins the empty one. -/
def put (bound : Nat) (m : Std.HashMap K V) (k : K) (v : V) : Std.HashMap K V :=
  if m.contains k = false ∧ bound ≤ m.size then (∅ : Std.HashMap K V).insert k v else m.insert k v

theorem upd_insert (m : Std.HashMap K V) (k : K) (v : V) : upd (fun k => m[k]?) k v = fun k' => (m.insert k v)[k']? := by
  funext k'
  unfold upd
  rw [Std.HashMap.getElem?_insert]
  by_cases h : k = k'
  · subst h; rw [ite_eq_left rfl, ite_eq_left (BEq.refl k)]
  · rw [ite_eq_right h, ite_eq_right (by simpa using h)]

variable {m : Std.HashMap K V} {bound : Nat}

/-- **The put over a key that is there.** -/
theorem KeepRel.over (h : KeepRel N way U m) (hw : WayOK N len way) (ha : At U way k d) {v0 : V} (hp : U.getD (way k d) none = some (k, v0)) (v : V) :
    KeepRel N way (U.set (way k d) (some (k, v))) (put bound m k v) := by
  have hc : m.contains k = true := by
    rw [Std.HashMap.contains_eq_isSome_getElem?, show m[k]? = some v0 from KeepOK.hit h hp]; rfl
  unfold put KeepRel
  rw [ite_eq_right (by rw [hc]; simp), Std.HashMap.size_insert, ite_eq_left (Std.HashMap.mem_iff_contains.mpr hc), ← upd_insert]
  exact KeepOK.over h hw ha hp v

/-- **The put of a new key below the bound.** -/
theorem KeepRel.new (h : KeepRel N way U m) (hw : WayOK N len way) (ha : At U way k d) (hp : U.getD (way k d) none = none) (hb : m.size < bound) (v : V) :
    KeepRel N way (U.set (way k d) (some (k, v))) (put bound m k v) := by
  have hc : ¬ k ∈ m := by
    intro hk
    have h1 := Std.HashMap.mem_iff_contains.mp hk
    rw [Std.HashMap.contains_eq_isSome_getElem?, show m[k]? = none from KeepOK.miss h ha hp] at h1
    cases h1
  unfold put KeepRel
  rw [ite_eq_right (by omega), Std.HashMap.size_insert, ite_eq_right hc, ← upd_insert]
  exact KeepOK.new h hw ha hp v

omit [DecidableEq K] in
/-- The emptied table is the empty hash map's. -/
theorem KeepRel.empty (N : Nat) (way : K → Nat → Nat) : KeepRel N way (List.replicate N (none : Option (K × V))) (∅ : Std.HashMap K V) := by
  unfold KeepRel
  rw [show (fun k => (∅ : Std.HashMap K V)[k]?) = fun _ => none from funext fun k => Std.HashMap.getElem?_empty]
  exact KeepOK.empty N way

end ConLecheX86.Prove.Kept.Keep
