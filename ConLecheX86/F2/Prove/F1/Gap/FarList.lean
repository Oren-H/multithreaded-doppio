module

public import ConLecheX86.F2.Prove.F1.Gap.RenumFar

@[expose] public section

namespace ConLecheX86.Model.Renum

variable {K : Type} {home : K → Nat} {N : Nat} {T : List (Option (K × Nat))} {k : K} {v d s : Nat}

/-- The slot `d` steps behind the key's home. -/
def slotAt (home : K → Nat) (N : Nat) (k : K) (d : Nat) : Nat := (home k + d) % N

/-- The `d` slots from the key's home on are taken by other keys. -/
def Path (home : K → Nat) (N : Nat) (T : List (Option (K × Nat))) (k : K) (d : Nat) : Prop :=
  ∀ e, e < d → ∃ x, T.getD (slotAt home N k e) none = some x ∧ x.1 ≠ k

/-- **The table's law.** -/
structure Tab (home : K → Nat) (N : Nat) (T : List (Option (K × Nat))) : Prop where
  len : T.length = N
  pos : 0 < N
  reach : ∀ s k v, T.getD s none = some (k, v) → ∃ d, slotAt home N k d = s ∧ Path home N T k d

theorem slotAt_lt (hN : 0 < N) : slotAt home N k d < N := Nat.mod_lt _ hN

theorem Path.zero : Path home N T k 0 := fun _ h => absurd h (Nat.not_lt_zero _)

theorem Path.succ (h : Path home N T k d) {x : K × Nat} (hx : T.getD (slotAt home N k d) none = some x) (hne : x.1 ≠ k) : Path home N T k (d + 1) := fun e he => by
  rcases Nat.lt_or_ge e d with h1 | h1
  · exact h e h1
  · have : e = d := by omega
    subst this; exact ⟨x, hx, hne⟩

/-- An empty table. -/
theorem Tab.empty (hN : 0 < N) : Tab home N (List.replicate N none) where
  len := List.length_replicate
  pos := hN
  reach := fun s k v h => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate] at h
    split at h <;> cases h

/-- **Not found**: an empty slot at the path's end, and the key is nowhere in the table. -/
theorem Tab.miss (h : Tab home N T) (hp : Path home N T k d) (h0 : T.getD (slotAt home N k d) none = none) : ∀ s v, T.getD s none ≠ some (k, v) := by
  intro s v hs
  obtain ⟨e, he, hq⟩ := h.reach s k v hs
  rcases Nat.lt_trichotomy e d with h1 | h1 | h1
  · obtain ⟨x, hx, hne⟩ := hp e h1
    rw [he, hs] at hx; cases hx; exact hne rfl
  · subst h1; rw [he, hs] at h0; cases h0
  · obtain ⟨x, hx, -⟩ := hq d h1
    rw [h0] at hx; cases hx

theorem getD_set {T : List (Option (K × Nat))} {s t : Nat} (hs : s < T.length) (x : Option (K × Nat)) : (T.set s x).getD t none = if t = s then x else T.getD t none := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : t = s
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hs]; rfl
  · rw [ite_eq_right (fun e => h e.symm), ite_eq_right h, List.getD_eq_getElem?_getD]

/-- **A new entry** in the empty slot at the path's end. -/
theorem Tab.put (h : Tab home N T) (hp : Path home N T k d) (h0 : T.getD (slotAt home N k d) none = none) (v : Nat) :
    Tab home N (T.set (slotAt home N k d) (some (k, v))) := by
  have hs : slotAt home N k d < T.length := by rw [h.len]; exact slotAt_lt h.pos
  have keep : ∀ {k' : K} {e : Nat}, Path home N T k' e → Path home N (T.set (slotAt home N k d) (some (k, v))) k' e := fun {k' e} hq i hi => by
    obtain ⟨x, hx, hne⟩ := hq i hi
    refine ⟨x, ?_, hne⟩
    rw [getD_set hs, ite_eq_right]; · exact hx
    intro e; rw [e, h0] at hx; cases hx
  refine ⟨by rw [List.length_set]; exact h.len, h.pos, fun s k' v' h' => ?_⟩
  rw [getD_set hs] at h'
  split at h'
  · rename_i e; cases h'; exact ⟨d, e.symm, keep hp⟩
  · obtain ⟨e, he, hq⟩ := h.reach s k' v' h'
    exact ⟨e, he, keep hq⟩

/-- Every slot is on the way from every home. -/
theorem slotAt_surj (k : K) (hs : s < N) : ∃ d, d < N ∧ slotAt home N k d = s := by
  have hN : 0 < N := by omega
  have hh := Nat.mod_lt (home k) hN
  refine ⟨(s + N - home k % N) % N, Nat.mod_lt _ hN, ?_⟩
  unfold slotAt
  rw [Nat.add_mod, Nat.mod_mod]
  rcases Nat.lt_or_ge s (home k % N) with h | h
  · rw [Nat.mod_eq_of_lt (show s + N - home k % N < N by omega), show home k % N + (s + N - home k % N) = s + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  · rw [show s + N - home k % N = (s - home k % N) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show s - home k % N < N by omega),
      show home k % N + (s - home k % N) = s by omega, Nat.mod_eq_of_lt hs]

/-- **The path ends**: with an empty slot in the table there are fewer than `N` steps. -/
theorem path_end (h : Tab home N T) (hc : T.countP Option.isSome < N) (hp : Path home N T k d) : d < N := by
  rcases Nat.lt_or_ge d N with h1 | h1
  · exact h1
  · refine absurd (List.countP_eq_length (p := Option.isSome) (l := T) |>.mpr fun x hx => ?_) (by rw [h.len]; omega)
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨e, he, hse⟩ := slotAt_surj (home := home) (N := N) k (Nat.lt_of_lt_of_eq hs h.len)
    obtain ⟨y, hy, -⟩ := hp e (by omega)
    rw [hse, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some] at hy
    rw [hy]; rfl

/-- One entry more. -/
theorem count_put (hs : s < T.length) (h0 : T.getD s none = none) (x : K × Nat) : (T.set s (some x)).countP Option.isSome = T.countP Option.isSome + 1 := by
  have h1 : T[s] = none := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some] at h0; exact h0
  rw [List.countP_set hs, h1]
  simp

/-! ## The far numbers in the table -/

variable {ι : Type} [DecidableEq ι] {hm : ι × Nat → Nat} {U : List (Option ((ι × Nat) × Nat))} {f : ι → Far} {κ : ι} {i : Nat}

/-- **The table holds exactly the far numbers seen, each at its place**; `n` counts its entries. -/
structure ListOK (hm : ι × Nat → Nat) (N : Nat) (U : List (Option ((ι × Nat) × Nat))) (f : ι → Far) (n : Nat) : Prop where
  tab : Tab hm N U
  cnt : U.countP Option.isSome = n
  /-- An entry says what is so. -/
  sound : ∀ s κ i v, U.getD s none = some ((κ, i), v) → i ∈ (f κ).seen ∧ v = (f κ).bound + (f κ).seen.idxOf i
  /-- Nothing seen is missing. -/
  full : ∀ κ i, i ∈ (f κ).seen → ∃ s v, U.getD s none = some ((κ, i), v)

omit [DecidableEq ι] in
/-- **A look that finds**: the number was seen, and the entry's word is its place. -/
theorem ListOK.found {n : Nat} (h : ListOK hm N U f n) (hF : ∀ x ∈ (f κ).seen, (f κ).bound ≤ x) (hs : U.getD s none = some ((κ, i), v)) :
    i ∈ (f κ).seen ∧ v = place (f κ).bound (f κ).seen i := by
  obtain ⟨h1, h2⟩ := h.sound s κ i v hs
  exact ⟨h1, by rw [h2, place_far (hF i h1)]⟩

omit [DecidableEq ι] in
/-- **A look that comes to an empty slot**: the number was never seen. -/
theorem ListOK.unseen {n : Nat} (h : ListOK hm N U f n) (hp : Path hm N U (κ, i) d) (h0 : U.getD (slotAt hm N (κ, i) d) none = none) : i ∉ (f κ).seen := fun hi => by
  obtain ⟨s, v, hs⟩ := h.full κ i hi
  exact h.tab.miss hp h0 s v hs

/-- The far numbers with one more of the kind `κ`. -/
def seeAt (f : ι → Far) (κ : ι) (i : Nat) : ι → Far := fun κ' => if κ' = κ then { f κ with seen := (f κ).seen ++ [i] } else f κ'

/-- **A first sight**: the entry written into the empty slot, its word the first free place. -/
theorem ListOK.see {n : Nat} (h : ListOK hm N U f n) (hp : Path hm N U (κ, i) d) (h0 : U.getD (slotAt hm N (κ, i) d) none = none) :
    ListOK hm N (U.set (slotAt hm N (κ, i) d) (some ((κ, i), (f κ).bound + (f κ).seen.length))) (seeAt f κ i) (n + 1) := by
  have hn := h.unseen hp h0
  have hs : slotAt hm N (κ, i) d < U.length := by rw [h.tab.len]; exact slotAt_lt h.tab.pos
  refine ⟨h.tab.put hp h0 _, by rw [count_put hs h0, h.cnt], fun s κ' j v hv => ?_, fun κ' j hj => ?_⟩
  · rw [getD_set hs] at hv
    unfold seeAt
    split at hv
    · cases hv
      rw [ite_eq_left rfl]
      refine ⟨List.mem_append_right _ (List.mem_singleton.mpr rfl), ?_⟩
      show _ = (f κ).bound + ((f κ).seen ++ [i]).idxOf i
      rw [List.idxOf_append, ite_eq_right hn, List.idxOf_cons_self, Nat.zero_add]
    · obtain ⟨h1, h2⟩ := h.sound s κ' j v hv
      split
      · rename_i e; subst e
        refine ⟨List.mem_append_left _ h1, ?_⟩
        show _ = (f κ').bound + ((f κ').seen ++ [i]).idxOf j
        rw [List.idxOf_append, ite_eq_left h1, h2]
      · exact ⟨h1, h2⟩
  · have old : j ∈ (f κ').seen → ∃ s v, (U.set (slotAt hm N (κ, i) d) (some ((κ, i), (f κ).bound + (f κ).seen.length))).getD s none = some ((κ', j), v) := fun hj => by
      obtain ⟨s, v, hv⟩ := h.full κ' j hj
      refine ⟨s, v, ?_⟩
      rw [getD_set hs, ite_eq_right]; · exact hv
      intro e; rw [e, h0] at hv; cases hv
    unfold seeAt at hj
    split at hj
    · rename_i e; subst e
      rcases List.mem_append.mp hj with hj | hj
      · exact old hj
      · rw [List.mem_singleton.mp hj]
        exact ⟨_, _, by rw [getD_set hs, ite_eq_left rfl]⟩
    · exact old hj

end ConLecheX86.Model.Renum
