import ConLeche.Verify.Cached.PureRun

/-!
# Recombination: when every part of a file is accepted, the whole file is accepted

The parallel checker divides the declarations of a file among several runs of `cl_fold`. Each run checks the
declarations of its own range and only records the ones before it. So what its yes can say about a declaration has a
condition: IF everything before it is accepted, THEN it is accepted (`WorkerClaim`).

The theorems here say that these conditional answers are enough: when every declaration is in the range of some worker,
con-leche's plain checking function accepts the whole list (`recombine`). They speak of con-leche only. Nothing here
says that a worker's yes means `WorkerClaim`; that is a statement about the assembly, and it is not proved yet.
-/

open ConLeche

namespace Doppio.Par

/-- The environment that the records before position `k` install. -/
abbrev envAt (ds : List Declaration) (k : Nat) : Env := streamEnv (ds.take k)

/-- **What one worker's yes says**: for every position that it owns, IF con-leche accepts everything before it, THEN
con-leche accepts the record there. -/
def WorkerClaim (pins : List NatOpPinSet) (ds : List Declaration) (own : Nat → Prop) : Prop :=
  ∀ k (hk : k < ds.length), own k →
    PureRun pins (ds.take k) Env.empty (envAt ds k) →
    ∃ E', checkDecl .verified (pureOps .verified) pins (envAt ds k) ds[k] = .ok E'

/-- When every position has an owner whose claim holds, every beginning of the list is accepted. -/
theorem prefix_run {pins : List NatOpPinSet} {ds : List Declaration} {ι : Type}
    (own : ι → Nat → Prop)
    (cover : ∀ k, k < ds.length → ∃ w, own w k)
    (claims : ∀ w, WorkerClaim pins ds (own w)) :
    ∀ k, k ≤ ds.length → PureRun pins (ds.take k) Env.empty (envAt ds k) := by
  intro k
  induction k with
  | zero => intro _; exact .nil _
  | succ k ih =>
    intro hk
    have hlt : k < ds.length := hk
    have hrun := ih (Nat.le_of_lt hlt)
    obtain ⟨w, hw⟩ := cover k hlt
    obtain ⟨E', hE'⟩ := claims w k hlt hw hrun
    have h : PureRun pins (ds.take k ++ [ds[k]]) Env.empty E' := hrun.append (.cons hE' (.nil _))
    rw [List.take_append_getElem hlt] at h
    have he : E' = envAt ds (k + 1) := h.env
    exact he ▸ h

/-- A run is an acceptance by the fold. -/
theorem foldlM_of_pureRun {pins : List NatOpPinSet} {ds : List Declaration} {E E' : Env}
    (h : PureRun pins ds E E') :
    ds.foldlM (checkDecl .verified (pureOps .verified) pins) E = .ok E' := by
  induction h with
  | nil => rfl
  | cons hs _ ih => simp only [List.foldlM, hs, Bind.bind, Except.bind]; exact ih

/-- **Recombination.** Every position is owned by some worker, and every worker's claim holds: con-leche's plain
checking function accepts the whole list. -/
theorem recombine {pins : List NatOpPinSet} {ds : List Declaration} {ι : Type}
    (own : ι → Nat → Prop)
    (cover : ∀ k, k < ds.length → ∃ w, own w k)
    (claims : ∀ w, WorkerClaim pins ds (own w)) :
    checkDeclsPure .verified (pureOps .verified) pins ds = .ok (streamEnv ds) := by
  have h := prefix_run own cover claims ds.length (Nat.le_refl _)
  rw [envAt, List.take_length] at h
  exact foldlM_of_pureRun h

/-- Ranges that begin at 0, continue each other and end beyond `n` leave no number below `n` out. The cut points need
not be in ascending order. -/
theorem ranges_cover : ∀ (cuts : List Nat) (n a : Nat), cuts.head? = some a →
    (∃ c, cuts.getLast? = some c ∧ n ≤ c) → ∀ k, a ≤ k → k < n →
    ∃ i, i + 1 < cuts.length ∧ cuts[i]! ≤ k ∧ k < cuts[i + 1]!
  | [], _, _, h, _, _, _, _ => by simp at h
  | [c], n, a, h, ⟨d, hd, hn⟩, k, ha, hk => by simp at h hd; omega
  | c :: d :: rest, n, a, h, hlast, k, ha, hk => by
    simp at h
    subst h
    by_cases hkd : k < d
    · exact ⟨0, by simp, by simpa using ha, by simpa using hkd⟩
    · obtain ⟨i, hi, h1, h2⟩ := ranges_cover (d :: rest) n d rfl (by simpa using hlast) k (by omega) hk
      exact ⟨i + 1, by simpa using hi, by simpa using h1, by simpa using h2⟩

/-- **The form for ranges**: the cut points begin with 0 and end with a number that no position reaches; worker `i` has
the range from cut `i` to cut `i + 1`. -/
theorem recombine_ranges {pins : List NatOpPinSet} {ds : List Declaration} (cuts : List Nat)
    (h0 : cuts.head? = some 0) (hlast : ∃ c, cuts.getLast? = some c ∧ ds.length ≤ c)
    (claims : ∀ i, i + 1 < cuts.length →
      WorkerClaim pins ds (fun k => cuts[i]! ≤ k ∧ k < cuts[i + 1]!)) :
    checkDeclsPure .verified (pureOps .verified) pins ds = .ok (streamEnv ds) :=
  recombine (ι := { i : Nat // i + 1 < cuts.length })
    (fun i k => cuts[i.1]! ≤ k ∧ k < cuts[i.1 + 1]!)
    (fun k hk => by
      obtain ⟨i, hi, h⟩ := ranges_cover cuts ds.length 0 h0 hlast k (Nat.zero_le _) hk
      exact ⟨⟨i, hi⟩, h⟩)
    (fun i => claims i.1 i.2)

/-- Some range is the last one that starts at or before `k`. -/
theorem last_start (lo : Nat → Nat) (k : Nat) (h0 : lo 0 ≤ k) :
    ∀ n, ∃ i, i ≤ n ∧ lo i ≤ k ∧ (i = n ∨ k < lo (i + 1))
  | 0 => ⟨0, Nat.le_refl _, h0, .inl rfl⟩
  | n + 1 => by
    obtain ⟨i, hi, h1, h2⟩ := last_start lo k h0 n
    by_cases h : k < lo (i + 1)
    · exact ⟨i, by omega, h1, .inr h⟩
    · obtain rfl : i = n := h2.resolve_right h
      exact ⟨i + 1, Nat.le_refl _, by omega, .inl rfl⟩

/-- **The form of the loop in `checker/par/start/_start.s`**: ranges 0 to `n`; range 0 starts at 0; each ends where the
next one starts, wherever that is; the last ends at 2^64-1. -/
theorem recombine_loop {pins : List NatOpPinSet} {ds : List Declaration} (n : Nat) (lo : Nat → Nat)
    (h0 : lo 0 = 0) (hlen : ds.length ≤ 2 ^ 64 - 1)
    (claims : ∀ i, i ≤ n →
      WorkerClaim pins ds (fun k => lo i ≤ k ∧ k < if i = n then 2 ^ 64 - 1 else lo (i + 1))) :
    checkDeclsPure .verified (pureOps .verified) pins ds = .ok (streamEnv ds) :=
  recombine (ι := { i : Nat // i ≤ n })
    (fun i k => lo i.1 ≤ k ∧ k < if i.1 = n then 2 ^ 64 - 1 else lo (i.1 + 1))
    (fun k hk => by
      obtain ⟨i, hi, h1, h2⟩ := last_start lo k (by omega) n
      refine ⟨⟨i, hi⟩, h1, ?_⟩
      by_cases h : i = n
      · simp only [h, ite_true]; omega
      · simpa only [h, ite_false] using h2.resolve_left h)
    (fun i => claims i.1 i.2)

end Doppio.Par

#print axioms Doppio.Par.recombine
#print axioms Doppio.Par.recombine_ranges
#print axioms Doppio.Par.recombine_loop
