import ConLecheX86.Prove.F10.HoistCutsC16

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F10.HoistC16

/-! ## The generation count -/

theorem genOf_le (M : Nat) (tg : Std.HashMap Nat Nat) : genOf M tg ≤ M := by
  unfold genOf
  have h := List.countP_le_length (p := fun q => tg[q]?.isSome) (l := List.range M)
  rwa [List.length_range] at h

theorem genOf_empty (M : Nat) : genOf M (∅ : Std.HashMap Nat Nat) = 0 := by
  simp [genOf]

private theorem genOf_succ (M : Nat) (tg : Std.HashMap Nat Nat) :
    genOf (M + 1) tg = genOf M tg + (if tg[M]?.isSome then 1 else 0) := by
  simp only [genOf, List.range_succ, List.countP_append, List.countP_singleton]

private theorem genOf_insert_gen (M k i : Nat) (tg : Std.HashMap Nat Nat) (hn : tg[k]? = none) :
    genOf M (tg.insert k i) = genOf M tg + (if k < M then 1 else 0) := by
  induction M with
  | zero => simp [genOf]
  | succ M ih =>
    rw [genOf_succ, genOf_succ, ih, Std.HashMap.getElem?_insert]
    by_cases hkM : k = M
    · subst hkM
      simp [hn]
    · have hb : (k == M) = false := by simpa using hkM
      simp only [hb, Bool.false_eq_true, ite_false]
      by_cases h1 : k < M
      · have h2 : k < M + 1 := by omega
        simp only [h1, h2, ite_true]; omega
      · have h2 : ¬ k < M + 1 := by omega
        simp only [h1, h2, ite_false]; omega

theorem genOf_insert {M k i : Nat} {tg : Std.HashMap Nat Nat} (hk : k < M) (hn : tg[k]? = none) :
    genOf M (tg.insert k i) = genOf M tg + 1 := by
  rw [genOf_insert_gen M k i tg hn]
  simp [hk]

/-! ## The op names -/

theorem isNatOpH_opName {st : Store} {d : DeclH} {c : Name} (h : isNatOpH st d = some c) :
    ∃ g, g < 15 ∧ c = opName g := by
  cases d with
  | defnDecl cv v hh =>
    simp only [isNatOpH] at h
    split at h
    · rename_i n _
      split at h
      · rename_i hcon
        cases h
        have hmem : c ∈ opNames := by
          simp only [opNames, List.mem_append]
          simp only [Bool.or_eq_true, List.contains_iff_mem] at hcon
          rcases hcon with h | h
          · exact Or.inr h
          · exact Or.inl h
        obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.1 hmem
        refine ⟨i, opNames_length ▸ hi, ?_⟩
        simp only [opName, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hci, Option.getD_some]
      · cases h
    · cases h
  | _ => simp [isNatOpH] at h

/-! ## H3's prefixes -/

theorem preL_zero (M : Nat) (tg : Std.HashMap Nat Nat) : preL M tg 0 = [] := by
  simp [preL]

theorem preL_succ (M : Nat) (tg : Std.HashMap Nat Nat) (p : Nat) :
    preL M tg (p + 1) = preL M tg p ++ mergeAt M tg p := by
  simp only [preL, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem preL_full (M : Nat) (tg : Std.HashMap Nat Nat) : preL M tg M = mergeList M tg := by
  rfl

theorem mergeAt_eq (M : Nat) (tg : Std.HashMap Nat Nat) (p : Nat) :
    mergeAt M tg p = filtL tg p M ++ (if tg[p]? = none then [p] else []) := by
  rfl

theorem filtL_start (tg : Std.HashMap Nat Nat) (p : Nat) : filtL tg p (p + 1) = [] := by
  simp [filtL]

theorem filtL_succ (tg : Std.HashMap Nat Nat) {p q : Nat} (hq : p < q) :
    filtL tg p (q + 1) = filtL tg p q ++ (if tg[q]? = some p then [q] else []) := by
  unfold filtL
  rw [show q + 1 - (p + 1) = (q - (p + 1)) + 1 by omega, List.range'_concat, List.filter_append]
  rw [show p + 1 + 1 * (q - (p + 1)) = q by omega]
  congr 1
  by_cases hq' : tg[q]? = some p
  · simp [hq']
  · simp [hq']

theorem preL_le {M : Nat} {tg : Std.HashMap Nat Nat} (h : ∀ q t, tg[q]? = some t → t < q ∧ q < M) {p : Nat}
    (hp : p ≤ M) : (preL M tg p).length ≤ M := by
  have hmono : ∀ d, (preL M tg p).length ≤ (preL M tg (p + d)).length := by
    intro d
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      rw [← Nat.add_assoc, preL_succ, List.length_append]
      omega
  have hfull := hmono (M - p)
  rw [show p + (M - p) = M by omega, preL_full, (mergeList_perm M tg h).length_eq, List.length_range] at hfull
  exact hfull

/-! ## The frame's words -/

variable [XHost]

omit [XHost] in
/-- `k` owned cells are `k` words. -/
theorem cells_words (a : BitVec 64) (k : Nat) :
    cells a k = (∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws)) := by
  induction k generalizing a with
  | zero =>
    ext hp
    constructor
    · intro hh
      refine ⟨[], ?_⟩
      dsimp only
      rw [pure_sepConj]
      exact ⟨rfl, hh⟩
    · rintro ⟨ws, hws⟩
      dsimp only at hws
      rw [pure_sepConj] at hws
      obtain ⟨hl, hw⟩ := hws
      rw [List.length_eq_zero_iff] at hl
      subst hl
      exact hw
  | succ k ih =>
    rw [cells_succ]
    ext hp
    constructor
    · rintro ⟨v, h1, h2, hd, rfl, hv, hc⟩
      rw [ih] at hc
      obtain ⟨ws, hws⟩ := hc
      dsimp only at hws
      rw [pure_sepConj] at hws
      obtain ⟨hl, hw⟩ := hws
      refine ⟨v :: ws, ?_⟩
      dsimp only
      rw [pure_sepConj]
      exact ⟨by simp [hl], h1, h2, hd, rfl, hv, hw⟩
    · rintro ⟨ws, hws⟩
      dsimp only at hws
      rw [pure_sepConj] at hws
      obtain ⟨hl, hw⟩ := hws
      cases ws with
      | nil => simp at hl
      | cons v ws =>
        obtain ⟨h1, h2, hd, rfl, hv, hw2⟩ := hw
        refine ⟨v, h1, h2, hd, rfl, hv, ?_⟩
        rw [ih]
        refine ⟨ws, ?_⟩
        dsimp only
        rw [pure_sepConj]
        exact ⟨by simpa using hl, hw2⟩

/-- An owned region of `8 k` bytes is `k` words. -/
theorem region_words (a : BitVec 64) (k : Nat) (h : 8 * k ≤ 2 ^ 64) :
    memRegion a (8 * k) = (∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws)) := by
  rw [memRegion_cells a k h]
  exact cells_words a k

/-- A word list is an owned region of its bytes. -/
theorem words_region (a : BitVec 64) (ws : List (BitVec 64)) : (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  rw [pointsToWords64_eq_pointsToBytes, ← unpackL_length]
  exact pointsToBytes_memRegion a (unpackL ws)

end ConLecheX86.Prove.F10.HoistC16
