import ConLecheX86.M1.Store

namespace ConLecheX86.Hand.Lp

open ConLecheX86.Model

/-! ## 4. The mask of a name set over a dictionary -/

/-- The mask of the name set `N` over the dictionary `D`: bit `j` is set iff `j < D.length` and `D[j] ∈ N`. -/
def maskOf : List Handle → List Handle → Nat
  | [], _ => 0
  | d :: D, N => (if d ∈ N then 1 else 0) + 2 * maskOf D N

theorem maskOf_nil (N : List Handle) : maskOf [] N = 0 := rfl

theorem maskOf_cons (d : Handle) (D N : List Handle) :
    maskOf (d :: D) N = (if d ∈ N then 1 else 0) + 2 * maskOf D N := rfl

theorem testBit_maskOf : ∀ (D N : List Handle) (j : Nat),
    (maskOf D N).testBit j = true ↔ ∃ hj : j < D.length, D[j] ∈ N
  | [], N, j => by simp [maskOf]
  | d :: D, N, 0 => by
    rw [maskOf_cons, Nat.testBit_zero]
    have : ((if d ∈ N then 1 else 0) + 2 * maskOf D N) % 2 = if d ∈ N then 1 else 0 := by
      split <;> omega
    rw [this]
    by_cases hd : d ∈ N <;> simp [hd]
  | d :: D, N, j + 1 => by
    rw [maskOf_cons, Nat.testBit_succ]
    have : ((if d ∈ N then 1 else 0) + 2 * maskOf D N) / 2 = maskOf D N := by
      split <;> omega
    rw [this, testBit_maskOf D N j]
    simp

/-- The mask of a union is the OR of the masks. -/
theorem maskOf_append (D N₁ N₂ : List Handle) :
    maskOf D (N₁ ++ N₂) = maskOf D N₁ ||| maskOf D N₂ := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  constructor
  · rintro ⟨hj, hm⟩
    rcases List.mem_append.mp hm with h | h
    · exact Or.inl ⟨hj, h⟩
    · exact Or.inr ⟨hj, h⟩
  · rintro (⟨hj, h⟩ | ⟨hj, h⟩)
    · exact ⟨hj, List.mem_append_left _ h⟩
    · exact ⟨hj, List.mem_append_right _ h⟩

/-- A dictionary none of whose names is in `N` gives the empty mask. -/
theorem maskOf_disjoint : ∀ {E N : List Handle}, (∀ e ∈ E, e ∉ N) → maskOf E N = 0
  | [], _, _ => rfl
  | e :: E, N, hd => by
    rw [maskOf_cons, maskOf_disjoint (fun x hx => hd x (by simp [hx]))]
    simp [hd e (by simp)]

theorem maskOf_nil_right (D : List Handle) : maskOf D [] = 0 :=
  maskOf_disjoint (fun _ _ h => by simp at h)

/-- Growing the dictionary by names that are not in `N` leaves `N`'s mask unchanged. -/
theorem maskOf_append_dict : ∀ {D E N : List Handle}, (∀ n ∈ N, n ∉ E) → maskOf (D ++ E) N = maskOf D N
  | [], E, N, hd => by
    rw [List.nil_append, maskOf_nil]
    exact maskOf_disjoint (fun e he hn => hd e hn he)
  | d :: D, E, N, hd => by
    rw [List.cons_append, maskOf_cons, maskOf_cons, maskOf_append_dict hd]

/-- The mask of a new dictionary name, in the dictionary grown by it, is its bit. -/
theorem maskOf_new : ∀ {D : List Handle} {n : Handle}, n ∉ D → maskOf (D ++ [n]) [n] = 2 ^ D.length
  | [], n, _ => by simp [maskOf]
  | d :: D, n, hn => by
    have hdn : d ≠ n := fun h => hn (by simp [h])
    rw [List.cons_append, maskOf_cons, maskOf_new (fun h => hn (by simp [h])), List.length_cons,
      Nat.pow_succ]
    simp only [List.mem_singleton, hdn, ite_false]
    omega

/-- In an injective dictionary, the mask of the name `D[j]` is bit `j`. -/
theorem maskOf_single : ∀ {D : List Handle} {j : Nat} {p : Handle}, D.Nodup → (hj : j < D.length) →
    D[j] = p → maskOf D [p] = 2 ^ j
  | [], _, _, _, hj, _ => by simp at hj
  | d :: D, 0, p, hnd, _, hp => by
    simp only [List.getElem_cons_zero] at hp
    subst hp
    have hnot : d ∉ D := (List.nodup_cons.mp hnd).1
    rw [maskOf_cons, maskOf_disjoint (fun e he hm => hnot (by simp at hm; subst hm; exact he))]
    simp
  | d :: D, j + 1, p, hnd, hj, hp => by
    simp only [List.getElem_cons_succ] at hp
    have hnot : d ∉ D := (List.nodup_cons.mp hnd).1
    have hdp : d ≠ p := fun h => hnot (by rw [h, ← hp]; exact List.getElem_mem _)
    rw [maskOf_cons, maskOf_single (List.nodup_cons.mp hnd).2 (by simpa using hj) hp, Nat.pow_succ]
    simp only [List.mem_singleton, hdp, ite_false]
    omega

/-! ## 5. The subset test on masks -/

/-- **`subset_of_mask`.** For a set `N` of dictionary names: every set bit of its mask names a member of `P` iff
every name of `N` is in `P`. -/
theorem subset_of_mask {D N P : List Handle} (hND : ∀ n ∈ N, n ∈ D) :
    (∀ (j : Nat) (hj : j < D.length), (maskOf D N).testBit j = true → D[j] ∈ P) ↔ ∀ n ∈ N, n ∈ P := by
  constructor
  · intro H n hn
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp (hND n hn)
    have := H j hj ((testBit_maskOf D N j).mpr ⟨hj, by rw [hje]; exact hn⟩)
    rw [hje] at this
    exact this
  · intro H j hj hb
    obtain ⟨_, hm⟩ := (testBit_maskOf D N j).mp hb
    exact H _ hm

/-- The OR of two mask words is the mask word of the union. -/
theorem toNat_or_mask {D N₁ N₂ : List Handle} {m₁ m₂ : BitVec 64} (h₁ : m₁.toNat = maskOf D N₁)
    (h₂ : m₂.toNat = maskOf D N₂) : (m₁ ||| m₂).toNat = maskOf D (N₁ ++ N₂) := by
  rw [BitVec.toNat_or, h₁, h₂, maskOf_append]

end ConLecheX86.Hand.Lp
