import ConLecheX86.Hand.Lp.Used

open Kraken.X64

namespace ConLecheX86.Hand.Lp

open ConLecheX86.Model

/-! ## 1. The claim of a pair of mask words -/

/-- **The claim of the mask pair `(m1, m2)` for the optional set `o` over the dictionaries `D` and `D2`**: when bit
63 of `m2` is clear, `o` is a set `N` whose names are those of a part `N1` of `D`, with mask `m1`, and a part `N2` of
`D2`, with mask `m2`. -/
def Claim2 (D D2 : List Handle) (o : Option (List Handle)) (m1 m2 : BitVec 64) : Prop :=
  m2.getMsbD 0 = false → ∃ N N1 N2, o = some N ∧ m1.toNat = maskOf D N1 ∧ m2.toNat = maskOf D2 N2 ∧
    (∀ n ∈ N1, n ∈ D) ∧ (∀ n ∈ N2, n ∈ D2) ∧ ∀ n, n ∈ N ↔ n ∈ N1 ∨ n ∈ N2

theorem Claim2.of_msb {D D2 : List Handle} {o : Option (List Handle)} {m1 m2 : BitVec 64}
    (h : m2.getMsbD 0 = true) : Claim2 D D2 o m1 m2 := fun h' => by rw [h] at h'; cases h'

/-- The empty set's claim: the words 0 and 0. -/
theorem Claim2.nil (D D2 : List Handle) : Claim2 D D2 (some []) 0#64 0#64 :=
  fun _ => ⟨[], [], [], rfl, by rw [maskOf_nil_right]; rfl, by rw [maskOf_nil_right]; rfl,
    fun _ h => (by simp at h), fun _ h => (by simp at h), fun n => by simp⟩

/-- The claim of a union: the ORs of the words. -/
theorem Claim2.cat {D D2 : List Handle} {o₁ o₂ : Option (List Handle)} {a₁ b₁ a₂ b₂ : BitVec 64}
    (h₁ : Claim2 D D2 o₁ a₁ b₁) (h₂ : Claim2 D D2 o₂ a₂ b₂) :
    Claim2 D D2 (cat2 o₁ o₂) (a₁ ||| a₂) (b₁ ||| b₂) := by
  intro hb
  rw [BitVec.getMsbD_or, Bool.or_eq_false_iff] at hb
  obtain ⟨N, P, Q, e₁, ha₁, hb₁, hP, hQ, hN⟩ := h₁ hb.1
  obtain ⟨N', P', Q', e₂, ha₂, hb₂, hP', hQ', hN'⟩ := h₂ hb.2
  subst e₁ e₂
  refine ⟨N ++ N', P ++ P', Q ++ Q', rfl, toNat_or_mask ha₁ ha₂, toNat_or_mask hb₁ hb₂, ?_, ?_, ?_⟩
  · intro n hn
    rcases List.mem_append.mp hn with h | h
    · exact hP n h
    · exact hP' n h
  · intro n hn
    rcases List.mem_append.mp hn with h | h
    · exact hQ n h
    · exact hQ' n h
  · intro n
    simp only [List.mem_append, hN, hN']
    constructor
    · rintro ((h | h) | (h | h)) <;> simp [h]
    · rintro ((h | h) | (h | h)) <;> simp [h]

/-- A claim holds over a longer injective second dictionary. -/
theorem Claim2.mono {D D2 E : List Handle} {o : Option (List Handle)} {m1 m2 : BitVec 64}
    (h : Claim2 D D2 o m1 m2) (hnd : (D2 ++ E).Nodup) : Claim2 D (D2 ++ E) o m1 m2 := by
  intro hb
  obtain ⟨N, P, Q, e, ha, hb2, hP, hQ, hN⟩ := h hb
  refine ⟨N, P, Q, e, ha, ?_, hP, fun n hn => List.mem_append_left _ (hQ n hn), hN⟩
  rw [hb2, maskOf_append_dict]
  intro n hn hE
  exact (List.nodup_append.mp hnd).2.2 n (hQ n hn) n hE rfl

/-- A claim holds over every injective second dictionary that extends it. -/
theorem Claim2.prefix {D D2 D2' : List Handle} {o : Option (List Handle)} {m1 m2 : BitVec 64}
    (h : Claim2 D D2 o m1 m2) (hp : D2 <+: D2') (hnd : D2'.Nodup) : Claim2 D D2' o m1 m2 := by
  obtain ⟨E, rfl⟩ := hp
  exact h.mono hnd

/-- A first-dictionary mask whose bit 63 is clear, with the word 0 beside it. -/
theorem Claim2.of_claim {D D2 : List Handle} {o : Option (List Handle)} {m : BitVec 64} (h : Claim D o m)
    (hb : m.getMsbD 0 = false) : Claim2 D D2 o m 0#64 := by
  intro _
  obtain ⟨N, e, hm, hs⟩ := h hb
  exact ⟨N, N, [], e, hm, by rw [maskOf_nil_right]; rfl, hs, fun _ h => (by simp at h), fun n => by simp⟩

/-- A name at index `j` of an injective first dictionary: the words `2 ^ j` and 0. -/
theorem Claim2.single1 {D D2 : List Handle} {j : Nat} {p : Handle} (hnd : D.Nodup) (hj : j < D.length)
    (hp : D[j] = p) {m : BitVec 64} (hm : m.toNat = 2 ^ j) : Claim2 D D2 (some [p]) m 0#64 := by
  intro _
  refine ⟨[p], [p], [], rfl, by rw [hm, maskOf_single hnd hj hp], by rw [maskOf_nil_right]; rfl, ?_,
    fun _ h => (by simp at h), fun n => by simp⟩
  intro n hn
  simp only [List.mem_singleton] at hn
  subst hn
  rw [← hp]
  exact List.getElem_mem _

/-- A name at index `j` of an injective second dictionary: the words 0 and `2 ^ j`. -/
theorem Claim2.single2 {D D2 : List Handle} {j : Nat} {p : Handle} (hnd : D2.Nodup) (hj : j < D2.length)
    (hp : D2[j] = p) {m : BitVec 64} (hm : m.toNat = 2 ^ j) : Claim2 D D2 (some [p]) 0#64 m := by
  intro _
  refine ⟨[p], [], [p], rfl, by rw [maskOf_nil_right]; rfl, by rw [hm, maskOf_single hnd hj hp],
    fun _ h => (by simp at h), ?_, fun n => by simp⟩
  intro n hn
  simp only [List.mem_singleton] at hn
  subst hn
  rw [← hp]
  exact List.getElem_mem _

/-! ## 2. The side table's invariant -/

/-- The claim of one side slot with key word `k` and mask words `m1`, `m2`. -/
def SlotOK2 (st : Store) (U : Handle → Option (List Handle)) (D D2 : List Handle) (k m1 m2 : BitVec 64) : Prop :=
  k ≠ 0 → st.nodes[k.toNat]? ≠ none ∧ Claim2 D D2 (U k.toNat) m1 m2

/-- The invariant of the second dictionary `D2` and the side table's words `ws` (slot `i`: key `ws[4i]`, masks
`ws[4i+1]`, `ws[4i+2]`). -/
def LpInv2 (st : Store) (U : Handle → Option (List Handle)) (D D2 : List Handle) (ws : List (BitVec 64)) :
    Prop :=
  D2.length ≤ 63 ∧ D2.Nodup ∧
    ∀ (i : Nat) (hi : 4 * i + 2 < ws.length), SlotOK2 st U D D2 ws[4 * i] ws[4 * i + 1] ws[4 * i + 2]

namespace LpInv2

variable {st : Store} {U : Handle → Option (List Handle)} {D D2 : List Handle} {ws : List (BitVec 64)}

/-- A side table of zero words holds the invariant with any short injective second dictionary. -/
theorem zero (hD : D2.length ≤ 63) (hnd : D2.Nodup) (n : Nat) : LpInv2 st U D D2 (List.replicate n 0) :=
  ⟨hD, hnd, fun _ _ hk => (hk (by simp)).elim⟩

/-- A new second-dictionary name keeps the invariant: every kept pair is unchanged. -/
theorem add {n : Handle} (hinv : LpInv2 st U D D2 ws) (hn : n ∉ D2) (hlen : D2.length < 63) :
    LpInv2 st U D (D2 ++ [n]) ws := by
  obtain ⟨_, hnd, hs⟩ := hinv
  have hnd' : (D2 ++ [n]).Nodup := by
    refine List.nodup_append.mpr ⟨hnd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_singleton] at hb
    subst hb; subst hab
    exact hn ha
  refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, hnd', fun i hi hk => ?_⟩
  obtain ⟨hnode, hm⟩ := hs i hi hk
  exact ⟨hnode, hm.mono hnd'⟩

/-- A side slot with a nonzero key gives the claim of its pair for the key's used names. -/
theorem hit (hinv : LpInv2 st U D D2 ws) {i : Nat} (hi : 4 * i + 2 < ws.length) (hk : ws[4 * i] ≠ 0) :
    Claim2 D D2 (U ws[4 * i].toNat) ws[4 * i + 1] ws[4 * i + 2] :=
  (hinv.2.2 i hi hk).2

/-- **`.write`.** Side slot `i` := (key `k`, masks `m1`, `m2`), with `k` a node of the store and the claim of the
pair for `k`'s used names. -/
theorem write (hinv : LpInv2 st U D D2 ws) (i : Nat) {k m1 m2 : BitVec 64}
    (hn : st.nodes[k.toNat]? ≠ none) (hm : Claim2 D D2 (U k.toNat) m1 m2) :
    LpInv2 st U D D2 (((ws.set (4 * i) k).set (4 * i + 1) m1).set (4 * i + 2) m2) := by
  obtain ⟨hD, hnd, hsl⟩ := hinv
  refine ⟨hD, hnd, fun j hj => ?_⟩
  simp only [List.length_set] at hj
  by_cases hij : i = j
  · subst hij
    have h1 : ¬ (4 * i + 2 = 4 * i) := by omega
    have h2 : ¬ (4 * i + 1 = 4 * i) := by omega
    have h3 : ¬ (4 * i + 2 = 4 * i + 1) := by omega
    simp only [List.getElem_set, h1, h2, h3, ite_false, ite_true]
    exact fun _ => ⟨hn, hm⟩
  · have a1 : ¬ (4 * i + 2 = 4 * j) := by omega
    have a2 : ¬ (4 * i + 1 = 4 * j) := by omega
    have a3 : ¬ (4 * i = 4 * j) := by omega
    have b1 : ¬ (4 * i + 2 = 4 * j + 1) := by omega
    have b2 : ¬ (4 * i + 1 = 4 * j + 1) := by omega
    have b3 : ¬ (4 * i = 4 * j + 1) := by omega
    have c1 : ¬ (4 * i + 2 = 4 * j + 2) := by omega
    have c2 : ¬ (4 * i + 1 = 4 * j + 2) := by omega
    have c3 : ¬ (4 * i = 4 * j + 2) := by omega
    simp only [List.getElem_set, a1, a2, a3, b1, b2, b3, c1, c2, c3, ite_false]
    exact hsl j hj

theorem length_le (hinv : LpInv2 st U D D2 ws) : D2.length ≤ 63 := hinv.1

theorem nodup (hinv : LpInv2 st U D D2 ws) : D2.Nodup := hinv.2.1

end LpInv2

end ConLecheX86.Hand.Lp
