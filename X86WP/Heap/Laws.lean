module

public import X86WP.Heap.Basic

@[expose] public section

namespace X86WP.Heap

/-! ## Cells -/

namespace Heap

theorem CellDisjoint.symm {c₁ c₂ : Option HeapCell} (h : CellDisjoint c₁ c₂) : CellDisjoint c₂ c₁ := by
  rcases h with h | h | ⟨b, h1, h2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨b, h2, h1⟩)

theorem CellDisjoint.or_comm {c₁ c₂ : Option HeapCell} (h : CellDisjoint c₁ c₂) :
    c₁.or c₂ = c₂.or c₁ := by
  rcases h with h | h | ⟨b, h1, h2⟩ <;> subst_vars <;> simp

theorem CellDisjoint.or_left {c₁ c₂ c₃ : Option HeapCell} :
    CellDisjoint (c₁.or c₂) c₃ ↔ CellDisjoint c₁ c₃ ∧ (c₁ = none → CellDisjoint c₂ c₃) := by
  cases c₁ <;> simp [CellDisjoint]

theorem CellDisjoint.none_left (c : Option HeapCell) : CellDisjoint none c := Or.inl rfl
theorem CellDisjoint.none_right (c : Option HeapCell) : CellDisjoint c none := Or.inr (Or.inl rfl)

/-- A read-write cell sits beside nothing. -/
theorem CellDisjoint.rw_left {b : BitVec 8} {c : Option HeapCell} :
    CellDisjoint (some (.rw b)) c ↔ c = none := by
  simp [CellDisjoint]

/-! ## Disjointness and union -/

@[simp] theorem union_phys (h₁ h₂ : Heap) (a : BitVec 64) :
    (h₁.union h₂).phys a = (h₁.phys a).or (h₂.phys a) := rfl

@[simp] theorem union_mapped (h₁ h₂ : Heap) (a : BitVec 64) :
    (h₁.union h₂).mapped a = (h₁.mapped a || h₂.mapped a) := rfl

@[simp] theorem empty_phys (a : BitVec 64) : Heap.empty.phys a = none := rfl
@[simp] theorem empty_mapped (a : BitVec 64) : Heap.empty.mapped a = false := rfl

theorem Disjoint.symm {h₁ h₂ : Heap} (h : h₁.Disjoint h₂) : h₂.Disjoint h₁ :=
  ⟨fun a => (h.1 a).symm, fun a => (h.2 a).symm⟩

theorem disjoint_comm {h₁ h₂ : Heap} : h₁.Disjoint h₂ ↔ h₂.Disjoint h₁ := ⟨Disjoint.symm, Disjoint.symm⟩

theorem union_comm {h₁ h₂ : Heap} (h : h₁.Disjoint h₂) : h₁.union h₂ = h₂.union h₁ := by
  ext a
  · simp [(h.1 a).or_comm]
  · simp [Bool.or_comm]

theorem union_assoc (h₁ h₂ h₃ : Heap) : (h₁.union h₂).union h₃ = h₁.union (h₂.union h₃) := by
  ext a
  · simp [Option.or_assoc]
  · simp [Bool.or_assoc]

@[simp] theorem empty_union (h : Heap) : Heap.empty.union h = h := by
  ext a <;> simp

@[simp] theorem union_empty (h : Heap) : h.union Heap.empty = h := by
  ext a <;> simp

theorem disjoint_empty (h : Heap) : h.Disjoint Heap.empty :=
  ⟨fun _ => CellDisjoint.none_right _, fun _ => Or.inr rfl⟩

theorem empty_disjoint (h : Heap) : Heap.empty.Disjoint h :=
  ⟨fun _ => CellDisjoint.none_left _, fun _ => Or.inl rfl⟩

theorem disjoint_union_left {h₁ h₂ h₃ : Heap} (h12 : h₁.Disjoint h₂) :
    (h₁.union h₂).Disjoint h₃ ↔ h₁.Disjoint h₃ ∧ h₂.Disjoint h₃ := by
  constructor
  · intro h
    refine ⟨⟨fun a => ?_, fun a => ?_⟩, ⟨fun a => ?_, fun a => ?_⟩⟩
    · have := h.1 a; simp only [union_phys] at this
      exact (CellDisjoint.or_left.mp this).1
    · have := h.2 a; simp only [union_mapped, Bool.or_eq_false_iff] at this
      rcases this with h' | h'
      · exact Or.inl h'.1
      · exact Or.inr h'
    · have h1 := h.1 a; have h2 := h12.1 a; simp only [union_phys] at h1
      cases hc : h₁.phys a with
      | none => rw [hc] at h1; simpa using h1
      | some c =>
        rw [hc] at h1 h2
        rcases h2 with h2 | h2 | ⟨b, h2a, h2b⟩
        · cases h2
        · rw [h2]; exact CellDisjoint.none_left _
        · rw [h2b]; cases h2a
          rcases h1 with h1 | h1 | ⟨b', h1a, h1b⟩
          · simp at h1
          · rw [h1]; exact CellDisjoint.none_right _
          · simp only [Option.some_or, Option.some.injEq] at h1a
            cases h1a; exact Or.inr (Or.inr ⟨b, rfl, h1b⟩)
    · have := h.2 a; simp only [union_mapped, Bool.or_eq_false_iff] at this
      rcases this with h' | h'
      · exact Or.inl h'.2
      · exact Or.inr h'
  · rintro ⟨h13, h23⟩
    refine ⟨fun a => ?_, fun a => ?_⟩
    · simp only [union_phys]
      cases hc : h₁.phys a with
      | none => simpa using h23.1 a
      | some c => have := h13.1 a; rw [hc] at this; simpa using this
    · simp only [union_mapped, Bool.or_eq_false_iff]
      rcases h13.2 a with h | h
      · rcases h23.2 a with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr h'
      · exact Or.inr h

theorem disjoint_union_right {h₁ h₂ h₃ : Heap} (h23 : h₂.Disjoint h₃) :
    h₁.Disjoint (h₂.union h₃) ↔ h₁.Disjoint h₂ ∧ h₁.Disjoint h₃ := by
  rw [disjoint_comm, disjoint_union_left h23, disjoint_comm (h₁ := h₂), disjoint_comm (h₁ := h₃)]

end Heap

/-! ## Assertions -/

namespace SepProp

open Heap

theorem entails_refl (P : SepProp) : P ⊢ P := fun _ h => h

theorem entails_trans {P Q R : SepProp} (h1 : P ⊢ Q) (h2 : Q ⊢ R) : P ⊢ R := fun h hp => h2 h (h1 h hp)

theorem sepConj_comm (P Q : SepProp) : (P ∗ Q) = (Q ∗ P) := by
  have key : ∀ P Q : SepProp, P ∗ Q ⊢ Q ∗ P := by
    rintro P Q h ⟨h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₂, h₁, hd.symm, union_comm hd, hq, hp⟩
  ext h; exact ⟨key P Q h, key Q P h⟩

theorem sepConj_assoc (P Q R : SepProp) : ((P ∗ Q) ∗ R) = (P ∗ (Q ∗ R)) := by
  ext h; constructor
  · rintro ⟨h12, h₃, hd, rfl, ⟨h₁, h₂, hd12, rfl, hp, hq⟩, hr⟩
    have ⟨h13, h23⟩ := (disjoint_union_left hd12).mp hd
    exact ⟨h₁, h₂.union h₃, (disjoint_union_right h23).mpr ⟨hd12, h13⟩, union_assoc _ _ _,
      hp, h₂, h₃, h23, rfl, hq, hr⟩
  · rintro ⟨h₁, h23, hd, rfl, hp, ⟨h₂, h₃, hd23, rfl, hq, hr⟩⟩
    have ⟨h12, h13⟩ := (disjoint_union_right hd23).mp hd
    exact ⟨h₁.union h₂, h₃, (disjoint_union_left h12).mpr ⟨h13, hd23⟩, (union_assoc _ _ _).symm,
      ⟨h₁, h₂, h12, rfl, hp, hq⟩, hr⟩

theorem sepConj_left_comm (P Q R : SepProp) : (P ∗ (Q ∗ R)) = (Q ∗ (P ∗ R)) := by
  rw [← sepConj_assoc, sepConj_comm P Q, sepConj_assoc]

@[simp] theorem emp_sepConj (P : SepProp) : (emp ∗ P) = P := by
  ext h; constructor
  · rintro ⟨h₁, h₂, _, rfl, rfl, hp⟩; simpa using hp
  · intro hp; exact ⟨Heap.empty, h, empty_disjoint h, (empty_union h).symm, rfl, hp⟩

@[simp] theorem sepConj_emp (P : SepProp) : (P ∗ emp) = P := by
  rw [sepConj_comm, emp_sepConj]

theorem sepConj_mono {P P' Q Q' : SepProp} (hP : P ⊢ P') (hQ : Q ⊢ Q') : P ∗ Q ⊢ P' ∗ Q' := by
  rintro h ⟨h₁, h₂, hd, rfl, hp, hq⟩
  exact ⟨h₁, h₂, hd, rfl, hP _ hp, hQ _ hq⟩

theorem sepConj_mono_left {P P' Q : SepProp} (hP : P ⊢ P') : P ∗ Q ⊢ P' ∗ Q :=
  sepConj_mono hP (entails_refl Q)

theorem sepConj_mono_right {P Q Q' : SepProp} (hQ : Q ⊢ Q') : P ∗ Q ⊢ P ∗ Q' :=
  sepConj_mono (entails_refl P) hQ

theorem pure_sepConj (φ : Prop) (P : SepProp) : (⌜φ⌝ ∗ P) = ⟨fun h => φ ∧ P.holds h⟩ := by
  ext h; constructor
  · rintro ⟨h₁, h₂, _, rfl, ⟨rfl, hφ⟩, hp⟩; simpa [hφ] using hp
  · rintro ⟨hφ, hp⟩; exact ⟨Heap.empty, h, empty_disjoint h, (empty_union h).symm, ⟨rfl, hφ⟩, hp⟩

theorem pure_intro {φ : Prop} (hφ : φ) {P : SepProp} : P ⊢ ⌜φ⌝ ∗ P := by
  intro h hp; rw [pure_sepConj]; exact ⟨hφ, hp⟩

theorem pure_elim {φ : Prop} {P Q : SepProp} (h : φ → P ⊢ Q) : ⌜φ⌝ ∗ P ⊢ Q := by
  intro hh hp; rw [pure_sepConj] at hp; exact h hp.1 _ hp.2

theorem sepExists_sepConj {α : Sort _} (P : α → SepProp) (Q : SepProp) :
    ((∃∗ x, P x) ∗ Q) = (∃∗ x, P x ∗ Q) := by
  ext h; constructor
  · rintro ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩; exact ⟨x, h₁, h₂, hd, rfl, hp, hq⟩
  · rintro ⟨x, h₁, h₂, hd, rfl, hp, hq⟩; exact ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩

theorem sepConj_sepExists {α : Sort _} (P : SepProp) (Q : α → SepProp) :
    (P ∗ (∃∗ x, Q x)) = (∃∗ x, P ∗ Q x) := by
  rw [sepConj_comm, sepExists_sepConj]; congr; funext x; rw [sepConj_comm]

theorem sepExists_intro {α : Sort _} {P : α → SepProp} (x : α) : P x ⊢ ∃∗ y, P y :=
  fun _ h => ⟨x, h⟩

theorem sepExists_elim {α : Sort _} {P : α → SepProp} {Q : SepProp} (h : ∀ x, P x ⊢ Q) :
    (∃∗ y, P y) ⊢ Q := fun _ ⟨x, hx⟩ => h x _ hx

theorem entails_anyHeap (P : SepProp) : P ⊢ anyHeap := fun _ _ => trivial

/-- `anyHeap` absorbs: `P ∗ anyHeap ⊢ anyHeap`. -/
theorem sepConj_anyHeap (P : SepProp) : P ∗ anyHeap ⊢ anyHeap := entails_anyHeap _

/-! ## Satisfaction -/

theorem Satisfies.mono {P Q : SepProp} {m : Mem 64} (hPQ : P ⊢ Q) (h : m ⊨ P) : m ⊨ Q :=
  let ⟨hh, hp, hm⟩ := h; ⟨hh, hPQ _ hp, hm⟩

theorem satisfies_emp (m : Mem 64) : m ⊨ emp :=
  ⟨Heap.empty, rfl, fun _ _ h => by simp at h⟩

end SepProp

end X86WP.Heap
