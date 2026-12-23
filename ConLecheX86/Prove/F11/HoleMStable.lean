import ConLecheX86.Prove.F11.RfvC

open Kraken.X64

namespace ConLecheX86.Prove.F11.Rfv.HoleM

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link
open ConLecheX86.Prove.F11.Replace ConLecheX86.Prove.F11.Replace.RfvAux

/-- The run ended in its start store, or above its top. -/
def Gr (s s1 : Store) : Prop := s1 = s ∨ s.top < s1.top

theorem Gr.refl (s : Store) : Gr s s := Or.inl rfl

theorem Gr.le {s s1 : Store} (h : Gr s s1) : s.top ≤ s1.top := by
  rcases h with rfl | h
  · exact Nat.le_refl _
  · exact Nat.le_of_lt h

theorem Gr.trans {a b c : Store} (h1 : Gr a b) (h2 : Gr b c) : Gr a c := by
  rcases h1 with rfl | h1
  · exact h2
  · exact Or.inr (Nat.lt_of_lt_of_le h1 h2.le)

theorem Gr.antisymm {a b : Store} (h1 : Gr a b) (h2 : Gr b a) : b = a := by
  rcases h1 with h | h
  · exact h
  · have := h2.le; omega

/-! ## Interning -/

/-! ## Composition -/

theorem bind_gr {α β : Type} {run1 : Option (α × Store)} {run2 : α × Store → Option (β × Store)} {s s1 : Store}
    {r : β} (h : run1.bind run2 = some (r, s1)) (h1 : ∀ a sa, run1 = some (a, sa) → Gr s sa)
    (h2 : ∀ a sa r s1, run2 (a, sa) = some (r, s1) → Gr sa s1) : Gr s s1 := by
  obtain ⟨⟨a, sa⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp h
  exact (h1 a sa e1).trans (h2 a sa r s1 e2)

theorem map_gr {α β : Type} {run : Option (α × Store)} {g : α → β} {s s1 : Store} {r : β}
    (h : run.map (fun p => (g p.1, p.2)) = some (r, s1)) (h1 : ∀ a sa, run = some (a, sa) → Gr s sa) :
    Gr s s1 := by
  obtain ⟨⟨a, sa⟩, e1, e2⟩ := Option.map_eq_some_iff.mp h
  cases e2
  exact h1 a sa e1

/-- The stable half of a bind: both parts were stable. -/
theorem bind_split {α β : Type} {run1 : Option (α × Store)} {run2 : α × Store → Option (β × Store)} {s : Store}
    {r : β} (h : run1.bind run2 = some (r, s)) (h1 : ∀ a sa, run1 = some (a, sa) → Gr s sa)
    (h2 : ∀ a sa r s1, run2 (a, sa) = some (r, s1) → Gr sa s1) :
    ∃ a, run1 = some (a, s) ∧ run2 (a, s) = some (r, s) := by
  obtain ⟨⟨a, sa⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp h
  have hg1 := h1 a sa e1
  have hg2 := h2 a sa r s e2
  have he : sa = s := hg1.antisymm hg2
  subst he
  exact ⟨a, e1, e2⟩

theorem map_split {α β : Type} {run : Option (α × Store)} {g : α → β} {s : Store} {r : β}
    (h : run.map (fun p => (g p.1, p.2)) = some (r, s)) : ∃ a, run = some (a, s) ∧ r = g a := by
  obtain ⟨⟨a, sa⟩, e1, e2⟩ := Option.map_eq_some_iff.mp h
  cases e2
  exact ⟨a, e1, rfl⟩

/-! ## `mkAppNW` -/

/-! ## The guards of `rfv` (no `WF`: read from a success) -/

section Guards

variable {f : FvMap} {h : Handle} {s : Store} {p : Handle × Store}

end Guards

/-! ## `Gr` for every run of the models -/

/-! ## Stable runs re-run in every larger store -/

end ConLecheX86.Prove.F11.Rfv.HoleM
