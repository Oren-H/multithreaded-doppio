module

public import X86WP.Heap.Bridge

open Kraken.X64

@[expose] public section

namespace X86WP.Heap

open SepProp

/-- The bytes of `m` at the addresses where `h` has no cell, as read-write cells. -/
def Heap.outside (h : Heap) (m : Mem 64) : Heap :=
  { phys := fun a => if h.phys a = none then (m.get? a).map (fun b => .rw b.toBitVec) else none }

theorem Heap.disjoint_outside (h : Heap) (m : Mem 64) : h.Disjoint (h.outside m) := by
  refine ⟨fun a => ?_, fun a => Or.inr rfl⟩
  by_cases ha : h.phys a = none
  · exact Or.inl ha
  · right; left; simp [Heap.outside, ha]

theorem Heap.kmatches_outside (h : Heap) (m : Mem 64) : (h.outside m).KMatches m := by
  intro a c hc
  simp only [Heap.outside] at hc
  split at hc
  · cases hm : m.get? a with
    | none => rw [hm] at hc; cases hc
    | some b => rw [hm] at hc; simp at hc; subst hc; simp [hm, HeapCell.byte]
  · cases hc

end X86WP.Heap
