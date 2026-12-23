module

public import X86WP.Heap.Pick

open Kraken.X64

@[expose] public section

namespace X86WP.Heap

open SepProp

theorem regionHeap_disjoint {a : BitVec 64} {i j : Nat} (hij : i + j ≤ 2 ^ 64) (f g : BitVec 64 → BitVec 8) :
    (regionHeap a i f).Disjoint (regionHeap (a + BitVec.ofNat 64 i) j g) := by
  refine ⟨fun x => ?_, fun x => Or.inl rfl⟩
  by_cases hx : InRegion a i x
  · right; left
    have : ¬ InRegion (a + BitVec.ofNat 64 i) j x := by
      unfold InRegion at hx ⊢; bv_omega
    simp only [regionHeap, if_neg this]
  · left; simp only [regionHeap, if_neg hx]

theorem regionHeap_union {a : BitVec 64} {i j : Nat} (hij : i + j ≤ 2 ^ 64) (f g : BitVec 64 → BitVec 8) :
    (regionHeap a i f).union (regionHeap (a + BitVec.ofNat 64 i) j g) =
      regionHeap a (i + j) (fun x => if InRegion a i x then f x else g x) := by
  apply Heap.ext
  · funext x
    simp only [Heap.union_phys, regionHeap]
    by_cases hx : InRegion a i x
    · have h2 : InRegion a (i + j) x := by unfold InRegion at hx ⊢; omega
      rw [if_pos hx, if_pos h2, if_pos hx]; rfl
    · rw [if_neg hx, Option.none_or]
      by_cases hy : InRegion (a + BitVec.ofNat 64 i) j x
      · have h2 : InRegion a (i + j) x := by unfold InRegion at hx hy ⊢; bv_omega
        rw [if_pos hy, if_pos h2, if_neg hx]
      · have h2 : ¬ InRegion a (i + j) x := by unfold InRegion at hx hy ⊢; bv_omega
        rw [if_neg hy, if_neg h2]
  · funext x; rfl

/-- An owned region is its first `i` bytes beside the next `j`. -/
theorem memRegion_split (a : BitVec 64) (i j : Nat) (hij : i + j ≤ 2 ^ 64) :
    memRegion a (i + j) = memRegion a i ∗ memRegion (a + BitVec.ofNat 64 i) j := by
  ext h
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨regionHeap a i f, regionHeap (a + BitVec.ofNat 64 i) j f, regionHeap_disjoint hij f f, ?_,
      ⟨f, rfl⟩, ⟨f, rfl⟩⟩
    rw [regionHeap_union hij]
    congr 1; funext x; split <;> rfl
  · rintro ⟨h₁, h₂, _, rfl, ⟨f, rfl⟩, ⟨g, rfl⟩⟩
    exact ⟨fun x => if InRegion a i x then f x else g x, regionHeap_union hij f g⟩

/-- The top `n` bytes of a stack grant of `d` bytes below `r`, and the grant of `d - n` bytes below them. -/
theorem memRegion_split_top {d n : Nat} {r : BitVec 64} (hn : n ≤ d) (hd : d < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 d) d =
      memRegion (r - BitVec.ofNat 64 n) n ∗ memRegion (r - BitVec.ofNat 64 d) (d - n) := by
  have := memRegion_split (r - BitVec.ofNat 64 d) (d - n) n (by omega)
  rw [show d - n + n = d by omega] at this
  rw [this, sepConj_comm]
  congr 2
  bv_omega

end X86WP.Heap
