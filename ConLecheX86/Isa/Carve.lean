import ConLecheX86.Isa.Loose

open Kraken.X64

namespace ConLecheX86.Isa.Loose

open X86WP X86WP.Heap SepProp

/-- Stretches with any bytes, by address and length. -/
def pieces : List (BitVec 64 × Nat) → SepProp
  | [] => emp
  | (a, n) :: l => memRegion a n ∗ pieces l

/-- Two stretches share no byte. -/
def Apart (p q : BitVec 64 × Nat) : Prop := ∀ x, InRegion p.1 p.2 x → ¬ InRegion q.1 q.2 x

/-- **Stretches carved out of a heap that owns them.** -/
theorem carve : ∀ (l : List (BitVec 64 × Nat)) (h : Heap), l.Pairwise Apart → (∀ p ∈ l, ∀ x, InRegion p.1 p.2 x → ∃ b, h.phys x = some (.rw b)) → (pieces l ∗ anyHeap).holds h
  | [], h, _, _ => ⟨Heap.empty, h, Heap.empty_disjoint h, by
      refine Heap.ext (funext fun x => ?_) (funext fun x => ?_)
      · show h.phys x = (none : Option HeapCell).or (h.phys x); rw [Option.none_or]
      · show h.mapped x = (false || h.mapped x); rw [Bool.false_or], rfl, trivial⟩
  | (a, n) :: l, h, hp, hc => by
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.mp hp
    let r : Heap := { phys := fun x => if InRegion a n x then none else h.phys x, mapped := h.mapped }
    have hr : (pieces l ∗ anyHeap).holds r := by
      refine carve l r hp2 fun p hpl x hx => ?_
      obtain ⟨b, hb⟩ := hc p (List.mem_cons_of_mem _ hpl) x hx
      refine ⟨b, ?_⟩
      show (if InRegion a n x then none else h.phys x) = _
      rw [ite_eq_right fun hx' => hp1 p hpl x hx' hx]; exact hb
    have hf : ∀ x, InRegion a n x → h.phys x = some (.rw (((h.phys x).map HeapCell.byte).getD 0#8)) := fun x hx => by
      obtain ⟨b, hb⟩ := hc (a, n) List.mem_cons_self x hx
      rw [hb]; rfl
    show ((memRegion a n ∗ pieces l) ∗ anyHeap).holds h
    rw [sepConj_assoc]
    refine ⟨regionHeap a n fun x => ((h.phys x).map HeapCell.byte).getD 0#8, r, ⟨fun x => ?_, fun x => Or.inl rfl⟩, Heap.ext (funext fun x => ?_) (funext fun x => ?_), ⟨_, rfl⟩, hr⟩
    · by_cases hx : InRegion a n x
      · exact Or.inr (Or.inl (ite_eq_left hx))
      · exact Or.inl (ite_eq_right hx)
    · show h.phys x = (if InRegion a n x then some (HeapCell.rw (((h.phys x).map HeapCell.byte).getD 0#8)) else none).or (if InRegion a n x then none else h.phys x)
      by_cases hx : InRegion a n x
      · rw [ite_eq_left hx, ite_eq_left hx, Option.or_none]; exact hf x hx
      · rw [ite_eq_right hx, ite_eq_right hx, Option.none_or]
    · show h.mapped x = (false || h.mapped x); rw [Bool.false_or]

/-- **Stretches inside a region.** -/
theorem region_carve {a : BitVec 64} {n : Nat} {l : List (BitVec 64 × Nat)} (hp : l.Pairwise Apart) (hin : ∀ p ∈ l, ∀ x, InRegion p.1 p.2 x → InRegion a n x) :
    memRegion a n ⊢ pieces l ∗ anyHeap := by
  rintro h ⟨f, rfl⟩
  exact carve l _ hp fun p hpl x hx => ⟨f x, ite_eq_left (hin p hpl x hx)⟩

/-- Offsets from one base inside a region that does not wrap: the two conditions of `region_carve` are about numbers. -/
theorem inRegion_off {S : BitVec 64} {o n : Nat} (h : S.toNat + (o + n) ≤ 2 ^ 64) (x : BitVec 64) :
    InRegion (S + BitVec.ofNat 64 o) n x ↔ S.toNat + o ≤ x.toNat ∧ x.toNat < S.toNat + o + n := by
  have hS := S.isLt; have hx := x.isLt
  unfold InRegion
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · intro h; exact absurd h (Nat.not_lt_zero _)
    · intro h; omega
  · rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega), Nat.mod_eq_of_lt (a := S.toNat + o) (by omega)]
    omega

end ConLecheX86.Isa.Loose
