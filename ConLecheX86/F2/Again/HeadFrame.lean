import ConLecheX86.F2.Again.AtGoSame

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Store
open ConLecheX86.Isa.Loose

namespace ConLecheX86.F2.Again

/-- The addresses that the memory at `cl_again` owns. -/
def MemOwn (x : HeadArgs) (a : BitVec 64) : Prop :=
  InRegion x.S (8 * x.vs.length) a ∨ InRegion (x.S + 57737216#64) (8 * x.ws.length) a ∨ InRegion (x.S + 57741312#64) 8 a ∨ InRegion (x.top - 40#64) 40 a ∨
    (∃ q ∈ restartAreas, InRegion (x.S + BitVec.ofNat 64 q.1) q.2 a) ∨ InRegion x.ib x.n a ∨
    (InRegion x.B (4 * x.img.us.length) a ∨ InRegion x.img.tapp.base (4 * x.img.tapp.slots.length) a ∨ InRegion x.img.tlam.base (4 * x.img.tlam.slots.length) a ∨
      InRegion x.img.tpi.base (4 * x.img.tpi.slots.length) a) ∨ InRegion x.g.base (8 * x.g.slots.length) a

theorem owns_anyAreas (S : BitVec 64) : ∀ l : List (Nat × Nat), Owns (anyAreas S l) fun a => ∃ q ∈ l, InRegion (S + BitVec.ofNat 64 q.1) q.2 a
  | [] => owns_emp.congr fun _ => ⟨False.elim, fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
  | (o, n) :: l => (owns_sepConj (owns_region (S + BitVec.ofNat 64 o) n) (owns_anyAreas S l)).congr fun a => by
      constructor
      · rintro (h | ⟨q, hq, h⟩)
        · exact ⟨(o, n), List.mem_cons_self, h⟩
        · exact ⟨q, List.mem_cons_of_mem _ hq, h⟩
      · rintro ⟨q, hq, h⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inl h
        · exact Or.inr ⟨q, hq, h⟩

/-- Units own their bytes. -/
theorem owns_units (a : BitVec 64) (vs : List (BitVec 32)) : Owns (X86WP.Heap.pointsToWords32 a vs) (InRegion a (4 * vs.length)) := by
  induction vs generalizing a with
  | nil => exact owns_emp.congr fun x => ⟨False.elim, fun h => absurd h (Nat.not_lt_zero _)⟩
  | cons v vs ih =>
    refine (owns_sepConj (owns_word32 a v) (ih (a + 4#64))).congr fun x => ?_
    have e0 : x - (a + 4#64) = x - a - 4#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    unfold InRegion
    rw [e0, List.length_cons]
    generalize x - a = d
    have hd := d.isLt
    have e1 : (d - 4#64).toNat = (2 ^ 64 - 4 + d.toNat) % 2 ^ 64 := BitVec.toNat_sub ..
    lia

/-- The same for the words of the store's tables. -/
theorem owns_slots (a : BitVec 64) (vs : List (BitVec 32)) : Owns (ConLecheX86.Prove.Store.pointsToWords32 a vs) (InRegion a (4 * vs.length)) := by
  have e : ∀ (vs : List (BitVec 32)) (a : BitVec 64), ConLecheX86.Prove.Store.pointsToWords32 a vs = X86WP.Heap.pointsToWords32 a vs := fun vs => by
    induction vs with
    | nil => exact fun _ => rfl
    | cons v vs ih => exact fun a => congrArg (fun P => (a ↦₃₂ v) ∗ P) (ih (a + 4#64))
  rw [e]; exact owns_units a vs

/-- A mapped byte where a heap has no cell is one of the others. -/
theorem outside_mapped {m : DataMem} {h : Heap} {a : BitVec 64} (ha : a ∈ m) (hn : h.phys a = none) : (h.outside m).phys a ≠ none := by
  show (if h.phys a = none then (m.get? a).map (fun b => HeapCell.rw b.toBitVec) else none) ≠ none
  rw [ite_eq_left hn, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_eq_some_getElem ha]
  exact Option.some_ne_none _

theorem owns_mem (x : HeadArgs) : Owns x.mem (MemOwn x) := by
  unfold HeadArgs.mem StoreArrays Flag
  exact owns_sepConj (owns_words64 _ _) (owns_sepConj (owns_words64 _ _) (owns_sepConj (owns_word64 _ _) (owns_sepConj (owns_region _ _) (owns_sepConj (owns_anyAreas _ _)
    (owns_sepConj (owns_region _ _) (owns_sepConj (owns_sepConj (owns_units _ _) (owns_sepConj (owns_slots _ _) (owns_sepConj (owns_slots _ _) (owns_slots _ _)))) (owns_words64 _ _)))))))

/-- **The memory at `cl_again` with its frame.** -/
theorem head_frame {x : HeadArgs} {ra : BitVec 64} {mg : DataMem} (h1 : mg ⊨ x.mem ∗ anyHeap) (h2 : mg ⊨ (x.w.ersp ↦₆₄ ra) ∗ anyHeap) (hsep : ∀ a, InRegion x.w.ersp 8 a → ¬ MemOwn x a) :
    ∃ hF : Heap, mg ⊨ x.mem ∗ ((x.w.ersp ↦₆₄ ra) ∗ exactly hF) ∧ ∀ a, a ∈ mg → ¬ MemOwn x a → InRegion x.w.ersp 8 a ∨ hF.phys a ≠ none := by
  obtain ⟨_, ⟨k1, k2, -, rfl, hk1, -⟩, hm1⟩ := h1
  obtain ⟨_, ⟨c1, c2, -, rfl, hc1, -⟩, hm2⟩ := h2
  have o1 := owns_mem x k1 hk1
  have o2 := owns_word64 _ _ c1 hc1
  have hd : k1.Disjoint c1 := ⟨fun a => by
    by_cases ha : k1.phys a = none
    · exact Or.inl ha
    · exact Or.inr (Or.inl (Decidable.byContradiction fun hc => hsep a ((o2.1 a).mpr hc) ((o1.1 a).mpr ha))), fun a => Or.inl (o1.2.2 a)⟩
  have h3 : mg ⊨ x.mem ∗ (x.w.ersp ↦₆₄ ra) := ⟨_, ⟨k1, c1, hd, rfl, hk1, hc1⟩, Heap.KMatches.union (Heap.KMatches.union_left hm1) (Heap.KMatches.union_left hm2)⟩
  obtain ⟨hA, ⟨e1, e2, -, rfl, he1, he2⟩, -, h4⟩ := sat_outside h3
  refine ⟨_, Satisfies.mono (Entails.of_eq (sepConj_assoc _ _ _)) h4, fun a ha hn => ?_⟩
  by_cases hx : InRegion x.w.ersp 8 a
  · exact Or.inl hx
  · refine Or.inr (outside_mapped ha ?_)
    show (e1.phys a).or (e2.phys a) = none
    rw [show e1.phys a = none from Decidable.byContradiction fun hc => hn (((owns_mem x e1 he1).1 a).mpr hc),
      show e2.phys a = none from Decidable.byContradiction fun hc => hx (((owns_word64 _ _ e2 he2).1 a).mpr hc)]
    rfl

end ConLecheX86.F2.Again
