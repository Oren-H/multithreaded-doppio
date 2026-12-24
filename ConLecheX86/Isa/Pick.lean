import ConLecheX86.Isa.Carve
import X86WP.Heap.Store

open Kraken.X64

namespace ConLecheX86.Isa.Loose

open X86WP X86WP.Mech X86WP.Heap SepProp

variable {A A' F G : SepProp} {D D' : BitVec 64 → Prop}

/-! ## Side by side -/

theorem sat_any {m : DataMem} {P : SepProp} (h : m ⊨ P) : m ⊨ P ∗ anyHeap := by
  refine Satisfies.mono ?_ h
  exact entails_trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right (entails_anyHeap _))

/-- **Two assertions of one memory that own different addresses hold side by side.** -/
theorem sat_both {m : DataMem} (hA : Owns A D) (hA' : Owns A' D') (hd : ∀ x, D x → ¬ D' x) (h : m ⊨ A ∗ F) (h' : m ⊨ A' ∗ G) : m ⊨ (A ∗ A') ∗ anyHeap := by
  obtain ⟨_, ⟨h1, h2, -, rfl, hp, -⟩, hm⟩ := h
  obtain ⟨_, ⟨k1, k2, -, rfl, hp', -⟩, hm'⟩ := h'
  obtain ⟨a1, -, -⟩ := hA h1 hp
  obtain ⟨a2, -, m2⟩ := hA' k1 hp'
  refine sat_any ⟨h1.union k1, ⟨h1, k1, ⟨fun x => ?_, fun x => Or.inr (m2 x)⟩, rfl, hp, hp'⟩, Heap.KMatches.union (Heap.KMatches.union_left hm) (Heap.KMatches.union_left hm')⟩
  by_cases hx : h1.phys x = none
  · exact Or.inl hx
  · exact Or.inr (Or.inl (Decidable.byContradiction fun hy => hd x ((a1 x).mpr hx) ((a2 x).mpr hy)))

/-- **The first part as a heap, beside all other bytes as they are.** -/
theorem sat_head {m : DataMem} (h : m ⊨ A ∗ F) : ∃ hA : Heap, A.holds hA ∧ hA.KMatches m ∧ m ⊨ A ∗ exactly (hA.outside m) := by
  obtain ⟨_, ⟨h1, h2, -, rfl, hp, -⟩, hm⟩ := h
  exact sat_outside ⟨h1, hp, Heap.KMatches.union_left hm⟩

/-! ## One word -/

/-- Two views of one word agree. -/
theorem word_same {m : DataMem} {a v v' : BitVec 64} (h : m ⊨ (a ↦₆₄ v) ∗ F) (h' : m ⊨ (a ↦₆₄ v') ∗ G) : v = v' := by
  obtain ⟨i, h1, rfl⟩ := MemRd.of_pts64 (P := (a ↦₆₄ v) ∗ F) (entails_refl _) m h
  obtain ⟨j, h2, rfl⟩ := MemRd.of_pts64 (P := (a ↦₆₄ v') ∗ G) (entails_refl _) m h'
  rw [h1] at h2
  rw [Option.some.inj h2]

/-- A word of a list, in a memory. -/
theorem words_word {m : DataMem} {a : BitVec 64} {ws : List (BitVec 64)} (h : m ⊨ (a ↦₆₄* ws) ∗ F) {i : Nat} (hi : i < ws.length) :
    m ⊨ ((a + BitVec.ofNat 64 (8 * i)) ↦₆₄ ws.getD i 0#64) ∗ anyHeap := by
  rw [WordList.words_cell a ws _ hi, sepConj_assoc] at h
  exact Satisfies.mono (sepConj_mono_right (entails_anyHeap _)) h

/-- **A word that the memory holds is the list's.** -/
theorem words_getD {m : DataMem} {a v : BitVec 64} {ws : List (BitVec 64)} (h : m ⊨ (a ↦₆₄* ws) ∗ F) {i : Nat} (hi : i < ws.length) (h' : m ⊨ ((a + BitVec.ofNat 64 (8 * i)) ↦₆₄ v) ∗ G) :
    ws.getD i 0#64 = v := word_same (words_word h hi) h'

/-! ## A part of a word list -/

/-- **Of a word list that the memory holds, any part that it holds too, and a rest.** -/
theorem words_pick {m : DataMem} {a : BitVec 64} {ws : List (BitVec 64)} (hA : Owns A D) (hD : ∀ x, D x → InRegion a (8 * ws.length) x) (h : m ⊨ (a ↦₆₄* ws) ∗ F) (h' : m ⊨ A ∗ G) :
    ∃ r : Heap, (a ↦₆₄* ws) ⊢ A ∗ exactly r := by
  obtain ⟨_, ⟨h1, h2, -, rfl, hp, -⟩, hm⟩ := h
  obtain ⟨_, ⟨k1, k2, -, rfl, hp', -⟩, hm'⟩ := h'
  replace hm := Heap.KMatches.union_left hm
  replace hm' := Heap.KMatches.union_left hm'
  obtain ⟨a1, b1, m1⟩ := owns_words64 a ws h1 hp
  obtain ⟨a2, b2, m2⟩ := hA k1 hp'
  have same : ∀ x, k1.phys x ≠ none → h1.phys x = k1.phys x := fun x hx => by
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hx
    obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.mp ((a1 x).mp (hD x ((a2 x).mpr hx)))
    have e := hm' x c hc
    have e' := hm x c' hc'
    rw [e] at e'
    have e2 := congrArg UInt8.toBitVec (Option.some.inj e')
    rw [hc, hc']
    rcases c with b | b
    · rcases c' with b' | b'
      · exact congrArg some (congrArg HeapCell.rw e2.symm)
      · exact absurd hc' (b1 x b')
    · exact absurd hc (b2 x b)
  let r : Heap := { phys := fun x => if k1.phys x = none then h1.phys x else none, mapped := fun _ => false }
  refine ⟨r, fun g hg => ?_⟩
  have hone : g = h1 := by
    rw [pointsToWords64_eq_pointsToBytes] at hg hp
    exact (pointsToBytes_holds.mp hg).2.trans (pointsToBytes_holds.mp hp).2.symm
  subst hone
  refine ⟨k1, r, ⟨fun x => ?_, fun x => Or.inl (m2 x)⟩, Heap.ext (funext fun x => ?_) (funext fun x => ?_), hp', rfl⟩
  · by_cases hx : k1.phys x = none
    · exact Or.inl hx
    · exact Or.inr (Or.inl (ite_eq_right hx))
  · show g.phys x = (k1.phys x).or (if k1.phys x = none then g.phys x else none)
    by_cases hx : k1.phys x = none
    · rw [ite_eq_left hx, hx, Option.none_or]
    · rw [ite_eq_right hx, Option.or_none]; exact same x hx
  · show g.mapped x = (k1.mapped x || false); rw [m1 x, m2 x]; rfl

/-! ## Addresses as lists of stretches -/

/-- `A` owns the bytes of the stretches `l`. -/
def OwnsL (A : SepProp) (l : List (BitVec 64 × Nat)) : Prop := Owns A fun x => ∃ p ∈ l, InRegion p.1 p.2 x

theorem OwnsL.sep {l l' : List (BitVec 64 × Nat)} (h : OwnsL A l) (h' : OwnsL A' l') : OwnsL (A ∗ A') (l ++ l') :=
  Owns.congr (owns_sepConj h h') fun x => by simp only [List.mem_append, or_and_right, exists_or]

theorem OwnsL.one {a : BitVec 64} {n : Nat} (h : Owns A (InRegion a n)) : OwnsL A [(a, n)] :=
  Owns.congr h fun x => by simp only [List.mem_singleton, exists_eq_left]

theorem ownsL_emp : OwnsL emp [] := Owns.congr owns_emp fun x => by simp

theorem ownsL_word64 (a w : BitVec 64) : OwnsL (a ↦₆₄ w) [(a, 8)] := .one (owns_word64 a w)
theorem ownsL_word32 (a : BitVec 64) (w : BitVec 32) : OwnsL (a ↦₃₂ w) [(a, 4)] := .one (owns_word32 a w)
theorem ownsL_words64 (a : BitVec 64) (ws : List (BitVec 64)) : OwnsL (a ↦₆₄* ws) [(a, 8 * ws.length)] := .one (owns_words64 a ws)
theorem ownsL_region (a : BitVec 64) (n : Nat) : OwnsL (memRegion a n) [(a, n)] := .one (owns_region a n)

theorem owns_words32 : ∀ (vs : List (BitVec 32)) (a : BitVec 64), 4 * vs.length ≤ 2 ^ 64 → Owns (X86WP.Heap.pointsToWords32 a vs) (InRegion a (4 * vs.length))
  | [], a, _ => Owns.congr owns_emp fun x => by unfold InRegion; simp
  | v :: vs, a, h => by
    rw [List.length_cons] at h ⊢
    refine Owns.congr (owns_sepConj (owns_word32 a v) (owns_words32 vs (a + 4#64) (by lia))) fun x => ?_
    have hx := (x - a).isLt
    have e : (x - (a + 4#64)).toNat = ((x - a).toNat + (2 ^ 64 - 4)) % 2 ^ 64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    unfold InRegion
    rw [e]
    lia

/-- The stretches `(offset, bytes)` from one base. -/
def offs (S : BitVec 64) (l : List (Nat × Nat)) : List (BitVec 64 × Nat) := l.map fun p => (S + BitVec.ofNat 64 p.1, p.2)

/-- One stretch ends before the other begins. -/
def Beside (p q : Nat × Nat) : Prop := p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1

instance (p q : Nat × Nat) : Decidable (Beside p q) := by unfold Beside; infer_instance

/-- **Two lists of stretches of one region share no byte.** -/
theorem apart_off {S : BitVec 64} {N : Nat} (hS : S.toNat + N ≤ 2 ^ 64) {l l' : List (Nat × Nat)} (hl : ∀ p ∈ l, p.1 + p.2 ≤ N) (hl' : ∀ p ∈ l', p.1 + p.2 ≤ N)
    (h : ∀ p ∈ l, ∀ q ∈ l', Beside p q) (x : BitVec 64) : (∃ p ∈ offs S l, InRegion p.1 p.2 x) → ¬ ∃ p ∈ offs S l', InRegion p.1 p.2 x := by
  rintro ⟨_, hp0, hx⟩ ⟨_, hq0, hy⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp0
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq0
  have h1 := (inRegion_off (by have := hl p hp; lia) x).mp hx
  have h2 := (inRegion_off (by have := hl' q hq; lia) x).mp hy
  rcases h p hp q hq with e | e <;> lia

/-- A list of stretches lies inside the region. -/
theorem in_off {S : BitVec 64} {N : Nat} (hS : S.toNat + N ≤ 2 ^ 64) {l : List (Nat × Nat)} (hl : ∀ p ∈ l, p.1 + p.2 ≤ N) {x : BitVec 64} :
    (∃ p ∈ offs S l, InRegion p.1 p.2 x) → InRegion S N x := by
  rintro ⟨_, hp0, hx⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp0
  have h0 := hl p hp
  have h1 := (inRegion_off (by lia) x).mp hx
  have h2 := (inRegion_off (S := S) (o := 0) (n := N) (by lia) x).mpr (by lia)
  rwa [show S + BitVec.ofNat 64 0 = S by simp] at h2

/-- **The stretches of one region, for `region_carve`.** -/
theorem pairwise_off {S : BitVec 64} {N : Nat} (hS : S.toNat + N ≤ 2 ^ 64) : ∀ {l : List (Nat × Nat)}, (∀ p ∈ l, p.1 + p.2 ≤ N) → l.Pairwise Beside → (offs S l).Pairwise Apart
  | [], _, _ => .nil
  | p :: l, hl, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    refine List.pairwise_cons.mpr ⟨fun q hq x hx hy => ?_, pairwise_off hS (fun q hq => hl q (List.mem_cons_of_mem _ hq)) h2⟩
    exact apart_off hS (l := [p]) (l' := l) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hl p List.mem_cons_self) (fun r hr => hl r (List.mem_cons_of_mem _ hr))
      (fun r hr s hs => by rw [List.mem_singleton.mp hr]; exact h1 s hs) x ⟨_, List.mem_singleton.mpr rfl, hx⟩ ⟨q, hq, hy⟩

/-- The stretches of `l` stand at the places of `b` and are not longer. -/
def Shrunk : List (Nat × Nat) → List (Nat × Nat) → Prop
  | [], [] => True
  | p :: l, q :: b => (p.1 = q.1 ∧ p.2 ≤ q.2) ∧ Shrunk l b
  | _, _ => False

theorem Shrunk.mem : ∀ {l b : List (Nat × Nat)}, Shrunk l b → ∀ r ∈ l, ∃ s ∈ b, r.1 = s.1 ∧ r.2 ≤ s.2
  | [], [], _, r, hr => by cases hr
  | p :: l, q :: b, h, r, hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨q, List.mem_cons_self, h.1⟩
    · obtain ⟨s, hs, e⟩ := Shrunk.mem h.2 r hr
      exact ⟨s, List.mem_cons_of_mem _ hs, e⟩

/-- Smaller stretches at the same places are beside each other too. -/
theorem Shrunk.beside : ∀ {l b : List (Nat × Nat)}, Shrunk l b → b.Pairwise Beside → l.Pairwise Beside
  | [], [], _, _ => .nil
  | p :: l, q :: b, h, hb => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hb
    refine List.pairwise_cons.mpr ⟨fun r hr => ?_, Shrunk.beside h.2 h2⟩
    obtain ⟨s, hs, e1, e2⟩ := h.2.mem r hr
    have h3 := h1 s hs
    have h4 := h.1
    unfold Beside at h3 ⊢
    lia

/-! ## Stretches opened -/

theorem pieces_append : ∀ (l l' : List (BitVec 64 × Nat)), pieces (l ++ l') = pieces l ∗ pieces l'
  | [], l' => (emp_sepConj _).symm
  | (a, n) :: l, l' => by
    show memRegion a n ∗ pieces (l ++ l') = (memRegion a n ∗ pieces l) ∗ pieces l'
    rw [pieces_append l l', sepConj_assoc]

/-- The first stretch goes behind the others. -/
theorem sat_rot {m : DataMem} {P Q R : SepProp} (h : m ⊨ P ∗ (Q ∗ R)) : m ⊨ Q ∗ (R ∗ P) :=
  Satisfies.mono (Entails.of_eq (by ac_rfl)) h

/-- The same where the stretches still to be looked at stand in one part and those that are done in another: the next one comes to the front. -/
theorem sat_next {m : DataMem} {P Q R T : SepProp} (h : m ⊨ P ∗ ((Q ∗ R) ∗ T)) : m ⊨ Q ∗ (R ∗ (T ∗ P)) :=
  Satisfies.mono (Entails.of_eq (by ac_rfl)) h

theorem sat_open {α : Type} {m : DataMem} {P F : SepProp} {φ : α → Prop} {C : α → SepProp} (hP : P ⊢ ∃∗ x, ⌜φ x⌝ ∗ C x) (h : m ⊨ P ∗ F) : ∃ x, φ x ∧ m ⊨ C x ∗ F := by
  obtain ⟨_, ⟨h1, h2, hd, rfl, hp, hf⟩, hm⟩ := h
  obtain ⟨x, hx⟩ := hP h1 hp
  dsimp only at hx
  rw [pure_sepConj] at hx
  exact ⟨x, hx.1, _, ⟨h1, h2, hd, rfl, hx.2, hf⟩, hm⟩

end ConLecheX86.Isa.Loose
