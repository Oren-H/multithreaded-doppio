module

public import ConLecheX86.Level.Nf
public import ConLecheX86.Level.Exact

@[expose] public section

namespace ConLecheX86.Level.Nf
open ConLeche (Level Name)
open ConLeche.Level (eval leq leq_iff)

/-! ## Sets -/

/-- No parameter of the set is 0. -/
def Holds (p : Piece) (ν : Nat → Nat) : Prop := ∀ i, p.has i = true → ν i ≠ 0

theorem has_lt {p : Piece} {i : Nat} (h : p.has i = true) : i < 256 := by
  refine Nat.lt_of_not_le fun hi => ?_
  unfold Piece.has at h
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), BitVec.getLsbD_of_ge _ _ (by omega)] at h
  cases h

theorem word_sub {a b : BitVec 64} : (a &&& ~~~b == 0#64) = true ↔ ∀ i, a.getLsbD i = true → b.getLsbD i = true := by
  rw [beq_iff_eq]
  constructor
  · intro h i hi
    have h1 : i < 64 := Nat.lt_of_not_le fun hge => by rw [BitVec.getLsbD_of_ge _ _ hge] at hi; cases hi
    have := congrArg (fun w => BitVec.getLsbD w i) h
    simpa [hi, h1] using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := h i
    cases ha : a.getLsbD i <;> simp_all

theorem sub_iff {p q : Piece} : p.sub q = true ↔ ∀ i, p.has i = true → q.has i = true := by
  unfold Piece.sub
  simp only [Bool.and_eq_true, word_sub]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i hi
    unfold Piece.has at hi ⊢
    split at hi
    · rename_i h; rw [ite_eq_left h]; exact h0 _ hi
    · rename_i h; rw [ite_eq_right h]
      split at hi
      · rename_i h; rw [ite_eq_left h]; exact h1 _ hi
      · rename_i h; rw [ite_eq_right h]
        split at hi
        · rename_i h; rw [ite_eq_left h]; exact h2 _ hi
        · rename_i h; rw [ite_eq_right h]; exact h3 _ hi
  · intro h
    have lt : ∀ {w : BitVec 64} {i : Nat}, w.getLsbD i = true → i < 64 := fun {w i} hi =>
      Nat.lt_of_not_le fun hge => by rw [BitVec.getLsbD_of_ge _ _ hge] at hi; cases hi
    refine ⟨⟨⟨fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩, fun i hi => ?_⟩
    · have := lt hi
      have := h i; unfold Piece.has at this
      simp only [show i < 64 by omega, ite_true] at this; exact this hi
    · have := lt hi
      have := h (i + 64); unfold Piece.has at this
      simp only [show ¬ i + 64 < 64 by omega, show i + 64 < 128 by omega, ite_true, ite_false, Nat.add_sub_cancel] at this; exact this hi
    · have := lt hi
      have := h (i + 128); unfold Piece.has at this
      simp only [show ¬ i + 128 < 64 by omega, show ¬ i + 128 < 128 by omega, show i + 128 < 192 by omega, ite_true, ite_false, Nat.add_sub_cancel] at this; exact this hi
    · have := lt hi
      have := h (i + 192); unfold Piece.has at this
      simp only [show ¬ i + 192 < 64 by omega, show ¬ i + 192 < 128 by omega, show ¬ i + 192 < 192 by omega, ite_false, Nat.add_sub_cancel] at this; exact this hi

theorem join_has (p c : Piece) (i : Nat) : (p.join c).has i = (p.has i || c.has i) := by
  unfold Piece.has Piece.join
  simp only [BitVec.getLsbD_or]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem num_has (k i : Nat) : (Piece.num k).has i = false := by
  unfold Piece.has Piece.num
  simp

theorem par_has {n : Nat} (hn : n < 256) (i : Nat) : (Piece.par n).has i = decide (i = n) := by
  have one : ∀ {a j : Nat}, a < 64 → (1#64 <<< a).getLsbD j = decide (j = a) := fun {a j} ha => by
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hj : j = a
    · subst hj; simp [ha]
    · by_cases h1 : j < a
      · simp [h1, hj]
      · have : j - a ≠ 0 := by omega
        simp [BitVec.getLsbD_one, this, hj]
  have hm : n % 64 < 64 := Nat.mod_lt _ (by decide)
  have cell : ∀ (c j : Nat), (if n / 64 = c then 1#64 <<< (n % 64) else 0#64).getLsbD j = (decide (n / 64 = c) && decide (j = n % 64)) := fun c j => by
    split
    · rename_i h; rw [one hm]; simp [h]
    · rename_i h; simp [h]
  unfold Piece.has Piece.par
  simp only [cell]
  rw [Bool.eq_iff_iff]
  split
  · simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  · split
    · simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    · split <;> (simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)

/-! ## A piece's value -/

theorem holds_all {p : Piece} {ν : Nat → Nat} : ((List.range 256).all fun i => !p.has i || decide (ν i ≠ 0)) = true ↔ Holds p ν := by
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have := h i (List.mem_range.2 (has_lt hi))
    simpa [hi] using this
  · intro h i _
    cases hi : p.has i
    · rfl
    · simpa using h i hi

theorem val_holds {p : Piece} {ν : Nat → Nat} (h : Holds p ν) : p.val ν = p.k + (if p.x = 0 then 0 else ν (p.x - 1)) := by
  unfold Piece.val; rw [ite_eq_left (holds_all.2 h)]

theorem val_not {p : Piece} {ν : Nat → Nat} (h : ¬ Holds p ν) : p.val ν = 0 := by
  unfold Piece.val; rw [ite_eq_right fun h' => h (holds_all.1 h')]

/-- A piece's own parameter is in its set, and its number has 32 bits. -/
structure Bit (p : Piece) : Prop where
  own : p.x ≠ 0 → p.has (p.x - 1) = true
  lt : p.k < 4294967296

/-- **A piece of a level's list.** -/
structure POK (p : Piece) : Prop where
  bit : Bit p
  num : p.x = 0 → p.k ≠ 0

/-- Where its set holds, a piece of a level's list is not 0. -/
theorem POK.pos {p : Piece} (h : POK p) {ν : Nat → Nat} (hh : Holds p ν) : p.val ν ≠ 0 := by
  rw [val_holds hh]
  by_cases hx : p.x = 0
  · have := h.num hx; omega
  · rw [ite_eq_right hx]
    have := hh _ (h.bit.own hx); omega

theorem below_sub {p q : Piece} (h : p.below q = true) : ∀ i, q.has i = true → p.has i = true := by
  unfold Piece.below at h
  exact sub_iff.1 (Bool.and_eq_true_iff.1 h).1

/-- Where the set of a piece holds, that of one above it does. -/
theorem below_holds {p q : Piece} (h : p.below q = true) {ν : Nat → Nat} (hp : Holds p ν) : Holds q ν := fun i hi => hp i (below_sub h i hi)

/-- **A piece below another one is worth no more.** -/
theorem below_val {p q : Piece} (h : p.below q = true) (hp0 : Bit p) (hq : Bit q) (ν : Nat → Nat) : p.val ν ≤ q.val ν := by
  by_cases hp : Holds p ν
  · have hqh := below_holds h hp
    rw [val_holds hp, val_holds hqh]
    unfold Piece.below at h
    have h2 := (Bool.and_eq_true_iff.1 h).2
    split at h2
    · rename_i hx; rw [hx]; have := of_decide_eq_true h2; omega
    · rename_i hx
      obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 h2
      have h3 := of_decide_eq_true h3
      have h4 := of_decide_eq_true h4
      have hx' : q.x ≠ 0 := fun e => hx (h3.trans e.symm)
      have := hqh _ (hq.own hx')
      have := hp0.lt
      rw [ite_eq_left h3, ite_eq_right hx']; omega
  · rw [val_not hp]; exact Nat.zero_le _

theorem join_holds {p c : Piece} {ν : Nat → Nat} : Holds (p.join c) ν ↔ Holds p ν ∧ Holds c ν := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by rw [join_has, hi]; rfl), fun i hi => h i (by rw [join_has, hi, Bool.or_true])⟩
  · rintro ⟨h1, h2⟩ i hi
    rw [join_has] at hi
    rcases Bool.or_eq_true_iff.1 hi with h | h
    · exact h1 i h
    · exact h2 i h

/-- **A piece with a set more** is worth itself where that set holds, else nothing. -/
theorem join_val (p : Piece) {c : Piece} {ν : Nat → Nat} (hc : Holds c ν) : (p.join c).val ν = p.val ν := by
  by_cases hp : Holds p ν
  · rw [val_holds hp, val_holds (join_holds.2 ⟨hp, hc⟩)]; rfl
  · rw [val_not hp, val_not fun h => hp (join_holds.1 h).1]

theorem join_val_not (p : Piece) {c : Piece} {ν : Nat → Nat} (hc : ¬ Holds c ν) : (p.join c).val ν = 0 := val_not fun h => hc (join_holds.1 h).2

theorem Bit.join {p : Piece} (h : Bit p) (c : Piece) : Bit (p.join c) := ⟨fun hx => by rw [join_has]; exact Bool.or_eq_true_iff.2 (.inl (h.own hx)), h.lt⟩

theorem POK.join {p : Piece} (h : POK p) (c : Piece) : POK (p.join c) := ⟨h.bit.join c, h.num⟩

theorem up_k {p : Piece} (h : p.k < 4294967295) : p.up.k = p.k + 1 := Nat.mod_eq_of_lt (by omega)

theorem POK.up {p : Piece} (h : POK p) (hk : p.k < 4294967295) : POK p.up :=
  ⟨⟨h.bit.own, by rw [up_k hk]; omega⟩, fun _ => by rw [up_k hk]; exact Nat.succ_ne_zero _⟩

theorem num_holds (k : Nat) (ν : Nat → Nat) : Holds (Piece.num k) ν := fun i hi => by rw [num_has] at hi; cases hi

theorem num_val (k : Nat) (ν : Nat → Nat) : (Piece.num k).val ν = k := by rw [val_holds (num_holds k ν)]; rfl

theorem POK.of_num {k : Nat} (hk : k ≠ 0) (hl : k < 4294967296) : POK (Piece.num k) := ⟨⟨fun h => absurd rfl h, hl⟩, fun _ => hk⟩

theorem POK.of_par {n : Nat} (hn : n < 256) : POK (Piece.par n) := ⟨⟨fun _ => by rw [par_has hn]; exact decide_eq_true rfl, by show 0 < 4294967296; decide⟩, fun h => absurd h (Nat.succ_ne_zero _)⟩

theorem par_val {n : Nat} (hn : n < 256) (ν : Nat → Nat) : (Piece.par n).val ν = ν n := by
  by_cases h : ν n = 0
  · rw [val_not fun hh => hh n (by rw [par_has hn]; exact decide_eq_true rfl) h, h]
  · rw [val_holds fun i hi => by rw [par_has hn] at hi; rw [of_decide_eq_true hi]; exact h]
    show 0 + (if n + 1 = 0 then 0 else ν (n + 1 - 1)) = ν n
    rw [ite_eq_right (Nat.succ_ne_zero _), Nat.zero_add, Nat.add_sub_cancel]

/-! ## A list's value -/

theorem valL_nil (ν : Nat → Nat) : valL ν [] = 0 := rfl

theorem valL_cons (ν : Nat → Nat) (p : Piece) (L : List Piece) : valL ν (p :: L) = max (p.val ν) (valL ν L) := rfl

theorem le_valL {ν : Nat → Nat} : ∀ {L : List Piece} {p : Piece}, p ∈ L → p.val ν ≤ valL ν L
  | q :: L, p, h => by
    rw [valL_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_valL h) (Nat.le_max_right _ _)

theorem valL_le {ν : Nat → Nat} {n : Nat} : ∀ {L : List Piece}, (∀ p ∈ L, p.val ν ≤ n) → valL ν L ≤ n
  | [], _ => Nat.zero_le _
  | q :: L, h => by
    rw [valL_cons]
    exact Nat.max_le.2 ⟨h q List.mem_cons_self, valL_le fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

/-- A list that is worth something is worth one of its pieces. -/
theorem valL_mem {ν : Nat → Nat} : ∀ {L : List Piece}, valL ν L ≠ 0 → ∃ p ∈ L, p.val ν = valL ν L
  | [], h => absurd rfl h
  | q :: L, h => by
    rw [valL_cons] at h ⊢
    by_cases hle : valL ν L ≤ q.val ν
    · exact ⟨q, List.mem_cons_self, by omega⟩
    · obtain ⟨p, hp, e⟩ := valL_mem (ν := ν) (L := L) (by omega)
      exact ⟨p, List.mem_cons_of_mem _ hp, by omega⟩

/-- A list of a level's pieces is worth something exactly where one of its sets holds. -/
theorem valL_pos {ν : Nat → Nat} {L : List Piece} (h : ∀ p ∈ L, POK p) : valL ν L ≠ 0 ↔ ∃ p ∈ L, Holds p ν := by
  constructor
  · intro hn
    obtain ⟨p, hp, e⟩ := valL_mem hn
    exact ⟨p, hp, Classical.byContradiction fun hh => hn (by rw [← e, val_not hh])⟩
  · rintro ⟨p, hp, hh⟩
    have := (h p hp).pos hh
    have := le_valL (ν := ν) hp
    omega

/-! ## `ins` -/

theorem insOne_true {e : Piece} : ∀ {L : List Piece} {b b' : Nat}, insOne e L b = some (true, b') → ∃ q ∈ L, e.below q = true
  | [], b, b', h => by cases h
  | q :: L, 0, b', h => by cases h
  | q :: L, b + 1, b', h => by
    rw [insOne] at h
    split at h
    · rename_i hq; exact ⟨q, List.mem_cons_self, hq⟩
    · obtain ⟨q', hq', e⟩ := insOne_true h
      exact ⟨q', List.mem_cons_of_mem _ hq', e⟩

theorem insTwo_spec {e : Piece} : ∀ {L M : List Piece} {b b' : Nat}, insTwo e L b = some (M, b') →
    e ∈ M ∧ (∀ p ∈ M, p ∈ L ∨ p = e) ∧ ∀ o ∈ L, o ∈ M ∨ o.below e = true
  | [], M, b, b', h => by
    cases h
    exact ⟨List.mem_cons_self, fun p hp => .inr (List.mem_singleton.1 hp), fun _ h => by cases h⟩
  | o :: L, M, 0, b', h => by cases h
  | o :: L, M, b + 1, b', h => by
    rw [insTwo] at h
    split at h
    · cases h
    · rename_i M' b'' h'
      obtain ⟨h1, h2, h3⟩ := insTwo_spec h'
      cases h
      split
      · rename_i ho
        refine ⟨h1, fun p hp => (h2 p hp).imp (List.mem_cons_of_mem _) id, fun q hq => ?_⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · exact .inr ho
        · exact h3 q hq
      · refine ⟨List.mem_cons_of_mem _ h1, fun p hp => ?_, fun q hq => ?_⟩
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact .inl List.mem_cons_self
          · exact (h2 p hp).imp (List.mem_cons_of_mem _) id
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact .inl List.mem_cons_self
          · exact (h3 q hq).imp (List.mem_cons_of_mem _) id

/-- **What `ins` leaves**: pieces of the list or the new one; and every one of these is there or below one that is. -/
theorem ins_spec {L L' : List Piece} {e : Piece} {b b' : Nat} (h : ins L e b = some (L', b')) :
    (∀ p ∈ L', p ∈ L ∨ p = e) ∧ ∀ o, (o ∈ L ∨ o = e) → o ∈ L' ∨ ∃ q ∈ L', o.below q = true := by
  unfold ins at h
  split at h
  · cases h
  · rename_i b1 h1
    cases h
    refine ⟨fun p hp => .inl hp, fun o ho => ?_⟩
    rcases ho with ho | rfl
    · exact .inl ho
    · exact .inr (insOne_true h1)
  · obtain ⟨h1, h2, h3⟩ := insTwo_spec h
    refine ⟨h2, fun o ho => ?_⟩
    rcases ho with ho | rfl
    · exact (h3 o ho).imp id fun hb => ⟨e, h1, hb⟩
    · exact .inl h1

theorem ins_mem {L L' : List Piece} {e : Piece} {b b' : Nat} (h : ins L e b = some (L', b')) : ∀ p ∈ L', p ∈ L ∨ p = e := (ins_spec h).1

/-- **`ins` puts the new piece's value in.** -/
theorem ins_val {L L' : List Piece} {e : Piece} {b b' : Nat} (h : ins L e b = some (L', b')) (hL : ∀ p ∈ L, Bit p) (he : Bit e) (ν : Nat → Nat) :
    valL ν L' = max (valL ν L) (e.val ν) := by
  obtain ⟨h1, h2⟩ := ins_spec h
  have hB : ∀ p ∈ L', Bit p := fun p hp => (h1 p hp).elim (hL p) fun e' => e' ▸ he
  have key : ∀ o, (o ∈ L ∨ o = e) → o.val ν ≤ valL ν L' := fun o ho => by
    rcases h2 o ho with ho' | ⟨q, hq, hb⟩
    · exact le_valL ho'
    · exact Nat.le_trans (below_val hb (ho.elim (hL o) fun e' => e' ▸ he) (hB q hq) ν) (le_valL hq)
  refine Nat.le_antisymm (valL_le fun p hp => ?_) (Nat.max_le.2 ⟨valL_le fun p hp => key p (.inl hp), key e (.inr rfl)⟩)
  rcases h1 p hp with hp | rfl
  · exact Nat.le_trans (le_valL hp) (Nat.le_max_left _ _)
  · exact Nat.le_max_right _ _

/-- **`ins` keeps where one of the sets holds.** -/
theorem ins_holds {L L' : List Piece} {e : Piece} {b b' : Nat} (h : ins L e b = some (L', b')) (ν : Nat → Nat) :
    (∃ p ∈ L', Holds p ν) ↔ (∃ p ∈ L, Holds p ν) ∨ Holds e ν := by
  obtain ⟨h1, h2⟩ := ins_spec h
  constructor
  · rintro ⟨p, hp, hh⟩
    rcases h1 p hp with hp | rfl
    · exact .inl ⟨p, hp, hh⟩
    · exact .inr hh
  · have key : ∀ o, (o ∈ L ∨ o = e) → Holds o ν → ∃ p ∈ L', Holds p ν := fun o ho hh => by
      rcases h2 o ho with ho | ⟨q, hq, hb⟩
      · exact ⟨o, ho, hh⟩
      · exact ⟨q, hq, below_holds hb hh⟩
    rintro (⟨p, hp, hh⟩ | hh)
    · exact key p (.inl hp) hh
    · exact key e (.inr rfl) hh

/-! ## `addL`, `each`, `conds` -/

theorem addL_mem {s : Nat} {c : Piece} : ∀ {src acc acc' : List Piece} {b b' : Nat}, addL s c acc src b = some (acc', b') →
    ∀ p ∈ acc', p ∈ acc ∨ ∃ q ∈ src, p = q.join c
  | [], acc, acc', b, b', h, p, hp => by
    rw [addL] at h
    split at h
    · cases h; exact .inl hp
    · cases h
  | q :: src, acc, acc', b, b', h, p, hp => by
    rw [addL] at h
    split at h
    · split at h
      · cases h
      · rename_i M b1 hi
        rcases addL_mem h p hp with hp | ⟨q', hq', e⟩
        · rcases ins_mem hi p hp with hp | e
          · exact .inl hp
          · exact .inr ⟨q, List.mem_cons_self, e⟩
        · exact .inr ⟨q', List.mem_cons_of_mem _ hq', e⟩
    · cases h

/-- **`addL`**: the source's pieces, each with the set of `c`, are put in. -/
theorem addL_val {s : Nat} {c : Piece} (ν : Nat → Nat) : ∀ {src acc acc' : List Piece} {b b' : Nat}, addL s c acc src b = some (acc', b') →
    (∀ p ∈ acc, Bit p) → (∀ p ∈ src, Bit p) → valL ν acc' = max (valL ν acc) (valL ν (src.map (·.join c)))
  | [], acc, acc', b, b', h, _, _ => by
    rw [addL] at h
    split at h
    · cases h; exact (Nat.max_eq_left (Nat.zero_le _)).symm
    · cases h
  | q :: src, acc, acc', b, b', h, hA, hS => by
    rw [addL] at h
    split at h
    · split at h
      · cases h
      · rename_i M b1 hi
        have hq := (hS q List.mem_cons_self).join c
        have hM : ∀ p ∈ M, Bit p := fun p hp => (ins_mem hi p hp).elim (hA p) fun e => e ▸ hq
        rw [addL_val ν h hM fun p hp => hS p (List.mem_cons_of_mem _ hp), ins_val hi hA hq, List.map_cons, valL_cons]
        omega
    · cases h

theorem valL_join {c : Piece} {ν : Nat → Nat} (hc : Holds c ν) : ∀ L : List Piece, valL ν (L.map (·.join c)) = valL ν L
  | [] => rfl
  | p :: L => by rw [List.map_cons, valL_cons, valL_cons, valL_join hc L, join_val p hc]

theorem valL_join_not {c : Piece} {ν : Nat → Nat} (hc : ¬ Holds c ν) : ∀ L : List Piece, valL ν (L.map (·.join c)) = 0
  | [] => rfl
  | p :: L => by rw [List.map_cons, valL_cons, valL_join_not hc L, join_val_not p hc]; rfl

theorem each_mem {s : Nat} {A : List Piece} : ∀ {C acc acc' : List Piece} {b b' : Nat}, each s A acc C b = some (acc', b') →
    ∀ p ∈ acc', p ∈ acc ∨ ∃ q ∈ A, ∃ c ∈ C, p = q.join c
  | [], acc, acc', b, b', h, p, hp => by rw [each] at h; cases h; exact .inl hp
  | c :: C, acc, acc', b, b', h, p, hp => by
    rw [each] at h
    split at h
    · cases h
    · rename_i M b1 hi
      rcases each_mem h p hp with hp | ⟨q, hq, c', hc', e⟩
      · rcases addL_mem hi p hp with hp | ⟨q, hq, e⟩
        · exact .inl hp
        · exact .inr ⟨q, hq, c, List.mem_cons_self, e⟩
      · exact .inr ⟨q, hq, c', List.mem_cons_of_mem _ hc', e⟩

open Classical in
/-- **`each`**: `A` is put in where one of the conditions holds. -/
theorem each_val {s : Nat} {A : List Piece} (hA : ∀ p ∈ A, Bit p) (ν : Nat → Nat) : ∀ {C acc acc' : List Piece} {b b' : Nat}, each s A acc C b = some (acc', b') →
    (∀ p ∈ acc, Bit p) → valL ν acc' = max (valL ν acc) (if ∃ c ∈ C, Holds c ν then valL ν A else 0)
  | [], acc, acc', b, b', h, _ => by
    rw [each] at h; cases h
    rw [ite_eq_right (by rintro ⟨c, hc, -⟩; cases hc)]; exact (Nat.max_eq_left (Nat.zero_le _)).symm
  | c :: C, acc, acc', b, b', h, hB => by
    rw [each] at h
    split at h
    · cases h
    · rename_i M b1 hi
      have hM : ∀ p ∈ M, Bit p := fun p hp => by
        rcases addL_mem hi p hp with hp | ⟨q, hq, rfl⟩
        · exact hB p hp
        · exact (hA q hq).join c
      rw [each_val hA ν h hM, addL_val ν hi hB hA]
      by_cases hc : Holds c ν
      · rw [valL_join hc, ite_eq_left (show ∃ c' ∈ c :: C, Holds c' ν from ⟨c, List.mem_cons_self, hc⟩)]
        split <;> omega
      · rw [valL_join_not hc]
        have e : (∃ c' ∈ c :: C, Holds c' ν) ↔ ∃ c' ∈ C, Holds c' ν := by
          constructor
          · rintro ⟨c', hc', hh⟩
            rcases List.mem_cons.1 hc' with rfl | hc'
            · exact absurd hh hc
            · exact ⟨c', hc', hh⟩
          · rintro ⟨c', hc', hh⟩; exact ⟨c', List.mem_cons_of_mem _ hc', hh⟩
        simp only [e]
        omega

theorem conds_mem {s : Nat} : ∀ {src acc acc' : List Piece} {b b' : Nat}, conds s acc src b = some (acc', b') → ∀ p ∈ acc', p ∈ acc ∨ ∃ q ∈ src, p = q.cond
  | [], acc, acc', b, b', h, p, hp => by
    rw [conds] at h
    split at h
    · cases h; exact .inl hp
    · cases h
  | q :: src, acc, acc', b, b', h, p, hp => by
    rw [conds] at h
    split at h
    · split at h
      · cases h
      · rename_i M b1 hi
        rcases conds_mem h p hp with hp | ⟨q', hq', e⟩
        · rcases ins_mem hi p hp with hp | e
          · exact .inl hp
          · exact .inr ⟨q, List.mem_cons_self, e⟩
        · exact .inr ⟨q', List.mem_cons_of_mem _ hq', e⟩
    · cases h

/-- **`conds`**: one of the conditions holds exactly where one of the source's sets does. -/
theorem conds_hold {s : Nat} (ν : Nat → Nat) : ∀ {src acc acc' : List Piece} {b b' : Nat}, conds s acc src b = some (acc', b') →
    ((∃ p ∈ acc', Holds p ν) ↔ (∃ p ∈ acc, Holds p ν) ∨ ∃ p ∈ src, Holds p ν)
  | [], acc, acc', b, b', h => by
    rw [conds] at h
    split at h
    · cases h; simp
    · cases h
  | q :: src, acc, acc', b, b', h => by
    rw [conds] at h
    split at h
    · split at h
      · cases h
      · rename_i M b1 hi
        rw [conds_hold ν h, ins_holds hi]
        have e : Holds q.cond ν ↔ Holds q ν := Iff.rfl
        rw [e]
        constructor
        · rintro ((h | h) | ⟨p, hp, h⟩)
          · exact .inl h
          · exact .inr ⟨q, List.mem_cons_self, h⟩
          · exact .inr ⟨p, List.mem_cons_of_mem _ hp, h⟩
        · rintro (h | ⟨p, hp, h⟩)
          · exact .inl (.inl h)
          · rcases List.mem_cons.1 hp with rfl | hp
            · exact .inl (.inr h)
            · exact .inr ⟨p, hp, h⟩
    · cases h

/-! ## The order -/

theorem belowOne_spec {p : Piece} : ∀ {L : List Piece} {b b' : Nat} {x : Bool}, belowOne p L b = some (x, b') →
    (x = true → ∃ q ∈ L, p.below q = true) ∧ (x = false → ∀ q ∈ L, p.below q = false)
  | [], b, b', x, h => by cases h; exact ⟨fun h => (nomatch h), fun _ _ h => (nomatch h)⟩
  | q :: L, 0, b', x, h => by cases h
  | q :: L, b + 1, b', x, h => by
    rw [belowOne] at h
    split at h
    · rename_i hq; cases h; exact ⟨fun _ => ⟨q, List.mem_cons_self, hq⟩, fun h => (nomatch h)⟩
    · rename_i hq
      obtain ⟨h1, h2⟩ := belowOne_spec h
      refine ⟨fun hx => ?_, fun hx r hr => ?_⟩
      · obtain ⟨r, hr, e⟩ := h1 hx; exact ⟨r, List.mem_cons_of_mem _ hr, e⟩
      · rcases List.mem_cons.1 hr with rfl | hr
        · simpa using hq
        · exact h2 hx r hr

theorem belowL_spec {B : List Piece} : ∀ {A : List Piece} {b b' : Nat} {x : Bool}, belowL B A b = some (x, b') →
    (x = true → ∀ p ∈ A, ∃ q ∈ B, p.below q = true) ∧ (x = false → ∃ p ∈ A, ∀ q ∈ B, p.below q = false)
  | [], b, b', x, h => by cases h; exact ⟨fun _ _ h => (nomatch h), fun h => (nomatch h)⟩
  | p :: A, b, b', x, h => by
    rw [belowL] at h
    split at h
    · cases h
    · rename_i b1 h1
      cases h
      exact ⟨fun h => (nomatch h), fun _ => ⟨p, List.mem_cons_self, (belowOne_spec h1).2 rfl⟩⟩
    · rename_i b1 h1
      obtain ⟨h2, h3⟩ := belowL_spec h
      refine ⟨fun hx r hr => ?_, fun hx => ?_⟩
      · rcases List.mem_cons.1 hr with rfl | hr
        · exact (belowOne_spec h1).1 rfl
        · exact h2 hx r hr
      · obtain ⟨r, hr, e⟩ := h3 hx; exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

theorem exists_bound : ∀ L : List Piece, ∃ M, ∀ q ∈ L, q.k ≤ M
  | [] => ⟨0, fun _ h => by cases h⟩
  | p :: L => have ⟨M, hM⟩ := exists_bound L
    ⟨M + p.k, fun q hq => by rcases List.mem_cons.1 hq with rfl | hq; exact Nat.le_add_left _ _; have := hM q hq; omega⟩

/-- **A piece that is below none of a list is worth more than the list somewhere**: 1 on its set, large at its own parameter, 0 elsewhere. -/
theorem exists_sep {p : Piece} {B : List Piece} (hp : POK p) (hB : ∀ q ∈ B, p.below q = false) : ∃ ν : Nat → Nat, (∀ i, p.has i = false → ν i = 0) ∧ valL ν B < p.val ν := by
  obtain ⟨M, hM⟩ := exists_bound B
  let ν : Nat → Nat := fun i => if p.has i = true then (if i + 1 = p.x then M + 2 else 1) else 0
  have hin : ∀ i, p.has i = true → ν i = if i + 1 = p.x then M + 2 else 1 := fun i hi => ite_eq_left hi
  have hout : ∀ i, p.has i = false → ν i = 0 := fun i hi => ite_eq_right (by rw [hi]; decide)
  have hle1 : ∀ i, i + 1 ≠ p.x → ν i ≤ 1 := fun i hi => by
    cases h : p.has i
    · rw [hout i h]; decide
    · rw [hin i h, ite_eq_right hi]; exact Nat.le_refl _
  have hH : Holds p ν := fun i hi => by rw [hin i hi]; split <;> omega
  have hpos := hp.pos hH
  refine ⟨ν, hout, ?_⟩
  have key : ∀ q ∈ B, q.val ν < p.val ν := fun q hq => by
    by_cases hqh : Holds q ν
    · have hsub : q.sub p = true := sub_iff.2 fun i hi => by
        cases h : p.has i
        · exact absurd (hout i h) (hqh i hi)
        · rfl
      have hb := hB q hq
      unfold Piece.below at hb
      rw [hsub, Bool.true_and] at hb
      have hk := hM q hq
      rw [val_holds hqh, val_holds hH]
      split at hb
      · rename_i hx; have := of_decide_eq_false hb; rw [hx]; omega
      · rename_i hx
        by_cases hx0 : p.x = 0
        · rw [decide_eq_true hx0, Bool.true_and] at hb
          have := of_decide_eq_false hb
          have := hp.num hx0
          have := hp.bit.lt
          rw [ite_eq_left hx0]
          split
          · omega
          · have := hle1 (q.x - 1) (by omega); omega
        · have hv : ν (p.x - 1) = M + 2 := by rw [hin _ (hp.bit.own hx0), ite_eq_left (by omega)]
          rw [ite_eq_right hx0, hv]
          split
          · omega
          · have := hle1 (q.x - 1) (by omega); omega
    · rw [val_not hqh]; omega
  by_cases h0 : valL ν B = 0
  · rw [h0]; omega
  · obtain ⟨q, hq, e⟩ := valL_mem h0
    rw [← e]; exact key q hq

/-- **`belowL` decides the order of two lists.** -/
theorem belowL_iff {A B : List Piece} {b b' : Nat} {x : Bool} (h : belowL B A b = some (x, b')) (hA : ∀ p ∈ A, POK p) (hB : ∀ p ∈ B, POK p) :
    x = true ↔ ∀ ν, valL ν A ≤ valL ν B := by
  obtain ⟨h1, h2⟩ := belowL_spec h
  constructor
  · intro hx ν
    refine valL_le fun p hp => ?_
    obtain ⟨q, hq, e⟩ := h1 hx p hp
    exact Nat.le_trans (below_val e (hA p hp).bit (hB q hq).bit ν) (le_valL hq)
  · intro hle
    cases x
    · obtain ⟨p, hp, hn⟩ := h2 rfl
      obtain ⟨ν, -, hlt⟩ := exists_sep (hA p hp) hn
      have := hle ν
      have := le_valL (ν := ν) hp
      omega
    · rfl

/-! ## The parameters' numbers -/

/-- The value of parameter number `i`. -/
def numOf (par : List Name) (φ : Name → Nat) (i : Nat) : Nat := match par[i]? with
  | some x => φ x
  | none => 0

/-- **A piece of a level's list, its parameters among the first `n`.** -/
structure PB (n : Nat) (p : Piece) : Prop where
  ok : POK p
  lt : ∀ i, p.has i = true → i < n

theorem PB.mono {n m : Nat} {p : Piece} (h : PB n p) (hm : n ≤ m) : PB m p := ⟨h.ok, fun i hi => Nat.lt_of_lt_of_le (h.lt i hi) hm⟩

/-- A piece's value depends on its own parameters alone. -/
theorem val_congr {n : Nat} {p : Piece} (h : PB n p) {ν μ : Nat → Nat} (he : ∀ i < n, ν i = μ i) : p.val ν = p.val μ := by
  have e : Holds p ν ↔ Holds p μ := by
    constructor
    · intro hh i hi; rw [← he i (h.lt i hi)]; exact hh i hi
    · intro hh i hi; rw [he i (h.lt i hi)]; exact hh i hi
  by_cases hh : Holds p ν
  · rw [val_holds hh, val_holds (e.1 hh)]
    by_cases hx : p.x = 0
    · rw [ite_eq_left hx, ite_eq_left hx]
    · rw [ite_eq_right hx, ite_eq_right hx, he _ (h.lt _ (h.ok.bit.own hx))]
  · rw [val_not hh, val_not fun h' => hh (e.2 h')]

theorem valL_congr {n : Nat} {ν μ : Nat → Nat} (he : ∀ i < n, ν i = μ i) {L : List Piece} (h : ∀ p ∈ L, PB n p) : valL ν L = valL μ L := by
  induction L with
  | nil => exact (valL_nil ν).trans (valL_nil μ).symm
  | cons p L ih =>
    have h1 := val_congr (h p List.mem_cons_self) he
    have h2 := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [valL_cons, valL_cons, h1, h2]

theorem numOf_append (par Q : List Name) (φ : Name → Nat) : ∀ i < par.length, numOf (par ++ Q) φ i = numOf par φ i := fun i hi => by
  unfold numOf; rw [List.getElem?_append_left hi]

/-- Different names take any values. -/
theorem exists_names {par : List Name} (hn : par.Nodup) (ν : Nat → Nat) : ∃ φ, ∀ i < par.length, numOf par φ i = ν i := by
  refine ⟨fun y => ν (par.idxOf y), fun i hi => ?_⟩
  unfold numOf
  rw [List.getElem?_eq_getElem hi]
  show ν (par.idxOf par[i]) = ν i
  rw [hn.idxOf_getElem i hi]

/-- **`belowL` decides the order of two lists over names.** -/
theorem belowL_iff_names {A B : List Piece} {b b' : Nat} {x : Bool} {par : List Name} (h : belowL B A b = some (x, b')) (hn : par.Nodup) (hA : ∀ p ∈ A, PB par.length p)
    (hB : ∀ p ∈ B, PB par.length p) : x = true ↔ ∀ φ, valL (numOf par φ) A ≤ valL (numOf par φ) B := by
  have h0 := belowL_iff h (fun p hp => (hA p hp).ok) fun p hp => (hB p hp).ok
  constructor
  · intro hx φ; exact h0.1 hx _
  · intro hle
    refine h0.2 fun ν => ?_
    obtain ⟨φ, hφ⟩ := exists_names hn ν
    have := hle φ
    rwa [valL_congr hφ hA, valL_congr hφ hB] at this

/-! ## The run's state -/

/-- The pieces from place `f` up to `e`. -/
def sl (pool : List Piece) (f e : Nat) : List Piece := (pool.drop f).take (e - f)

theorem slice_eq (σ : St) (f e : Nat) : σ.slice f e = sl σ.pool f e := rfl

theorem sl_append {pool : List Piece} {f e : Nat} (hf : f ≤ e) (he : e ≤ pool.length) (P : List Piece) : sl (pool ++ P) f e = sl pool f e := by
  unfold sl
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]

theorem sl_new (pool M : List Piece) : sl (pool ++ M) pool.length (pool.length + M.length) = M := by
  unfold sl
  rw [List.drop_left, Nat.add_sub_cancel_left, List.take_length]

theorem sl_empty (pool : List Piece) (f : Nat) : sl pool f f = [] := by
  unfold sl; rw [Nat.sub_self, List.take_zero]

/-- **The list of a level**: its pieces' own parameters, their numbers (at most `K`), its value. -/
structure Kept (par : List Name) (pool : List Piece) (K : Nat) (l : Level) (f e : Nat) : Prop where
  fe : f ≤ e
  le : e ≤ pool.length
  pb : ∀ p ∈ sl pool f e, PB par.length p
  kb : ∀ p ∈ sl pool f e, p.k ≤ K
  val : ∀ φ, valL (numOf par φ) (sl pool f e) = eval φ l

theorem Kept.mono {par : List Name} {pool : List Piece} {K : Nat} {l : Level} {f e : Nat} (h : Kept par pool K l f e) (Q : List Name) (P : List Piece) {K' : Nat} (hK : K ≤ K') :
    Kept (par ++ Q) (pool ++ P) K' l f e where
  fe := h.fe
  le := by rw [List.length_append]; exact Nat.le_trans h.le (Nat.le_add_right _ _)
  pb p hp := by
    rw [sl_append h.fe h.le] at hp
    exact (h.pb p hp).mono (by rw [List.length_append]; exact Nat.le_add_right _ _)
  kb p hp := by
    rw [sl_append h.fe h.le] at hp
    exact Nat.le_trans (h.kb p hp) hK
  val φ := by
    rw [sl_append h.fe h.le, valL_congr (numOf_append par Q φ) h.pb]
    exact h.val φ

structure Inv (σ : St) : Prop where
  kept : ∀ l r, (l, r) ∈ σ.memo → Kept σ.par σ.pool σ.memo.length l r.1 r.2
  nodup : σ.par.Nodup
  /-- a parameter that has a number has its list -/
  pars : ∀ x ∈ σ.par, ∃ r, (Level.param x, r) ∈ σ.memo
  /-- two lists that are not empty and begin at one place are one -/
  uniq : ∀ l r l' r', (l, r) ∈ σ.memo → (l', r') ∈ σ.memo → r.1 ≠ r.2 → r'.1 ≠ r'.2 → r.1 = r'.1 → r.2 = r'.2
  count : σ.memo.length + σ.left = 1000

theorem Inv.init : Inv St.init where
  kept _ _ h := nomatch h
  nodup := List.nodup_nil
  pars _ h := nomatch h
  uniq _ _ _ _ h := nomatch h
  count := rfl

/-- **The state only grows.** -/
structure Ext (σ τ : St) : Prop where
  pool : ∃ P, τ.pool = σ.pool ++ P
  par : ∃ Q, τ.par = σ.par ++ Q
  memo : ∀ q ∈ σ.memo, q ∈ τ.memo
  num : σ.memo.length ≤ τ.memo.length

theorem Ext.refl (σ : St) : Ext σ σ := ⟨⟨[], (List.append_nil _).symm⟩, ⟨[], (List.append_nil _).symm⟩, fun _ h => h, Nat.le_refl _⟩

theorem Ext.trans {a b c : St} (h : Ext a b) (h' : Ext b c) : Ext a c where
  pool := have ⟨P, e⟩ := h.pool; have ⟨P', e'⟩ := h'.pool; ⟨P ++ P', by rw [e', e, List.append_assoc]⟩
  par := have ⟨P, e⟩ := h.par; have ⟨P', e'⟩ := h'.par; ⟨P ++ P', by rw [e', e, List.append_assoc]⟩
  memo q hq := h'.memo q (h.memo q hq)
  num := Nat.le_trans h.num h'.num

theorem Kept.ext {σ τ : St} (h : Ext σ τ) {l : Level} {f e : Nat} (hk : Kept σ.par σ.pool σ.memo.length l f e) : Kept τ.par τ.pool τ.memo.length l f e := by
  obtain ⟨P, eP⟩ := h.pool
  obtain ⟨Q, eQ⟩ := h.par
  rw [eP, eQ]
  exact hk.mono Q P h.num

/-- **An answer**: the list of the level asked, empty or kept. -/
structure Ans (σ : St) (l : Level) (r : Nat × Nat) (τ : St) : Prop where
  inv : Inv τ
  ext : Ext σ τ
  kept : Kept τ.par τ.pool τ.memo.length l r.1 r.2
  mem : r.1 = r.2 ∨ ∃ m, (m, r) ∈ τ.memo

theorem get_mem {σ : St} {l : Level} {r : Nat × Nat} (h : σ.get l = some r) : (l, r) ∈ σ.memo := by
  unfold St.get at h
  obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.1 h
  have h1 := List.mem_of_find?_eq_some hq
  have h2 := List.find?_some hq
  obtain ⟨m, r'⟩ := q
  have e2 : m = l := eq_of_beq h2
  rw [← e2, ← e]; exact h1

theorem get_none {σ : St} {l : Level} (h : σ.get l = none) (r : Nat × Nat) : (l, r) ∉ σ.memo := fun hm => by
  unfold St.get at h
  have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) _ hm
  exact this (beq_self_eq_true l)

/-- An answer that is empty or kept begins where a kept list that is not empty begins only if it is that list. -/
theorem Inv.shared {σ : St} (hI : Inv σ) {r : Nat × Nat} (h : r.1 = r.2 ∨ ∃ m, (m, r) ∈ σ.memo) :
    ∀ m r', (m, r') ∈ σ.memo → r.1 ≠ r.2 → r'.1 ≠ r'.2 → r.1 = r'.1 → r.2 = r'.2 := fun m r' hm h1 h2 e => by
  rcases h with h | ⟨m', hm'⟩
  · exact absurd h h1
  · exact hI.uniq m' r m r' hm' hm h1 h2 e

/-- A list made behind the pool begins where no kept list that is not empty begins. -/
theorem Inv.fresh {σ : St} (hI : Inv σ) {r : Nat × Nat} (h : σ.pool.length ≤ r.1) :
    ∀ m r', (m, r') ∈ σ.memo → r.1 ≠ r.2 → r'.1 ≠ r'.2 → r.1 = r'.1 → r.2 = r'.2 := fun m r' hm _ h2 e => by
  have hk := hI.kept m r' hm
  have := hk.fe
  have := hk.le
  omega

/-- **A list is kept.** -/
theorem keep_ans {σ τ σ' : St} {l : Level} {r r' : Nat × Nat} {P : List Piece} {Q : List Name} (hI : Inv σ) (h : St.keep τ l r = some (r', σ')) (hp : τ.pool = σ.pool ++ P)
    (hq : τ.par = σ.par ++ Q) (hm : τ.memo = σ.memo) (hl : τ.left = σ.left) (hn : τ.par.Nodup) (hQ : ∀ x ∈ Q, l = .param x)
    (hK : Kept τ.par τ.pool (σ.memo.length + 1) l r.1 r.2)
    (hu : ∀ m r', (m, r') ∈ σ.memo → r.1 ≠ r.2 → r'.1 ≠ r'.2 → r.1 = r'.1 → r.2 = r'.2) : Ans σ l r' σ' := by
  unfold St.keep at h
  split at h
  · cases h
  · rename_i n hleft
    cases h
    have hlen : ((l, r) :: τ.memo).length = σ.memo.length + 1 := by rw [List.length_cons, hm]
    refine ⟨⟨fun m r' hmem => ?_, hn, fun x hx => ?_, fun m r₁ m' r₂ h1 h2 => ?_, ?_⟩, ⟨⟨P, hp⟩, ⟨Q, hq⟩, fun q hq' => List.mem_cons_of_mem _ (hm ▸ hq'), ?_⟩, ?_, .inr ⟨l, List.mem_cons_self⟩⟩
    · show Kept τ.par τ.pool ((l, r) :: τ.memo).length m r'.1 r'.2
      rw [hlen]
      rcases List.mem_cons.1 hmem with e | hmem
      · cases e; exact hK
      · rw [hp, hq]; exact (hI.kept m r' (hm ▸ hmem)).mono Q P (Nat.le_succ _)
    · have hx' : x ∈ τ.par := hx
      rw [hq] at hx'
      rcases List.mem_append.1 hx' with hx' | hx'
      · obtain ⟨r', hr'⟩ := hI.pars x hx'
        exact ⟨r', List.mem_cons_of_mem _ (hm ▸ hr')⟩
      · exact ⟨r, by rw [← hQ x hx']; exact List.mem_cons_self⟩
    · rcases List.mem_cons.1 h1 with e1 | h1 <;> rcases List.mem_cons.1 h2 with e2 | h2
      · cases e1; cases e2; exact fun _ _ _ => rfl
      · cases e1; exact hu m' r₂ (hm ▸ h2)
      · cases e2; exact fun a b c => (hu m r₁ (hm ▸ h1) b a c.symm).symm
      · exact hI.uniq m r₁ m' r₂ (hm ▸ h1) (hm ▸ h2)
    · show ((l, r) :: τ.memo).length + n = 1000
      have := hI.count
      rw [hlen]; omega
    · show σ.memo.length ≤ ((l, r) :: τ.memo).length
      rw [hlen]; exact Nat.le_succ _
    · show Kept τ.par τ.pool ((l, r) :: τ.memo).length l r.1 r.2
      rw [hlen]; exact hK

/-! ## The arms of `go` -/

theorem PB.join {n : Nat} {p c : Piece} (h : PB n p) (hc : ∀ i, c.has i = true → i < n) : PB n (p.join c) :=
  ⟨h.ok.join c, fun i hi => by rw [join_has] at hi; exact (Bool.or_eq_true_iff.1 hi).elim (h.lt i) (hc i)⟩

/-- One more for every piece, and a 1: one more for the list. -/
theorem valL_up {ν : Nat → Nat} : ∀ {L : List Piece}, (∀ p ∈ L, p.k < 4294967295) → max (valL ν (L.map Piece.up)) 1 = valL ν L + 1
  | [], _ => rfl
  | p :: L, h => by
    have ih := valL_up (ν := ν) (L := L) fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [List.map_cons, valL_cons, valL_cons]
    have e : Holds p.up ν ↔ Holds p ν := Iff.rfl
    by_cases hh : Holds p ν
    · have : p.up.val ν = p.val ν + 1 := by
        rw [val_holds hh, val_holds (e.2 hh), up_k (h p List.mem_cons_self)]
        show p.k + 1 + (if p.x = 0 then 0 else ν (p.x - 1)) = _
        omega
      omega
    · rw [val_not hh, val_not fun h' => hh (e.1 h')]; omega

theorem numOf_last (par : List Name) (x : Name) (φ : Name → Nat) : numOf (par ++ [x]) φ par.length = φ x := by
  unfold numOf; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

theorem eval_side (φ : Name → Nat) (a c : Level) : eval φ (.max a c) = max (eval φ (side a c).1) (eval φ (side a c).2) := by
  show max (eval φ a) (eval φ c) = _
  unfold side
  split
  · rfl
  · split
    · exact Nat.max_comm _ _
    · rfl

/-- A list that stands already. -/
theorem have_spec {σ : St} (hI : Inv σ) {l : Level} {L : List Piece} (h : σ.have l = some L) :
    (∀ p ∈ L, PB σ.par.length p) ∧ (∀ p ∈ L, p.k ≤ σ.memo.length) ∧ ∀ φ, valL (numOf σ.par φ) L = eval φ l := by
  unfold St.have at h
  split at h
  · cases h; exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ => rfl⟩
  · obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 h
    have hk := hI.kept _ _ (get_mem hr)
    rw [← e, slice_eq]
    exact ⟨hk.pb, hk.kb, hk.val⟩

/-- A list that stands already is put behind another one. -/
theorem addL_have {σ : St} (hI : Inv σ) {l : Level} {L acc M : List Piece} {s b b' : Nat} (hL : σ.have l = some L) (h : addL s (Piece.num 0) acc L b = some (M, b'))
    (hA : ∀ p ∈ acc, PB σ.par.length p ∧ p.k ≤ σ.memo.length) :
    (∀ p ∈ M, PB σ.par.length p ∧ p.k ≤ σ.memo.length) ∧ ∀ φ, valL (numOf σ.par φ) M = max (valL (numOf σ.par φ) acc) (eval φ l) := by
  obtain ⟨h1, h2, h3⟩ := have_spec hI hL
  refine ⟨fun p hp => ?_, fun φ => ?_⟩
  · rcases addL_mem h p hp with hp | ⟨q, hq, rfl⟩
    · exact hA p hp
    · exact ⟨(h1 q hq).join fun i hi => (by rw [num_has] at hi; cases hi), h2 q hq⟩
  · rw [addL_val _ h (fun p hp => (hA p hp).1.ok.bit) fun p hp => (h1 p hp).ok.bit, valL_join (num_holds 0 _), h3]

theorem second_spec {σ : St} (hI : Inv σ) : ∀ {l : Level} {acc M : List Piece} {b b' : Nat}, isMax l = true → second σ l acc b = some (M, b') →
    (∀ p ∈ acc, PB σ.par.length p ∧ p.k ≤ σ.memo.length) →
    (∀ p ∈ M, PB σ.par.length p ∧ p.k ≤ σ.memo.length) ∧ ∀ φ, valL (numOf σ.par φ) M = max (valL (numOf σ.par φ) acc) (eval φ l)
  | .max a c, acc, M, b, b', _, h, hA => by
    rw [second] at h
    split at h
    · cases h
    · rename_i L hL
      split at h
      · cases h
      · rename_i M₁ b₁ h1
        obtain ⟨hA1, hv1⟩ := addL_have hI hL h1 hA
        split at h
        · rename_i hmax
          have := side_lt a c
          obtain ⟨h3, h4⟩ := second_spec hI hmax h hA1
          refine ⟨h3, fun φ => ?_⟩
          rw [h4, hv1, eval_side, Nat.max_assoc]
        · split at h
          · cases h
          · rename_i L' hL'
            obtain ⟨h3, h4⟩ := addL_have hI hL' h hA1
            refine ⟨h3, fun φ => ?_⟩
            rw [h4, hv1, eval_side, Nat.max_assoc]
termination_by l => sizeOf l

theorem first_spec {goD : Level → St → Option ((Nat × Nat) × St)} (hgo : ∀ l σ r τ, goD l σ = some (r, τ) → Inv σ → Ans σ l r τ) :
    ∀ {l : Level} {σ τ : St}, first goD l σ = some τ → Inv σ → Inv τ ∧ Ext σ τ
  | .max a c, σ, τ, h, hI => by
    rw [first] at h
    split at h
    · cases h
    · rename_i r σ₁ h1
      have a1 := hgo _ _ _ _ h1 hI
      split at h
      · have := side_lt a c
        obtain ⟨h2, h3⟩ := first_spec hgo h a1.inv
        exact ⟨h2, a1.ext.trans h3⟩
      · obtain ⟨⟨r', τ'⟩, h2, e⟩ := Option.map_eq_some_iff.1 h
        cases e
        have a2 := hgo _ _ _ _ h2 a1.inv
        exact ⟨a2.inv, a1.ext.trans a2.ext⟩
  | .zero, σ, τ, h, hI => by rw [first] at h; cases h; exact ⟨hI, .refl _⟩; exact fun _ _ e => nomatch e
  | .succ _, σ, τ, h, hI => by rw [first] at h; cases h; exact ⟨hI, .refl _⟩; exact fun _ _ e => nomatch e
  | .imax _ _, σ, τ, h, hI => by rw [first] at h; cases h; exact ⟨hI, .refl _⟩; exact fun _ _ e => nomatch e
  | .param _, σ, τ, h, hI => by rw [first] at h; cases h; exact ⟨hI, .refl _⟩; exact fun _ _ e => nomatch e
termination_by l => sizeOf l

/-- A list made behind the pool. -/
theorem Kept.new {par : List Name} {pool M : List Piece} {K : Nat} {l : Level} (h : ∀ p ∈ M, PB par.length p ∧ p.k ≤ K) (hv : ∀ φ, valL (numOf par φ) M = eval φ l) :
    Kept par (pool ++ M) K l pool.length (pool.length + M.length) where
  fe := Nat.le_add_right _ _
  le := by rw [List.length_append]; exact Nat.le_refl _
  pb p hp := by rw [sl_new] at hp; exact (h p hp).1
  kb p hp := by rw [sl_new] at hp; exact (h p hp).2
  val φ := by rw [sl_new]; exact hv φ

theorem ans_zero {σ : St} (hI : Inv σ) : Ans σ .zero (σ.pool.length, σ.pool.length) σ :=
  ⟨hI, .refl _, ⟨Nat.le_refl _, Nat.le_refl _, fun p hp => (by rw [sl_empty] at hp; cases hp), fun p hp => (by rw [sl_empty] at hp; cases hp), fun φ => by rw [sl_empty]; rfl⟩, .inl rfl⟩

theorem ans_get {σ : St} (hI : Inv σ) {l : Level} {r : Nat × Nat} (h : σ.get l = some r) : Ans σ l r σ :=
  ⟨hI, .refl _, hI.kept _ _ (get_mem h), .inr ⟨l, get_mem h⟩⟩

/-- The same answer, seen from an earlier state. -/
theorem Ans.trans {σ τ υ : St} {l : Level} {r : Nat × Nat} (h : Ext σ τ) (a : Ans τ l r υ) : Ans σ l r υ := ⟨a.inv, h.trans a.ext, a.kept, a.mem⟩

theorem nil_pool (σ : St) : σ.pool = σ.pool ++ [] := (List.append_nil _).symm

theorem nil_par (σ : St) : σ.par = σ.par ++ [] := (List.append_nil _).symm

/-- **`go` keeps the state's sense and answers the level's list.** -/
theorem go_val : ∀ (d : Nat) (l : Level) (σ : St) (r : Nat × Nat) (τ : St), go d l σ = some (r, τ) → Inv σ → Ans σ l r τ := by
  intro d
  induction d with
  | zero =>
    intro l σ r τ h hI
    cases l with
    | zero => rw [go] at h; cases h; exact ans_zero hI
    | _ =>
      simp only [go] at h
      obtain ⟨r', hr, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      exact ans_get hI hr
  | succ d ih =>
    intro l σ r τ h hI
    have hc := hI.count
    cases l with
    | zero => rw [go] at h; cases h; exact ans_zero hI
    | succ a =>
      simp only [go] at h
      split at h
      · rename_i r' hr; cases h; exact ans_get hI hr
      · split at h
        · cases h
        · rename_i r₁ σ₁ h1
          have a1 := ih _ _ _ _ h1 hI
          have hc1 := a1.inv.count
          split at h
          · split at h
            · cases h
            · rename_i M b' hins
              have hk := a1.kept
              have hsm : ∀ p ∈ σ₁.slice r₁.1 r₁.2, p.k < 4294967295 := fun p hp => by have := hk.kb p hp; omega
              have hL : ∀ p ∈ (σ₁.slice r₁.1 r₁.2).map Piece.up, PB σ₁.par.length p ∧ p.k ≤ σ₁.memo.length + 1 := fun p hp => by
                obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
                have h2 := hk.pb q hq
                exact ⟨⟨h2.ok.up (hsm q hq), h2.lt⟩, by rw [up_k (hsm q hq)]; exact Nat.succ_le_succ (hk.kb q hq)⟩
              have h1b : Bit (Piece.num 1) := (POK.of_num (k := 1) (by decide) (by decide)).bit
              refine (keep_ans a1.inv h rfl (nil_par σ₁) rfl rfl a1.inv.nodup (fun _ h => nomatch h) (.new (fun p hp => ?_) fun φ => ?_) (a1.inv.fresh (Nat.le_refl _))).trans a1.ext
              · rcases ins_mem hins p hp with hp | rfl
                · exact hL p hp
                · exact ⟨⟨POK.of_num (by decide) (by decide), fun i hi => by rw [num_has] at hi; cases hi⟩, Nat.le_add_left _ _⟩
              · rw [ins_val hins (fun p hp => (hL p hp).1.ok.bit) h1b, num_val, valL_up hsm, slice_eq, hk.val]; rfl
          · cases h
    | param x =>
      simp only [go] at h
      split at h
      · rename_i r' hr; cases h; exact ans_get hI hr
      · rename_i hg
        split at h
        · rename_i hroom
          have hx : x ∉ σ.par := fun hx => by obtain ⟨r', hr'⟩ := hI.pars x hx; exact get_none hg r' hr'
          have hnd : (σ.par ++ [x]).Nodup := List.nodup_append.2 ⟨hI.nodup, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun a ha b hb => by
            rw [List.mem_singleton.1 hb]; exact fun e => hx (e ▸ ha)⟩
          refine keep_ans hI h rfl rfl rfl rfl hnd (fun y hy => by rw [List.mem_singleton.1 hy]) (.new (M := [Piece.par σ.par.length]) (fun p hp => ?_) fun φ => ?_) (hI.fresh (Nat.le_refl _))
          · rw [List.mem_singleton.1 hp]
            exact ⟨⟨POK.of_par hroom.1, fun i hi => by rw [par_has hroom.1] at hi; rw [of_decide_eq_true hi, List.length_append]; exact Nat.lt_succ_self _⟩, Nat.zero_le _⟩
          · rw [valL_cons, valL_nil, par_val hroom.1, numOf_last]; exact Nat.max_eq_left (Nat.zero_le _)
        · cases h
    | max a c =>
      simp only [go] at h
      split at h
      · rename_i r' hr; cases h; exact ans_get hI hr
      · split at h
        · cases h
        · rename_i σ₁ h1
          obtain ⟨i1, x1⟩ := first_spec (fun l σ r τ => ih l σ r τ) h1 hI
          split at h
          · cases h
          · rename_i M b' h2
            obtain ⟨h3, h4⟩ := second_spec i1 rfl h2 fun _ h => nomatch h
            refine (keep_ans i1 h rfl (nil_par σ₁) rfl rfl i1.nodup (fun _ h => nomatch h) (.new (fun p hp => ⟨(h3 p hp).1, Nat.le_succ_of_le (h3 p hp).2⟩) fun φ => ?_)
              (i1.fresh (Nat.le_refl _))).trans x1
            rw [h4, valL_nil]; exact Nat.max_eq_right (Nat.zero_le _)
    | imax a c =>
      simp only [go] at h
      split at h
      · rename_i r' hr; cases h; exact ans_get hI hr
      · split at h
        · cases h
        · rename_i rc σ₁ h1
          have a1 := ih _ _ _ _ h1 hI
          have kc := a1.kept
          have ev : ∀ φ, eval φ (.imax a c) = if eval φ c = 0 then 0 else max (eval φ a) (eval φ c) := fun φ => rfl
          split at h
          · rename_i he
            have hc0 : ∀ φ, eval φ c = 0 := fun φ => by rw [← kc.val φ, he, sl_empty]; rfl
            refine (keep_ans a1.inv h (nil_pool σ₁) (nil_par σ₁) rfl rfl a1.inv.nodup (fun _ h => nomatch h) ⟨kc.fe, kc.le, kc.pb, fun p hp => Nat.le_succ_of_le (kc.kb p hp), fun φ => ?_⟩
              (a1.inv.shared a1.mem)).trans a1.ext
            rw [kc.val, ev, hc0]; rfl
          · rename_i hne
            split at h
            · cases h
            · rename_i ra σ₂ h2
              have a2 := ih _ _ _ _ h2 a1.inv
              have ka := a2.kept
              have kc2 := kc.ext a2.ext
              have mc2 : rc.1 = rc.2 ∨ ∃ m, (m, rc) ∈ σ₂.memo := a1.mem.imp id fun ⟨m, hm⟩ => ⟨m, a2.ext.memo _ hm⟩
              split at h
              · rename_i he
                refine (keep_ans a2.inv h (nil_pool σ₂) (nil_par σ₂) rfl rfl a2.inv.nodup (fun _ h => nomatch h) ⟨kc2.fe, kc2.le, kc2.pb, fun p hp => Nat.le_succ_of_le (kc2.kb p hp), fun φ => ?_⟩
                  (a2.inv.shared mc2)).trans (a1.ext.trans a2.ext)
                have hle : eval φ a ≤ eval φ c := by
                  by_cases h0 : ra.1 = ra.2
                  · rw [← ka.val φ, h0, sl_empty]; exact Nat.zero_le _
                  · have e1 := he.resolve_left h0
                    obtain ⟨m, hm⟩ := mc2.resolve_left hne
                    have e2 := a2.inv.shared a2.mem m rc hm h0 hne e1
                    rw [← ka.val φ, ← kc2.val φ, e1, e2]; exact Nat.le_refl _
                rw [kc2.val, ev]; split <;> omega
              · split at h
                · cases h
                · rename_i D b₁ h3
                  split at h
                  · split at h
                    · cases h
                    · rename_i M b₂ h4
                      have hlen : (σ₂.pool ++ D).length = σ₂.pool.length + D.length := List.length_append
                      have hD : ∀ p ∈ D, ∀ i, p.has i = true → i < σ₂.par.length := fun p hp i hi => by
                        rcases conds_mem h3 p hp with hp | ⟨q, hq, rfl⟩
                        · cases hp
                        · exact (kc2.pb q hq).lt i hi
                      have hM : ∀ p ∈ M, PB σ₂.par.length p ∧ p.k ≤ σ₂.memo.length + 1 := fun p hp => by
                        rcases each_mem h4 p hp with hp | ⟨q, hq, e, he, rfl⟩
                        · exact ⟨kc2.pb p hp, Nat.le_succ_of_le (kc2.kb p hp)⟩
                        · exact ⟨(ka.pb q hq).join (hD e he), Nat.le_succ_of_le (ka.kb q hq)⟩
                      have hv : ∀ φ, valL (numOf σ₂.par φ) M = eval φ (.imax a c) := fun φ => by
                        rw [each_val (fun p hp => (ka.pb p hp).ok.bit) _ h4 fun p hp => (kc2.pb p hp).ok.bit, ev, slice_eq, kc2.val, ka.val]
                        have hh := conds_hold (numOf σ₂.par φ) h3
                        have hz := valL_pos (ν := numOf σ₂.par φ) fun p hp => (kc2.pb p hp).ok
                        rw [kc2.val] at hz
                        by_cases h0 : eval φ c = 0
                        · rw [ite_eq_left h0, ite_eq_right fun hd => ?_, h0]; rfl
                          rcases hh.1 hd with ⟨p, hp, -⟩ | hd
                          · cases hp
                          · exact hz.2 hd h0
                        · rw [ite_eq_right h0, ite_eq_left (hh.2 (.inr (hz.1 h0)))]; exact Nat.max_comm _ _
                      have hK := Kept.new (pool := σ₂.pool ++ D) hM hv
                      rw [hlen] at hK
                      exact (keep_ans a2.inv h (List.append_assoc _ _ _) (nil_par σ₂) rfl rfl a2.inv.nodup (fun _ h => nomatch h) hK
                        (a2.inv.fresh (Nat.le_add_right _ _))).trans (a1.ext.trans a2.ext)
                  · cases h

/-! ## The answer -/

/-- **An answer that is not 0 is con-leche's `leq`, both ways.** -/
theorem nfCode_eq {l r : Level} (h : nfCode l r ≠ 0) : nfCode l r = 4 + (leq l r).toNat + 2 * (leq r l).toNat := by
  unfold nfCode at h ⊢
  split at h
  · exact absurd rfl h
  · rename_i p σ₁ h1
    split at h
    · exact absurd rfl h
    · rename_i q σ₂ h2
      have a1 := go_val _ _ _ _ _ h1 Inv.init
      have a2 := go_val _ _ _ _ _ h2 a1.inv
      have kl := a1.kept.ext a2.ext
      have kr := a2.kept
      split at h
      · exact absurd rfl h
      · rename_i x b h3
        split at h
        · exact absurd rfl h
        · rename_i y b' h4
          have e1 : x = leq l r := by
            rw [Bool.eq_iff_iff, belowL_iff_names h3 a2.inv.nodup kl.pb kr.pb, leq_iff]
            exact forall_congr' fun φ => by rw [slice_eq, slice_eq, kl.val, kr.val]
          have e2 : y = leq r l := by
            rw [Bool.eq_iff_iff, belowL_iff_names h4 a2.inv.nodup kr.pb kl.pb, leq_iff]
            exact forall_congr' fun φ => by rw [slice_eq, slice_eq, kl.val, kr.val]
          rw [e1, e2]

/-! ## Which levels get a list -/

/-- What a run keeps new is no larger than `n`. -/
def Small (n : Nat) (σ τ : St) : Prop := ∀ m r, (m, r) ∈ τ.memo → (m, r) ∈ σ.memo ∨ sizeOf m ≤ n

theorem Small.trans {n m k : Nat} {a b c : St} (h : Small n a b) (h' : Small m b c) (hn : n ≤ k) (hm : m ≤ k) : Small k a c := fun l r hl =>
  (h' l r hl).elim (fun hl => (h l r hl).imp id fun h => Nat.le_trans h hn) fun h => .inr (Nat.le_trans h hm)

end ConLecheX86.Level.Nf
