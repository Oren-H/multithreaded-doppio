import ConLecheX86.Level.Flat
import ConLecheX86.M1.LinkHC

namespace ConLecheX86.F2.Prove.Lvl.Flat
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Flat

/-- The first place of a handle: the high six bits of the product. -/
def start (h : Nat) : Nat := h * 11400714819323198485 % 2 ^ 64 / 2 ^ 58

theorem start_lt (h : Nat) : start h < 64 := by unfold start; omega

/-- The `j`-th place at which a handle is looked up. -/
def place (h j : Nat) : Nat := (start h + j) % 64

theorem place_lt (h j : Nat) : place h j < 64 := Nat.mod_lt _ (by decide)

/-- The places not taken. -/
def free (g : BitVec 64) : List Nat := (List.range 64).filter fun i => !g.getLsbD i

theorem mem_free {g : BitVec 64} {i : Nat} : i ∈ free g ↔ i < 64 ∧ g.getLsbD i = false := by
  simp [free]

theorem free_nodup (g : BitVec 64) : (free g).Nodup := List.nodup_range.filter _

/-- One place more taken. -/
theorem free_or {g : BitVec 64} {i : Nat} (hi : i < 64) (hg : g.getLsbD i = false) : (free (g ||| 1#64 <<< i)).length + 1 = (free g).length := by
  have e : free (g ||| 1#64 <<< i) = (free g).erase i := by
    rw [(free_nodup g).erase_eq_filter]
    unfold free
    rw [List.filter_filter]
    refine List.filter_congr fun j hj => ?_
    have hj' : j < 64 := by simpa using hj
    by_cases hji : j = i
    · subst hji; simp [hj']
    · have : (1#64 <<< i).getLsbD j = false := by
        rw [BitVec.getLsbD_shiftLeft]
        by_cases h1 : j < i
        · simp [h1]
        · have : j - i ≠ 0 := by omega
          simp [BitVec.getLsbD_one, this]
      simp [this, hji]
  have hm : i ∈ free g := mem_free.2 ⟨hi, hg⟩
  rw [e, List.length_erase_of_mem hm]
  have := List.length_pos_of_mem hm
  omega

theorem bit_or (g : BitVec 64) {i j : Nat} (hi : i < 64) (hj : j < 64) : (g ||| 1#64 <<< i).getLsbD j = (g.getLsbD j || decide (j = i)) := by
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases hji : j = i
  · subst hji; simp [hj]
  · by_cases h1 : j < i
    · simp [h1, hji]
    · have : j - i ≠ 0 := by omega
      simp [BitVec.getLsbD_one, this, hji]

/-- A word with no place free is all ones, and only that. -/
theorem free_nil {g : BitVec 64} : free g = [] ↔ g = BitVec.allOnes 64 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i ∉ free g := by rw [h]; exact List.not_mem_nil
    rw [mem_free] at this
    rw [BitVec.getLsbD_allOnes]
    cases hb : g.getLsbD i
    · exact absurd ⟨hi, hb⟩ this
    · simp [hi]
  · rintro rfl
    refine List.eq_nil_iff_forall_not_mem.2 fun i hi => ?_
    have := mem_free.1 hi
    rw [BitVec.getLsbD_allOnes] at this
    simp [this.1] at this

/-- **The table of the parameters met.** -/
structure TabOK (st : Store) (T : List (BitVec 32)) (g : BitVec 64) (P : List Name) : Prop where
  len : T.length = 64
  dec : ∀ i < 64, g.getLsbD i = true → ∃ x ∈ P, st.decodeL (T.getD i 0#32).toNat = some (.param x)
  has : ∀ x ∈ P, ∃ h d, d < 64 ∧ st.decodeL h = some (.param x) ∧ g.getLsbD (place h d) = true ∧ (T.getD (place h d) 0#32).toNat = h ∧
    ∀ j < d, g.getLsbD (place h j) = true
  inj : ∀ i < 64, ∀ j < 64, g.getLsbD i = true → g.getLsbD j = true → T.getD i 0#32 = T.getD j 0#32 → i = j
  cnt : (free g).length + P.length = 64
  room : P.length ≤ 63

theorem TabOK.empty (st : Store) {T : List (BitVec 32)} (hT : T.length = 64) : TabOK st T 0#64 [] where
  len := hT
  dec i _ h := by simp at h
  has x h := by cases h
  inj i _ j _ h := by simp at h
  cnt := by decide
  room := Nat.zero_le _

/-- The look-up of `h` has come to its place `d`: everything before is taken by others. -/
def Seek (T : List (BitVec 32)) (g : BitVec 64) (h d : Nat) : Prop :=
  ∀ j < d, g.getLsbD (place h j) = true ∧ (T.getD (place h j) 0#32).toNat ≠ h

/-- It ends within the table. -/
theorem TabOK.seek_lt {st : Store} {T : List (BitVec 32)} {g : BitVec 64} {P : List Name} (hT : TabOK st T g P) {h d : Nat} (hs : Seek T g h d) (hd : d ≤ 64) : d < 64 := by
  refine Nat.lt_of_le_of_ne hd fun e => ?_
  subst e
  have hn : free g = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun i hi => ?_
    obtain ⟨hi, hg⟩ := mem_free.1 hi
    have := (hs ((i + 64 - start h) % 64) (Nat.mod_lt _ (by decide))).1
    have e : place h ((i + 64 - start h) % 64) = i := by have := start_lt h; unfold place; omega
    rw [e, hg] at this
    exact absurd this (by decide)
  have := hT.cnt
  have := hT.room
  rw [hn] at *
  simp at *
  omega

/-- The handle stands at the place reached: its parameter was met. -/
theorem TabOK.found {st : Store} {T : List (BitVec 32)} {g : BitVec 64} {P : List Name} (hT : TabOK st T g P) {h i : Nat} {x : Name} (hi : i < 64)
    (hd : st.decodeL h = some (.param x)) (hg : g.getLsbD i = true) (he : (T.getD i 0#32).toNat = h) : x ∈ P := by
  obtain ⟨y, hy, e⟩ := hT.dec i hi hg
  rw [he, hd] at e
  cases e; exact hy

/-- The place reached is free: its parameter is new. -/
theorem TabOK.not_mem {st : Store} (hwf : st.WF) {T : List (BitVec 32)} {g : BitVec 64} {P : List Name} (hT : TabOK st T g P) {h d : Nat} {x : Name}
    (hs : Seek T g h d) (hd : st.decodeL h = some (.param x)) (hg : g.getLsbD (place h d) = false) : x ∉ P := by
  intro hx
  obtain ⟨h', d', -, hd', hg', he, hb⟩ := hT.has x hx
  have : h' = h := decodeL_inj hwf hd' hd
  subst this
  rcases Nat.lt_trichotomy d d' with hlt | rfl | hlt
  · rw [hb d hlt] at hg; cases hg
  · rw [hg'] at hg; cases hg
  · exact (hs d' hlt).2 he

theorem getD_set_ne {α : Type} {l : List α} {i j : Nat} {v d : α} (h : i ≠ j) : (l.set i v).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne h, ← List.getD_eq_getElem?_getD]

theorem getD_set_self {α : Type} {l : List α} {i : Nat} {v d : α} (h : i < l.length) : (l.set i v).getD i d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h]; rfl

/-- **A new parameter's place is taken.** -/
theorem TabOK.add {st : Store} (hwf : st.WF) {T : List (BitVec 32)} {g : BitVec 64} {P : List Name} (hT : TabOK st T g P) {h d : Nat} {w : BitVec 32} {x : Name}
    (hdl : d < 64) (hs : Seek T g h d) (hd : st.decodeL h = some (.param x)) (hw : w.toNat = h) (hg : g.getLsbD (place h d) = false) (hP : P.length < 63) :
    TabOK st (T.set (place h d) w) (g ||| 1#64 <<< place h d) (x :: P) := by
  have hi := place_lt h d
  have hl := hT.len
  have hne : ∀ j < 64, g.getLsbD j = true → place h d ≠ j := fun j _ hj e => by rw [← e, hg] at hj; cases hj
  have hmono : ∀ j < 64, g.getLsbD j = true → (g ||| 1#64 <<< place h d).getLsbD j = true := fun j hj h1 => by rw [bit_or g hi hj, h1]; rfl
  have hold : ∀ j < 64, g.getLsbD j = true → (T.set (place h d) w).getD j 0#32 = T.getD j 0#32 := fun j hj h1 => getD_set_ne (hne j hj h1)
  have hnew : (T.set (place h d) w).getD (place h d) 0#32 = w := getD_set_self (by omega)
  have hcase : ∀ j < 64, (g ||| 1#64 <<< place h d).getLsbD j = true → g.getLsbD j = true ∨ j = place h d := fun j hj h1 => by
    rw [bit_or g hi hj] at h1; simpa using h1
  have hx := hT.not_mem hwf hs hd hg
  have hfresh : ∀ j < 64, g.getLsbD j = true → T.getD j 0#32 ≠ w := fun j hj h1 e => by
    refine hx (hT.found hj hd h1 ?_); rw [e, hw]
  refine ⟨by rw [List.length_set]; exact hl, fun j hj h1 => ?_, fun y hy => ?_, fun j hj k hk h1 h2 he => ?_, ?_, by simp only [List.length_cons]; omega⟩
  · rcases hcase j hj h1 with h1 | rfl
    · obtain ⟨y, hy, e⟩ := hT.dec j hj h1
      exact ⟨y, List.mem_cons_of_mem _ hy, by rw [hold j hj h1]; exact e⟩
    · exact ⟨x, List.mem_cons_self, by rw [hnew, hw]; exact hd⟩
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨h, d, hdl, hd, by rw [bit_or g hi hi]; simp, by rw [hnew, hw], fun j hj => hmono _ (place_lt _ _) (hs j hj).1⟩
    · obtain ⟨h', d', hd', e1, e2, e3, e4⟩ := hT.has y hy
      exact ⟨h', d', hd', e1, hmono _ (place_lt _ _) e2, by rw [hold _ (place_lt _ _) e2]; exact e3, fun j hj => hmono _ (place_lt _ _) (e4 j hj)⟩
  · rcases hcase j hj h1 with h1 | e1 <;> rcases hcase k hk h2 with h2 | e2
    · rw [hold j hj h1, hold k hk h2] at he; exact hT.inj j hj k hk h1 h2 he
    · rw [hold j hj h1, e2, hnew] at he; exact absurd he (hfresh j hj h1)
    · rw [hold k hk h2, e1, hnew] at he; exact absurd he.symm (hfresh k hk h2)
    · rw [e1, e2]
  · have := free_or hi hg
    have := hT.cnt
    simp only [List.length_cons]; omega

/-- **The word is all ones exactly at the 64th parameter.** -/
theorem TabOK.full {st : Store} {T : List (BitVec 32)} {g : BitVec 64} {P : List Name} (hT : TabOK st T g P) {i : Nat} (hi : i < 64) (hg : g.getLsbD i = false) :
    g ||| 1#64 <<< i = BitVec.allOnes 64 ↔ 63 ≤ P.length := by
  rw [← free_nil, ← List.length_eq_zero_iff]
  have := free_or hi hg
  have := hT.cnt
  omega

/-! ## The sets by offset -/

/-- **The sets of a side.** -/
structure EOK (st : Store) (T : List (BitVec 32)) (g : BitVec 64) (N : List (Option Name × Nat)) (P : List Name) (E : List (BitVec 64)) : Prop where
  len : E.length = 8
  sub : ∀ x s, (some x, s) ∈ N → x ∈ P
  low : Low N
  bit : ∀ k < 8, ∀ i < 64, (E.getD k 0#64).getLsbD i = true ↔ g.getLsbD i = true ∧ ∃ x, st.decodeL (T.getD i 0#32).toNat = some (.param x) ∧ (some x, k) ∈ N

theorem EOK.empty (st : Store) (T : List (BitVec 32)) (g : BitVec 64) (P : List Name) : EOK st T g [] P (List.replicate 8 0#64) where
  len := rfl
  sub _ _ h := by cases h
  low _ _ h := by cases h
  bit k hk i hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [hk]

/-- A leaf that is zero notes no parameter. -/
theorem EOK.zero {st : Store} {T : List (BitVec 32)} {g : BitVec 64} {N : List (Option Name × Nat)} {P : List Name} {E : List (BitVec 64)} (h : EOK st T g N P E) (s : Nat) :
    EOK st T g ((none, s) :: N) P E where
  len := h.len
  sub x s' hm := h.sub x s' (by simpa using hm)
  low x s' hm := h.low x s' (by simpa using hm)
  bit k hk i hi := by rw [h.bit k hk i hi]; simp

/-- The table has grown. -/
theorem EOK.add {st : Store} {T : List (BitVec 32)} {g : BitVec 64} {N : List (Option Name × Nat)} {P : List Name} {E : List (BitVec 64)} (h : EOK st T g N P E)
    (hl : T.length = 64) {i : Nat} {w : BitVec 32} {x : Name} (hi : i < 64) (hg : g.getLsbD i = false) (hw : st.decodeL w.toNat = some (.param x)) (hx : x ∉ P) :
    EOK st (T.set i w) (g ||| 1#64 <<< i) N (x :: P) E where
  len := h.len
  sub y s hm := List.mem_cons_of_mem _ (h.sub y s hm)
  low := h.low
  bit k hk j hj := by
    rw [h.bit k hk j hj, bit_or g hi hj]
    by_cases hji : j = i
    · subst hji
      rw [getD_set_self (by omega), hw]
      constructor
      · rintro ⟨h1, -⟩; rw [hg] at h1; cases h1
      · rintro ⟨-, y, h1, h2⟩; cases h1; exact absurd (h.sub _ _ h2) hx
    · rw [getD_set_ne (fun e => hji e.symm)]; simp [hji]

/-- **A parameter met with offset `s`**: its bit into word `s`. -/
theorem EOK.note {st : Store} (hwf : st.WF) {T : List (BitVec 32)} {g : BitVec 64} {N : List (Option Name × Nat)} {P : List Name} {E : List (BitVec 64)} (h : EOK st T g N P E)
    (hT : TabOK st T g P) {i s : Nat} {x : Name} (hi : i < 64) (hs : s < 8) (hg : g.getLsbD i = true) (hw : st.decodeL (T.getD i 0#32).toNat = some (.param x)) (hx : x ∈ P) :
    EOK st T g ((some x, s) :: N) P (E.set s (E.getD s 0#64 ||| 1#64 <<< i)) where
  len := by rw [List.length_set]; exact h.len
  sub y s' hm := by
    rcases List.mem_cons.1 hm with e | e
    · cases e; exact hx
    · exact h.sub y s' e
  low y s' hm := by
    rcases List.mem_cons.1 hm with e | e
    · cases e; exact hs
    · exact h.low y s' e
  bit k hk j hj := by
    have hl := h.len
    by_cases hks : s = k
    · subst hks
      rw [getD_set_self (by omega), bit_or _ hi hj, Bool.or_eq_true, h.bit s hk j hj, decide_eq_true_iff]
      constructor
      · rintro (⟨h1, y, h2, h3⟩ | rfl)
        · exact ⟨h1, y, h2, List.mem_cons_of_mem _ h3⟩
        · exact ⟨hg, x, hw, List.mem_cons_self⟩
      · rintro ⟨h1, y, h2, h3⟩
        rcases List.mem_cons.1 h3 with e | e
        · cases e
          have := decodeL_inj hwf h2 hw
          exact .inr (hT.inj j hj i hi h1 hg (BitVec.eq_of_toNat_eq this))
        · exact .inl ⟨h1, y, h2, e⟩
    · rw [getD_set_ne hks, h.bit k hk j hj]
      constructor
      · rintro ⟨h1, y, h2, h3⟩; exact ⟨h1, y, h2, List.mem_cons_of_mem _ h3⟩
      · rintro ⟨h1, y, h2, h3⟩
        rcases List.mem_cons.1 h3 with e | e
        · cases e; exact absurd rfl hks
        · exact ⟨h1, y, h2, e⟩

/-! ## The largest offset -/

/-- `c` is the largest offset noted, 0 where nothing is. -/
def COK (c : Nat) (N : List (Option Name × Nat)) : Prop := (∀ p ∈ N, p.2 ≤ c) ∧ (c = 0 ∨ ∃ p ∈ N, p.2 = c)

theorem COK.empty : COK 0 [] := ⟨fun _ h => (by cases h), .inl rfl⟩

theorem COK.note {c : Nat} {N : List (Option Name × Nat)} (h : COK c N) (o : Option Name) (s : Nat) : COK (max c s) ((o, s) :: N) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact Nat.le_max_right _ _
    · exact Nat.le_trans (h.1 p hp) (Nat.le_max_left _ _)
  · by_cases hle : c ≤ s
    · exact .inr ⟨_, List.mem_cons_self, by simp only; omega⟩
    · rcases h.2 with h0 | ⟨p, hp, e⟩
      · omega
      · exact .inr ⟨p, List.mem_cons_of_mem _ hp, by omega⟩

theorem COK.constLe {a b : Nat} {L R : List (Option Name × Nat)} (hL : COK a L) (hR : COK b R) (hne : R ≠ []) : ConstLe L R ↔ a ≤ b := by
  constructor
  · intro h
    rcases hL.2 with h0 | ⟨p, hp, e⟩
    · omega
    · obtain ⟨q, hq, hle⟩ := h p hp
      have := hR.1 q hq; omega
  · intro hab p hp
    have h1 := hL.1 p hp
    rcases hR.2 with h0 | ⟨q, hq, e⟩
    · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hne
      exact ⟨q, hq, by omega⟩
    · exact ⟨q, hq, by omega⟩

/-! ## The end's loop -/

/-- The words `m - c, .., m - 1` or-ed. -/
def wor (E : List (BitVec 64)) (m : Nat) : Nat → BitVec 64
  | 0 => 0#64
  | c + 1 => wor E m c ||| E.getD (m - (c + 1)) 0#64

theorem wor_bit (E : List (BitVec 64)) (m i : Nat) : ∀ {c : Nat}, c ≤ m → ((wor E m c).getLsbD i = true ↔ ∃ k, m - c ≤ k ∧ k < m ∧ (E.getD k 0#64).getLsbD i = true)
  | 0, _ => by simp only [wor]; constructor
               · intro h; simp at h
               · rintro ⟨k, h1, h2, -⟩; omega
  | c + 1, hc => by
    rw [wor, BitVec.getLsbD_or, Bool.or_eq_true, wor_bit E m i (by omega)]
    constructor
    · rintro (⟨k, h1, h2, h3⟩ | h)
      · exact ⟨k, by omega, h2, h3⟩
      · exact ⟨_, Nat.le_refl _, by omega, h⟩
    · rintro ⟨k, h1, h2, h3⟩
      by_cases hk : k = m - (c + 1)
      · subst hk; exact .inr h3
      · exact .inl ⟨k, by omega, h2, h3⟩

/-- What of the first sets is not in the second, all rounds or-ed. -/
def dif (A B : List (BitVec 64)) (m : Nat) : Nat → BitVec 64
  | 0 => 0#64
  | c + 1 => dif A B m c ||| (wor A m (c + 1) &&& ~~~ wor B m (c + 1))

theorem dif_bit (A B : List (BitVec 64)) (m : Nat) {i : Nat} (hi : i < 64) : ∀ {c : Nat}, ((dif A B m c).getLsbD i = false ↔
    ∀ c' < c, (wor A m (c' + 1)).getLsbD i = true → (wor B m (c' + 1)).getLsbD i = true)
  | 0 => by simp [dif]
  | c + 1 => by
    rw [dif, BitVec.getLsbD_or, Bool.or_eq_false_iff, dif_bit A B m hi, BitVec.getLsbD_and, BitVec.getLsbD_not]
    constructor
    · rintro ⟨h1, h2⟩ c' hc' h3
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | rfl
      · exact h1 c' h h3
      · rw [h3] at h2; simpa [hi] using h2
    · intro h
      refine ⟨fun c' hc' => h c' (by omega), ?_⟩
      have := h c (by omega)
      cases h1 : (wor A m (c + 1)).getLsbD i
      · rfl
      · rw [this h1]; simp

/-- **`dif = 0` is `ParamLe`**, from a round above which nothing was met. -/
theorem dif_zero {st : Store} {T : List (BitVec 32)} {g : BitVec 64} {L R : List (Option Name × Nat)} {P : List Name} {A B : List (BitVec 64)} {m : Nat}
    (hT : TabOK st T g P) (hA : EOK st T g L P A) (hB : EOK st T g R P B) (hm : m ≤ 8) (hL : ∀ x s, (some x, s) ∈ L → s < m) (hR : ∀ x s, (some x, s) ∈ R → s < m) :
    dif A B m m = 0#64 ↔ ParamLe L R := by
  have key : ∀ (N : List (Option Name × Nat)) (E : List (BitVec 64)), EOK st T g N P E → (∀ x s, (some x, s) ∈ N → s < m) → ∀ c < m, ∀ i < 64,
      ((wor E m (c + 1)).getLsbD i = true ↔ g.getLsbD i = true ∧ ∃ x, st.decodeL (T.getD i 0#32).toNat = some (.param x) ∧ Has N x (m - (c + 1))) := by
    intro N E hE hN c hc i hi
    rw [wor_bit E m i (by omega)]
    constructor
    · rintro ⟨k, h1, h2, h3⟩
      obtain ⟨h4, x, h5, h6⟩ := (hE.bit k (by omega) i hi).1 h3
      exact ⟨h4, x, h5, k, h6, h1⟩
    · rintro ⟨h4, x, h5, k, h6, h1⟩
      exact ⟨k, h1, hN x k h6, (hE.bit k (Nat.lt_of_lt_of_le (hN x k h6) hm) i hi).2 ⟨h4, x, h5, h6⟩⟩
  have hz : dif A B m m = 0#64 ↔ ∀ i < 64, (dif A B m m).getLsbD i = false := by
    constructor
    · intro h i _; rw [h]; simp
    · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [h i hi]; simp
  rw [hz]
  constructor
  · intro h x k hk
    have hkm : k < m := by obtain ⟨s, hs, hle⟩ := hk; exact Nat.lt_of_le_of_lt hle (hL x s hs)
    obtain ⟨s, hs, -⟩ := id hk
    obtain ⟨h', d, -, hd, hg, he, -⟩ := hT.has x (hA.sub x s hs)
    have hi := place_lt h' d
    have h1 := (dif_bit A B m hi).1 (h _ hi) (m - (k + 1)) (by omega)
    rw [key L A hA hL _ (by omega) _ hi, key R B hB hR _ (by omega) _ hi] at h1
    rw [show m - (m - (k + 1) + 1) = k by omega, he] at h1
    obtain ⟨-, y, h2, h3⟩ := h1 ⟨hg, x, hd, hk⟩
    rw [hd] at h2; cases h2; exact h3
  · intro h i hi
    rw [dif_bit A B m hi]
    intro c hc h1
    rw [key L A hA hL _ hc _ hi] at h1
    rw [key R B hB hR _ hc _ hi]
    obtain ⟨h2, x, h3, h4⟩ := h1
    exact ⟨h2, x, h3, h x _ h4⟩

end ConLecheX86.F2.Prove.Lvl.Flat
