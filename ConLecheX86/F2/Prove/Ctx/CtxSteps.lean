import ConLecheX86.F2.Prove.Ctx.CtxRel
import ConLecheX86.M1.LinkHC
import ConLecheX86.M3a.OpenH

open ConLeche ConLecheX86.Model

namespace ConLecheX86.F2.Prove.Ctx

/-! ## The links -/

/-- `ty` says which type stands at a place, `F` its second word, `G` its third: the least place of the type; there the last one, at every other place the one before. -/
structure Links (ty : Nat → Option Handle) (F G : Nat → Nat) : Prop where
  first : ∀ p T, ty p = some T → F p ≤ p ∧ ty (F p) = some T ∧ ∀ q, q < F p → ty q ≠ some T
  last : ∀ p T, ty p = some T → F p = p → p ≤ G p ∧ ty (G p) = some T ∧ ∀ q, G p < q → ty q ≠ some T
  prev : ∀ p T, ty p = some T → F p ≠ p → G p < p ∧ ty (G p) = some T ∧ ∀ q, G p < q → q < p → ty q ≠ some T

/-- The types below the place `n`. -/
def below (n : Nat) (ty : Nat → Option Handle) (p : Nat) : Option Handle := if p < n then ty p else none

/-- One value changed. -/
def upd {α : Type} (F : Nat → α) (i : Nat) (x : α) (p : Nat) : α := if p = i then x else F p

theorem upd_self {α : Type} (F : Nat → α) (i : Nat) (x : α) : upd F i x i = x := by unfold upd; simp
theorem upd_ne {α : Type} (F : Nat → α) {i p : Nat} (x : α) (h : p ≠ i) : upd F i x p = F p := by unfold upd; simp [h]

theorem below_some {n p : Nat} {ty : Nat → Option Handle} {T : Handle} : below n ty p = some T ↔ p < n ∧ ty p = some T := by
  unfold below; by_cases h : p < n <;> simp [h]

namespace Links

variable {ty ty' : Nat → Option Handle} {F G F' G' : Nat → Nat} {n p q f : Nat} {T T' : Handle}

/-- Only the words at places with a type are read. -/
theorem congr (h : Links ty F G) (ht : ∀ q, ty' q = ty q) (hF : ∀ q T, ty q = some T → F' q = F q) (hG : ∀ q T, ty q = some T → G' q = G q) : Links ty' F' G' where
  first := fun p T hp => by simp only [ht] at hp ⊢; rw [hF p T hp]; exact h.first p T hp
  last := fun p T hp e => by simp only [ht] at hp ⊢; rw [hF p T hp] at e; rw [hG p T hp]; exact h.last p T hp e
  prev := fun p T hp e => by simp only [ht] at hp ⊢; rw [hF p T hp] at e; rw [hG p T hp]; exact h.prev p T hp e

/-- The same, where the words are known up to the last place. -/
theorem congr' (h : Links ty F G) (ht : ∀ q, ty' q = ty q) (hF : ∀ q, ty q ≠ none → F' q = F q) (hG : ∀ q, ty q ≠ none → G' q = G q) : Links ty' F' G' :=
  h.congr ht (fun q T e => hF q (by rw [e]; simp)) (fun q T e => hG q (by rw [e]; simp))

/-- The least place of a type is one. -/
theorem least (h : Links ty F G) (hp : ty p = some T) (hq : ty q = some T) : F p = F q := by
  obtain ⟨-, h2, h3⟩ := h.first p T hp
  obtain ⟨-, k2, k3⟩ := h.first q T hq
  rcases Nat.lt_trichotomy (F p) (F q) with hl | he | hl
  · exact absurd h2 (k3 _ hl)
  · exact he
  · exact absurd k2 (h3 _ hl)

/-- The least place is its own first. -/
theorem idem (h : Links ty F G) (hp : ty p = some T) : F (F p) = F p := by
  obtain ⟨-, h2, -⟩ := h.first p T hp
  exact (h.least h2 hp)

/-- **The last place taken off**, where it is its own first: its type stands nowhere else. -/
theorem pop_own (h : Links ty F G) (hn : ∀ q, p < q → ty q = none) (hp : F p = p) : Links (below p ty) F G where
  first := fun q T hq => by
    obtain ⟨hqp, hq⟩ := below_some.mp hq
    obtain ⟨h1, h2, h3⟩ := h.first q T hq
    exact ⟨h1, below_some.mpr ⟨by omega, h2⟩, fun r hr hc => h3 r hr (below_some.mp hc).2⟩
  last := fun q T hq hf => by
    obtain ⟨hqp, hq⟩ := below_some.mp hq
    obtain ⟨h1, h2, h3⟩ := h.last q T hq hf
    refine ⟨h1, below_some.mpr ⟨?_, h2⟩, fun r hr hc => h3 r hr (below_some.mp hc).2⟩
    rcases Nat.lt_trichotomy (G q) p with hl | he | hl
    · exact hl
    · rw [he] at h2
      have := h.least h2 hq
      omega
    · rw [hn _ hl] at h2; exact absurd h2 (by simp)
  prev := fun q T hq hf => by
    obtain ⟨hqp, hq⟩ := below_some.mp hq
    obtain ⟨h1, h2, h3⟩ := h.prev q T hq hf
    exact ⟨h1, below_some.mpr ⟨by omega, h2⟩, fun r hr hr' hc => h3 r hr hr' (below_some.mp hc).2⟩

/-- **The last place taken off**, where its type stands below too: the type's least place says now the one before it. -/
theorem pop_link (h : Links ty F G) (hn : ∀ q, p < q → ty q = none) (ht : ty p = some T) (hp : F p ≠ p) : Links (below p ty) F (upd G (F p) (G p)) := by
  obtain ⟨f1, f2, f3⟩ := h.first p T ht
  obtain ⟨g1, g2, g3⟩ := h.prev p T ht hp
  refine ⟨fun q T' hq => ?_, fun q T' hq hf => ?_, fun q T' hq hf => ?_⟩
  · obtain ⟨hqp, hq⟩ := below_some.mp hq
    obtain ⟨h1, h2, h3⟩ := h.first q T' hq
    exact ⟨h1, below_some.mpr ⟨by omega, h2⟩, fun r hr hc => h3 r hr (below_some.mp hc).2⟩
  · obtain ⟨hqp, hq⟩ := below_some.mp hq
    by_cases e : q = F p
    · subst e
      rw [f2] at hq
      cases hq
      rw [upd_self]
      refine ⟨?_, below_some.mpr ⟨g1, g2⟩, fun r hr hc => ?_⟩
      · rcases Nat.lt_or_ge (G p) (F p) with hl | hl
        · exact absurd g2 (f3 _ hl)
        · exact hl
      · obtain ⟨hrp, hc⟩ := below_some.mp hc
        exact g3 r hr hrp hc
    · rw [upd_ne _ _ e]
      obtain ⟨h1, h2, h3⟩ := h.last q T' hq hf
      refine ⟨h1, below_some.mpr ⟨?_, h2⟩, fun r hr hc => h3 r hr (below_some.mp hc).2⟩
      rcases Nat.lt_trichotomy (G q) p with hl | he | hl
      · exact hl
      · rw [he] at h2
        have := h.least h2 hq
        omega
      · rw [hn _ hl] at h2; exact absurd h2 (by simp)
  · obtain ⟨hqp, hq⟩ := below_some.mp hq
    have e : q ≠ F p := by rintro rfl; exact hf (h.idem ht)
    rw [upd_ne _ _ e]
    obtain ⟨h1, h2, h3⟩ := h.prev q T' hq hf
    exact ⟨h1, below_some.mpr ⟨by omega, h2⟩, fun r hr hr' hc => h3 r hr hr' (below_some.mp hc).2⟩

/-- **A new place of a new type.** -/
theorem push_own (h : Links ty F G) (hn : ∀ q, p ≤ q → ty q = none) (hT : ∀ q, ty q ≠ some T) : Links (upd ty p (some T)) (upd F p p) (upd G p p) := by
  have hold : ∀ {q T'}, ty q = some T' → q < p := fun {q T'} hq => by
    rcases Nat.lt_or_ge q p with hl | hl
    · exact hl
    · rw [hn q hl] at hq; exact absurd hq (by simp)
  refine ⟨fun q T' hq => ?_, fun q T' hq hf => ?_, fun q T' hq hf => ?_⟩
  · by_cases e : q = p
    · subst e
      rw [upd_self] at hq; cases hq
      rw [upd_self]
      exact ⟨Nat.le_refl _, upd_self _ _ _, fun r hr => by rw [upd_ne _ _ (by omega)]; exact hT r⟩
    · rw [upd_ne _ _ e] at hq
      rw [upd_ne F _ e]
      have hqp := hold hq
      obtain ⟨h1, h2, h3⟩ := h.first q T' hq
      exact ⟨h1, by rw [upd_ne _ _ (by omega)]; exact h2, fun r hr => by rw [upd_ne _ _ (by omega)]; exact h3 r hr⟩
  · by_cases e : q = p
    · subst e
      rw [upd_self] at hq; cases hq
      rw [upd_self]
      exact ⟨Nat.le_refl _, upd_self _ _ _, fun r hr => by rw [upd_ne _ _ (by omega)]; exact hT r⟩
    · rw [upd_ne _ _ e] at hq hf
      rw [upd_ne G _ e]
      obtain ⟨h1, h2, h3⟩ := h.last q T' hq hf
      have hgp := hold h2
      refine ⟨h1, by rw [upd_ne _ _ (by omega)]; exact h2, fun r hr hc => ?_⟩
      by_cases er : r = p
      · subst er
        rw [upd_self] at hc; cases hc
        exact hT q hq
      · rw [upd_ne _ _ er] at hc; exact h3 r hr hc
  · by_cases e : q = p
    · subst e; exact absurd (upd_self F _ _) hf
    · rw [upd_ne _ _ e] at hq hf
      rw [upd_ne G _ e]
      have hqp := hold hq
      obtain ⟨h1, h2, h3⟩ := h.prev q T' hq hf
      exact ⟨h1, by rw [upd_ne _ _ (by omega)]; exact h2, fun r hr hr' => by rw [upd_ne _ _ (by omega)]; exact h3 r hr hr'⟩

/-- **A new place of a type that stands**: `f` its least place. -/
theorem push_link (h : Links ty F G) (hn : ∀ q, p ≤ q → ty q = none) (hf : ty f = some T) (hff : F f = f) :
    Links (upd ty p (some T)) (upd F p f) (upd (upd G f p) p (G f)) := by
  have hold : ∀ {q T'}, ty q = some T' → q < p := fun {q T'} hq => by
    rcases Nat.lt_or_ge q p with hl | hl
    · exact hl
    · rw [hn q hl] at hq; exact absurd hq (by simp)
  have hfp := hold hf
  obtain ⟨-, -, f3⟩ := h.first f T hf
  rw [hff] at f3
  obtain ⟨g1, g2, g3⟩ := h.last f T hf hff
  have hgp := hold g2
  refine ⟨fun q T' hq => ?_, fun q T' hq hfq => ?_, fun q T' hq hfq => ?_⟩
  · by_cases e : q = p
    · subst e
      rw [upd_self] at hq; cases hq
      rw [upd_self]
      exact ⟨Nat.le_of_lt hfp, by rw [upd_ne _ _ (by omega)]; exact hf, fun r hr => by rw [upd_ne _ _ (by omega)]; exact f3 r hr⟩
    · rw [upd_ne _ _ e] at hq
      rw [upd_ne F _ e]
      have hqp := hold hq
      obtain ⟨h1, h2, h3⟩ := h.first q T' hq
      exact ⟨h1, by rw [upd_ne _ _ (by omega)]; exact h2, fun r hr => by rw [upd_ne _ _ (by omega)]; exact h3 r hr⟩
  · by_cases e : q = p
    · subst e; rw [upd_self] at hfq; omega
    · rw [upd_ne _ _ e] at hq hfq
      rw [upd_ne _ _ e]
      have hqp := hold hq
      by_cases eq : q = f
      · subst eq
        rw [hf] at hq; cases hq
        rw [upd_self]
        exact ⟨Nat.le_of_lt hqp, upd_self _ _ _, fun r hr => by rw [upd_ne _ _ (by omega), hn r (by omega)]; simp⟩
      · rw [upd_ne _ _ eq]
        obtain ⟨h1, h2, h3⟩ := h.last q T' hq hfq
        have := hold h2
        refine ⟨h1, by rw [upd_ne _ _ (by omega)]; exact h2, fun r hr hc => ?_⟩
        by_cases er : r = p
        · subst er
          rw [upd_self] at hc; cases hc
          have := h.least hq hf
          omega
        · rw [upd_ne _ _ er] at hc; exact h3 r hr hc
  · by_cases e : q = p
    · subst e
      rw [upd_self] at hq; cases hq
      rw [upd_self]
      refine ⟨hgp, by rw [upd_ne _ _ (by omega)]; exact g2, fun r hr hr' => by rw [upd_ne _ _ (by omega)]; exact g3 r hr⟩
    · rw [upd_ne _ _ e] at hq hfq
      rw [upd_ne _ _ e]
      have eq : q ≠ f := by rintro rfl; exact hfq hff
      rw [upd_ne _ _ eq]
      have hqp := hold hq
      obtain ⟨h1, h2, h3⟩ := h.prev q T' hq hfq
      exact ⟨h1, by rw [upd_ne _ _ (by omega)]; exact h2, fun r hr hr' => by rw [upd_ne _ _ (by omega)]; exact h3 r hr hr'⟩

end Links

/-! ## The words -/

section Words

variable {ws : List (BitVec 32)} {p q k j : Nat} {x : BitVec 32}

theorem cwd_set (hp : 4 * p + k < ws.length) (hk : k < 4) (hj : j < 4) : cwd (ws.set (4 * p + k) x) q j = if q = p ∧ j = k then x.toNat else cwd ws q j := by
  unfold cwd
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : q = p ∧ j = k
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left rfl, ite_eq_left hp, ite_eq_left ⟨rfl, rfl⟩]; rfl
  · rw [ite_eq_right (by omega), ite_eq_right h, List.getD_eq_getElem?_getD]

theorem cwd_same (hp : 4 * p + k < ws.length) (hk : k < 4) : cwd (ws.set (4 * p + k) x) p k = x.toNat := by rw [cwd_set hp hk hk, ite_eq_left ⟨rfl, rfl⟩]

theorem cwd_other (hp : 4 * p + k < ws.length) (hk : k < 4) (hj : j < 4) (h : ¬ (q = p ∧ j = k)) : cwd (ws.set (4 * p + k) x) q j = cwd ws q j := by
  rw [cwd_set hp hk hj, ite_eq_right h]

end Words

/-! ## The types at the places, and how many there are -/

section Types

variable {st : Store} {l : List Handle} {p q n : Nat} {T v : Handle}

theorem tyAt_ge (h : l.length ≤ p) : tyAt st l p = none := by unfold tyAt; rw [List.getElem?_eq_none h]; rfl

theorem tyAt_lt (h : tyAt st l p = some T) : p < l.length := by
  rcases Nat.lt_or_ge p l.length with hl | hl
  · exact hl
  · rw [tyAt_ge hl] at h; exact absurd h (by simp)

theorem tyAt_get (h : l[p]? = some v) : tyAt st l p = if v = 0 then none else st.varTy v := by unfold tyAt; rw [h]; rfl

/-- The variable at a place with a type. -/
theorem tyAt_var (h : tyAt st l p = some T) : ∃ v, l[p]? = some v ∧ v ≠ 0 ∧ st.varTy v = some T := by
  unfold tyAt at h
  cases hp : l[p]? with
  | none => rw [hp] at h; exact absurd h (by simp)
  | some v =>
    rw [hp] at h
    have h' : (if v = 0 then none else st.varTy v) = some T := h
    by_cases h0 : v = 0
    · simp [h0] at h'
    · simp only [h0, if_false] at h'; exact ⟨v, rfl, h0, h'⟩

theorem tyAt_take : tyAt st (l.take n) p = below n (tyAt st l) p := by
  unfold tyAt below
  by_cases h : p < n
  · rw [List.getElem?_take_of_lt h]; simp [h]
  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega)]; simp [h]

theorem tyAt_snoc : tyAt st (l ++ [v]) p = upd (tyAt st l) l.length (if v = 0 then none else st.varTy v) p := by
  by_cases h : p = l.length
  · subst h
    rw [upd_self, tyAt_get (v := v)]
    simp
  · rw [upd_ne _ _ h]
    rcases Nat.lt_or_ge p l.length with hl | hl
    · unfold tyAt; rw [List.getElem?_append_left hl]
    · rw [tyAt_ge hl, tyAt_ge (by rw [List.length_append]; simp; omega)]

theorem tyCount_take (h : q ≤ n) : tyCount st (l.take n) q T = tyCount st l q T := by
  unfold tyCount; rw [List.take_take, Nat.min_eq_left h]

theorem tyCount_snoc (h : q ≤ l.length) : tyCount st (l ++ [v]) q T = tyCount st l q T := by
  unfold tyCount; rw [List.take_append_of_le_length h]

theorem tyCount_succ (h : q < l.length) : tyCount st l (q + 1) T = tyCount st l q T + if tyAt st l q = some T then 1 else 0 := by
  unfold tyCount
  rw [List.take_succ_eq_append_getElem h, List.countP_append]
  congr 1
  rw [tyAt_get (List.getElem?_eq_getElem h)]
  by_cases h0 : l[q] = 0
  · simp [h0]
  · by_cases h1 : st.varTy l[q] = some T <;> simp [h0, h1]

theorem tyCount_zero : tyCount st l 0 T = 0 := by unfold tyCount; simp

/-- No place of the type between: the same count. -/
theorem tyCount_none (hqn : q ≤ n) (hn : n ≤ l.length) (h : ∀ r, q ≤ r → r < n → tyAt st l r ≠ some T) : tyCount st l n T = tyCount st l q T := by
  induction n with
  | zero => rw [Nat.le_zero.mp hqn]
  | succ n ih =>
    rcases Nat.lt_or_ge q (n + 1) with hl | hl
    · rw [tyCount_succ (by omega), ih (by omega) (by omega) fun r h1 h2 => h r h1 (by omega)]
      simp [h n (by omega) (by omega)]
    · rw [Nat.le_antisymm hqn hl]

theorem tyCount_pos (hq : q < n) (hn : n ≤ l.length) (h : tyAt st l q = some T) : tyCount st l q T < tyCount st l n T := by
  induction n with
  | zero => exact absurd hq (Nat.not_lt_zero _)
  | succ n ih =>
    rw [tyCount_succ (by omega)]
    by_cases e : q = n
    · subst e; simp [h]
    · exact Nat.lt_of_lt_of_le (ih (by omega) (by omega)) (Nat.le_add_right _ _)

/-- **Behind the last place of the type** the count is one more than at it. -/
theorem tyCount_last (h : tyAt st l q = some T) (hl : ∀ r, q < r → tyAt st l r ≠ some T) : tyCount st l l.length T = tyCount st l q T + 1 := by
  have hq := tyAt_lt h
  rw [tyCount_none (q := q + 1) hq (Nat.le_refl _) fun r h1 _ => hl r h1, tyCount_succ hq]
  simp [h]

end Types

/-! ## The steps of the table -/

section Steps

variable {st : Store} {l : List Handle} {lows : List Nat} {top top' : BitVec 64} {ws ws' : List (BitVec 32)} {p d : Nat} {T v : Handle}

theorem CtxTab.links (h : CtxTab st l lows top ws) : Links (tyAt st l) (fun p => cwd ws p 1) (fun p => cwd ws p 2) := ⟨h.first, h.last, h.prev⟩

/-- A name's type. -/
theorem CtxTab.ty (h : CtxTab st l lows top ws) (hp : l[p]? = some v) (h0 : v ≠ 0) :
    ∃ T, tyAt st l p = some T ∧ st.viewE? v = some (.fvar (nameBase + tyCount st l p T) T) := by
  obtain ⟨T, hT⟩ := h.name p v hp h0
  refine ⟨T, ?_, hT⟩
  rw [tyAt_get hp]
  simp [h0, Store.varTy, hT]

/-- **The last place taken off, its own first.** -/
theorem CtxTab.pop_own (h : CtxTab st l lows top ws) (hl : l.length = p + 1) (hf : cwd ws p 1 = p) (ht : top'.toNat = p) :
    CtxTab st (l.take p) (lows.take p) top' ws := by
  have hget : ∀ {q w}, (l.take p)[q]? = some w → q < p ∧ l[q]? = some w := fun {q w} hq => by
    rcases Nat.lt_or_ge q p with hqp | hqp
    · rw [List.getElem?_take_of_lt hqp] at hq; exact ⟨hqp, hq⟩
    · rw [List.getElem?_eq_none (by rw [List.length_take]; omega)] at hq; exact absurd hq (by simp)
  have hL := ((h.links).pop_own (fun q hq => tyAt_ge (by omega)) hf).congr (ty' := tyAt st (l.take p)) (fun q => tyAt_take) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  exact
    { len := h.len, top := by rw [ht, List.length_take]; omega, le := by rw [List.length_take]; have := h.le; omega
      lowsLen := by rw [List.length_take, List.length_take, h.lowsLen]
      node := fun q w hq => h.node q w (hget hq).2
      name := fun q w hq h0 => by
        obtain ⟨hqp, hq⟩ := hget hq
        obtain ⟨T, hT⟩ := h.name q w hq h0
        exact ⟨T, by rw [tyCount_take (Nat.le_of_lt hqp)]; exact hT⟩
      hole := fun q hq => h.hole q (hget hq).2
      first := hL.first, last := hL.last, prev := hL.prev
      low := fun q w hq h0 => by
        obtain ⟨hqp, hq⟩ := hget hq
        rw [List.getElem?_take_of_lt hqp]; exact h.low q w hq h0
      lowLe := fun q w hq h0 => h.lowLe q w (hget hq).2 h0 }

/-- **The last place taken off, its type standing below too**: the least place of the type gets the link. -/
theorem CtxTab.pop_link (h : CtxTab st l lows top ws) (hl : l.length = p + 1) (hf : cwd ws p 1 ≠ p) (ht : top'.toNat = p) :
    CtxTab st (l.take p) (lows.take p) top' (ws.set (4 * cwd ws p 1 + 2) (ws.getD (4 * p + 2) 0#32)) := by
  obtain ⟨v, hv⟩ : ∃ v, l[p]? = some v := ⟨l[p], List.getElem?_eq_getElem (by omega)⟩
  have h0 : v ≠ 0 := by rintro rfl; exact hf (h.hole p hv)
  obtain ⟨T, hT, -⟩ := h.ty hv h0
  obtain ⟨f1, f2, -⟩ := h.first p T hT
  have hle := h.le
  have hin : 4 * cwd ws p 1 + 2 < ws.length := by rw [h.len]; omega
  have ho : ∀ q j, j < 4 → j ≠ 2 → cwd (ws.set (4 * cwd ws p 1 + 2) (ws.getD (4 * p + 2) 0#32)) q j = cwd ws q j :=
    fun q j hj h2 => cwd_other hin (by decide) hj fun hc => h2 hc.2
  have hget : ∀ {q w}, (l.take p)[q]? = some w → q < p ∧ l[q]? = some w := fun {q w} hq => by
    rcases Nat.lt_or_ge q p with hqp | hqp
    · rw [List.getElem?_take_of_lt hqp] at hq; exact ⟨hqp, hq⟩
    · rw [List.getElem?_eq_none (by rw [List.length_take]; omega)] at hq; exact absurd hq (by simp)
  have hL := ((h.links).pop_link (fun q hq => tyAt_ge (by omega)) hT hf).congr (ty' := tyAt st (l.take p))
    (F' := fun q => cwd (ws.set (4 * cwd ws p 1 + 2) (ws.getD (4 * p + 2) 0#32)) q 1) (G' := fun q => cwd (ws.set (4 * cwd ws p 1 + 2) (ws.getD (4 * p + 2) 0#32)) q 2)
    (fun q => tyAt_take) (fun q _ _ => ho q 1 (by decide) (by decide)) (fun q _ _ => by
      by_cases e : q = cwd ws p 1
      · subst e; rw [upd_self]; exact cwd_same hin (by decide)
      · rw [upd_ne _ _ e]; exact cwd_other hin (by decide) (by decide) fun hc => e hc.1)
  exact
    { len := by rw [List.length_set]; exact h.len
      top := by rw [ht, List.length_take]; omega, le := by rw [List.length_take]; omega
      lowsLen := by rw [List.length_take, List.length_take, h.lowsLen]
      node := fun q w hq => by rw [ho q 0 (by decide) (by decide)]; exact h.node q w (hget hq).2
      name := fun q w hq h0 => by
        obtain ⟨hqp, hq⟩ := hget hq
        obtain ⟨T, hT⟩ := h.name q w hq h0
        exact ⟨T, by rw [tyCount_take (Nat.le_of_lt hqp)]; exact hT⟩
      hole := fun q hq => by rw [ho q 1 (by decide) (by decide)]; exact h.hole q (hget hq).2
      first := hL.first, last := hL.last, prev := hL.prev
      low := fun q w hq h0 => by
        obtain ⟨hqp, hq⟩ := hget hq
        rw [List.getElem?_take_of_lt hqp, ho q 3 (by decide) (by decide)]; exact h.low q w hq h0
      lowLe := fun q w hq h0 => by rw [ho q 3 (by decide) (by decide)]; exact h.lowLe q w (hget hq).2 h0 }

/-- A place with a type, behind one place more, is that place or one below. -/
theorem upd_le {o : Option Handle} {q : Nat} (h : upd (tyAt st l) l.length o q ≠ none) : q ≤ l.length := by
  rcases Nat.lt_or_ge l.length q with hl | hl
  · rw [upd_ne _ _ (by omega), tyAt_ge (Nat.le_of_lt hl)] at h; exact absurd rfl h
  · exact hl

/-- What stands behind one place more. -/
theorem get_snoc {q : Nat} {w : Handle} (h : (l ++ [v])[q]? = some w) : (q < l.length ∧ l[q]? = some w) ∨ (q = l.length ∧ w = v) := by
  rcases Nat.lt_trichotomy q l.length with hl | he | hl
  · rw [List.getElem?_append_left hl] at h; exact .inl ⟨hl, h⟩
  · subst he; simp at h; exact .inr ⟨rfl, h.symm⟩
  · rw [List.getElem?_eq_none (by rw [List.length_append]; simp; omega)] at h; exact absurd h (by simp)

/-- **An empty place** behind the last one: its first two words are written. -/
theorem CtxTab.fill (h : CtxTab st l lows top ws) (hd : l.length < 65536) {a : Nat} (hlen : ws'.length = 262144) (ht : top'.toNat = l.length + 1)
    (h0 : cwd ws' l.length 0 = 0) (h1 : cwd ws' l.length 1 = l.length) (hsame : ∀ q j, q < l.length → j < 4 → cwd ws' q j = cwd ws q j) :
    CtxTab st (l ++ [0]) (lows ++ [a]) top' ws' := by
  have hL := (h.links).congr (ty' := tyAt st (l ++ [0])) (F' := fun q => cwd ws' q 1) (G' := fun q => cwd ws' q 2)
    (fun q => by
      rw [tyAt_snoc]
      by_cases e : q = l.length
      · subst e; rw [upd_self, tyAt_ge (Nat.le_refl _)]; simp
      · rw [upd_ne _ _ e]) (fun q _ hq => hsame q 1 (tyAt_lt hq) (by decide)) (fun q _ hq => hsame q 2 (tyAt_lt hq) (by decide))
  exact
    { len := hlen, top := by rw [ht, List.length_append]; rfl, le := by rw [List.length_append]; simp; omega
      lowsLen := by rw [List.length_append, List.length_append, h.lowsLen]; rfl
      node := fun q w hq => by
        rcases get_snoc hq with ⟨hl, hq⟩ | ⟨rfl, rfl⟩
        · rw [hsame q 0 hl (by decide)]; exact h.node q w hq
        · exact h0
      name := fun q w hq hw => by
        rcases get_snoc hq with ⟨hl, hq⟩ | ⟨rfl, rfl⟩
        · obtain ⟨T, hT⟩ := h.name q w hq hw
          exact ⟨T, by rw [tyCount_snoc (Nat.le_of_lt hl)]; exact hT⟩
        · exact absurd rfl hw
      hole := fun q hq => by
        rcases get_snoc hq with ⟨hl, hq⟩ | ⟨rfl, -⟩
        · rw [hsame q 1 hl (by decide)]; exact h.hole q hq
        · exact h1
      first := hL.first, last := hL.last, prev := hL.prev
      low := fun q w hq hw => by
        rcases get_snoc hq with ⟨hl, hq⟩ | ⟨rfl, rfl⟩
        · rw [List.getElem?_append_left (by rw [h.lowsLen]; exact hl), hsame q 3 hl (by decide)]; exact h.low q w hq hw
        · exact absurd rfl hw
      lowLe := fun q w hq hw => by
        rcases get_snoc hq with ⟨hl, hq⟩ | ⟨rfl, rfl⟩
        · rw [hsame q 3 hl (by decide)]; exact h.lowLe q w hq hw
        · exact absurd rfl hw }

/-- **The new variable's place**: from the links behind it. -/
theorem CtxTab.push (h : CtxTab st l lows top ws) (hd : l.length < 65536) {m : Nat} (hv : v ≠ 0)
    (hview : st.viewE? v = some (.fvar (nameBase + tyCount st l l.length T) T)) (hlen : ws'.length = 262144) (ht : top'.toNat = l.length + 1)
    (h0 : cwd ws' l.length 0 = v) (h3 : cwd ws' l.length 3 = m) (hm : m ≤ v) (hsame : ∀ q j, q < l.length → j < 4 → j ≠ 2 → cwd ws' q j = cwd ws q j)
    (hL : Links (tyAt st (l ++ [v])) (fun q => cwd ws' q 1) (fun q => cwd ws' q 2)) : CtxTab st (l ++ [v]) (lows ++ [m]) top' ws' :=
  { len := hlen, top := by rw [ht, List.length_append]; rfl, le := by rw [List.length_append]; simp; omega
    lowsLen := by rw [List.length_append, List.length_append, h.lowsLen]; rfl
    node := fun q w hq => by
      rcases get_snoc hq with ⟨hl, hq⟩ | ⟨rfl, rfl⟩
      · rw [hsame q 0 hl (by decide) (by decide)]; exact h.node q w hq
      · exact h0
    name := fun q w hq hw => by
      rcases get_snoc hq with ⟨hl, hq⟩ | ⟨rfl, rfl⟩
      · obtain ⟨T, hT⟩ := h.name q w hq hw
        exact ⟨T, by rw [tyCount_snoc (Nat.le_of_lt hl)]; exact hT⟩
      · exact ⟨T, by rw [tyCount_snoc (Nat.le_refl _)]; exact hview⟩
    hole := fun q hq => by
      rcases get_snoc hq with ⟨hl, hq⟩ | ⟨-, e⟩
      · rw [hsame q 1 hl (by decide) (by decide)]; exact h.hole q hq
      · exact absurd e.symm hv
    first := hL.first, last := hL.last, prev := hL.prev
    low := fun q w hq hw => by
      rcases get_snoc hq with ⟨hl, hq⟩ | ⟨rfl, rfl⟩
      · rw [List.getElem?_append_left (by rw [h.lowsLen]; exact hl), hsame q 3 hl (by decide) (by decide)]; exact h.low q w hq hw
      · rw [h3, ← h.lowsLen]; simp
    lowLe := fun q w hq hw => by
      rcases get_snoc hq with ⟨hl, hq⟩ | ⟨rfl, rfl⟩
      · rw [hsame q 3 hl (by decide) (by decide)]; exact h.lowLe q w hq hw
      · rw [h3]; exact hm }

theorem CtxTab.push_first (h : CtxTab st l lows top ws) (hd : l.length < 65536) {m : Nat} (hv : v ≠ 0)
    (hview : st.viewE? v = some (.fvar (nameBase + tyCount st l l.length T) T)) (hnone : ∀ q, tyAt st l q ≠ some T) (hlen : ws'.length = 262144)
    (ht : top'.toNat = l.length + 1) (h0 : cwd ws' l.length 0 = v) (h1 : cwd ws' l.length 1 = l.length) (h2 : cwd ws' l.length 2 = l.length)
    (h3 : cwd ws' l.length 3 = m) (hm : m ≤ v) (hsame : ∀ q j, q < l.length → j < 4 → cwd ws' q j = cwd ws q j) : CtxTab st (l ++ [v]) (lows ++ [m]) top' ws' := by
  refine h.push hd hv hview hlen ht h0 h3 hm (fun q j hq hj _ => hsame q j hq hj) ?_
  have hty : st.varTy v = some T := by simp [Store.varTy, hview]
  refine ((h.links).push_own (p := l.length) (fun q hq => tyAt_ge hq) hnone).congr' (fun q => ?_) (fun q hq' => ?_) (fun q hq' => ?_)
  · rw [tyAt_snoc]; simp [hv, hty]
  · have hq := upd_le hq'
    rcases Nat.lt_or_ge q l.length with hl | hl
    · rw [upd_ne _ _ (by omega)]; exact hsame q 1 hl (by decide)
    · rw [Nat.le_antisymm hq hl, upd_self]; exact h1
  · have hq := upd_le hq'
    rcases Nat.lt_or_ge q l.length with hl | hl
    · rw [upd_ne _ _ (by omega)]; exact hsame q 2 hl (by decide)
    · rw [Nat.le_antisymm hq hl, upd_self]; exact h2

theorem CtxTab.push_again (h : CtxTab st l lows top ws) (hd : l.length < 65536) {m f : Nat} (hv : v ≠ 0)
    (hview : st.viewE? v = some (.fvar (nameBase + tyCount st l l.length T) T)) (hf : tyAt st l f = some T) (hff : cwd ws f 1 = f) (hlen : ws'.length = 262144)
    (ht : top'.toNat = l.length + 1) (h0 : cwd ws' l.length 0 = v) (h1 : cwd ws' l.length 1 = f) (h2 : cwd ws' l.length 2 = cwd ws f 2)
    (h3 : cwd ws' l.length 3 = m) (hm : m ≤ v) (hlink : cwd ws' f 2 = l.length) (hsame : ∀ q j, q < l.length → j < 4 → ¬ (q = f ∧ j = 2) → cwd ws' q j = cwd ws q j) :
    CtxTab st (l ++ [v]) (lows ++ [m]) top' ws' := by
  have hfl := tyAt_lt hf
  refine h.push hd hv hview hlen ht h0 h3 hm (fun q j hq hj hj2 => hsame q j hq hj fun hc => hj2 hc.2) ?_
  have hty : st.varTy v = some T := by simp [Store.varTy, hview]
  refine ((h.links).push_link (p := l.length) (fun q hq => tyAt_ge hq) hf hff).congr' (fun q => ?_) (fun q hq' => ?_) (fun q hq' => ?_)
  · rw [tyAt_snoc]; simp [hv, hty]
  · have hq := upd_le hq'
    rcases Nat.lt_or_ge q l.length with hl | hl
    · rw [upd_ne _ _ (by omega)]; exact hsame q 1 hl (by decide) (by simp)
    · rw [Nat.le_antisymm hq hl, upd_self]; exact h1
  · have hq := upd_le hq'
    rcases Nat.lt_or_ge q l.length with hl | hl
    · rw [upd_ne _ _ (by omega)]
      by_cases e : q = f
      · subst e; rw [upd_self]; exact hlink
      · rw [upd_ne _ _ e]; exact hsame q 2 hl (by decide) fun hc => e hc.1
    · rw [Nat.le_antisymm hq hl, upd_self]; exact h2

/-! ## The question of `ctx_open`: does the type stand -/

/-- **The entry at the place word of the type's variable number 0 holds it**: that is the type's least place. -/
theorem CtxTab.found (h : CtxTab st l lows top ws) {v₀ c : Nat} (hv₀ : st.viewE? v₀ = some (.fvar nameBase T)) (hz : v₀ ≠ 0) (hc : c < l.length) (he : cwd ws c 0 = v₀) :
    tyAt st l c = some T ∧ cwd ws c 1 = c := by
  have hget := List.getElem?_eq_getElem hc
  have hw : l[c] = v₀ := (h.node c _ hget).symm.trans he
  rw [hw] at hget
  obtain ⟨T', hT', hview⟩ := h.ty hget hz
  rw [hv₀] at hview
  simp only [Option.some.injEq, NodeE.fvar.injEq] at hview
  obtain ⟨hn, rfl⟩ := hview
  refine ⟨hT', ?_⟩
  obtain ⟨f1, f2, -⟩ := h.first c T hT'
  rcases Nat.lt_or_ge (cwd ws c 1) c with hl | hl
  · have := tyCount_pos hl (Nat.le_of_lt hc) f2; omega
  · exact Nat.le_antisymm f1 hl

/-- **It does not**: the type stands nowhere. -/
theorem CtxTab.not_found (h : CtxTab st l lows top ws) (hwf : st.WF) {us : List (BitVec 32)} (hpl : CtxPlaces l us) {v₀ : Nat}
    (hv₀ : st.viewE? v₀ = some (.fvar nameBase T))
    (hno : ¬ ((us.getD (v₀ + 5) 0#32).toNat < l.length ∧ cwd ws (us.getD (v₀ + 5) 0#32).toNat 0 = v₀)) : ∀ q, tyAt st l q ≠ some T := by
  intro q hq
  obtain ⟨-, f2, f3⟩ := h.first q T hq
  obtain ⟨w, hw, h0, -⟩ := tyAt_var f2
  obtain ⟨T', hT', hview⟩ := h.ty hw h0
  rw [f2] at hT'; cases hT'
  have hfl := tyAt_lt f2
  rw [tyCount_none (q := 0) (Nat.zero_le _) (Nat.le_of_lt hfl) fun r _ hr => f3 r hr, tyCount_zero, Nat.add_zero] at hview
  have e : w = v₀ := ConLecheX86.Link.viewE_inj hwf hview hv₀
  subst e
  refine hno ?_
  rw [hpl _ w hw h0]
  exact ⟨hfl, h.node _ w hw⟩

/-- **The number of a variable of a type that stands**: one more than the last one's. -/
theorem CtxTab.number (h : CtxTab st l lows top ws) {c : Nat} (hc : tyAt st l c = some T) (hcc : cwd ws c 1 = c) :
    cwd ws c 2 < l.length ∧ ∃ i, st.viewE? (cwd ws (cwd ws c 2) 0) = some (.fvar i T) ∧ i + 1 = nameBase + tyCount st l l.length T := by
  obtain ⟨-, g2, g3⟩ := h.last c T hc hcc
  obtain ⟨w, hw, h0, -⟩ := tyAt_var g2
  obtain ⟨T', hT', hview⟩ := h.ty hw h0
  rw [g2] at hT'; cases hT'
  refine ⟨tyAt_lt g2, _, by rw [h.node _ w hw]; exact hview, ?_⟩
  rw [tyCount_last g2 g3]
  exact (Nat.add_assoc _ _ _)

/-- **The new variable stands nowhere yet.** -/
theorem CtxTab.fresh (h : CtxTab st l lows top ws) (hv : v ≠ 0) (hview : st.viewE? v = some (.fvar (nameBase + tyCount st l l.length T) T)) : ∀ w ∈ l, w ≠ v := by
  rintro w hw rfl
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hw
  obtain ⟨T', hT', hview'⟩ := h.ty hp hv
  rw [hview] at hview'
  simp only [Option.some.injEq, NodeE.fvar.injEq] at hview'
  obtain ⟨hn, rfl⟩ := hview'
  have := tyCount_pos (tyAt_lt hT') (Nat.le_refl _) hT'
  omega

/-- **The place word of the new variable.** -/
theorem CtxPlaces.push {us : List (BitVec 32)} (h : CtxPlaces l us) {x : BitVec 32} (hin : v + 5 < us.length) (hx : x.toNat = l.length) (hne : ∀ w ∈ l, w ≠ v) :
    CtxPlaces (l ++ [v]) (us.set (v + 5) x) := by
  intro q w hq h0
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  rcases get_snoc hq with ⟨-, hq⟩ | ⟨rfl, rfl⟩
  · have := hne w (List.mem_of_getElem? hq)
    rw [ite_eq_right fun hc => this (Nat.add_right_cancel (hc : v + 5 = w + 5)).symm, ← List.getD_eq_getElem?_getD]
    exact h q w hq h0
  · rw [ite_eq_left rfl, ite_eq_left hin]; exact hx

end Steps

/-! ## The two loops: the first `d` places -/

theorem padTo_le {l : List Handle} {d : Nat} (h : d ≤ l.length) : padTo l d = l.take d := by
  unfold padTo; rw [Nat.sub_eq_zero_of_le h, List.replicate_zero, List.append_nil]

theorem padTo_length (l : List Handle) (d : Nat) : (padTo l d).length = d := by
  unfold padTo; rw [List.length_append, List.length_take, List.length_replicate]; omega

theorem padTo_succ {l : List Handle} {d : Nat} (h : l.length ≤ d) : padTo l (d + 1) = padTo l d ++ [0] := by
  unfold padTo
  rw [List.take_of_length_le h, List.take_of_length_le (by omega), show d + 1 - l.length = d - l.length + 1 by omega, List.replicate_succ', List.append_assoc]

theorem padTo_pop {l : List Handle} {d : Nat} (h : d + 1 ≤ l.length) : (padTo l (d + 1)).take d = padTo l d := by
  rw [padTo_le h, padTo_le (by omega), List.take_take, Nat.min_eq_left (by omega)]

end ConLecheX86.F2.Prove.Ctx
