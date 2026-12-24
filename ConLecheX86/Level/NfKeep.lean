import ConLecheX86.Level.Nf

namespace ConLecheX86.Level.Nf
open ConLeche (Level Name)

/-- The piece's two numbers fit their 32 bits. -/
def Piece.Fit (p : Piece) : Prop := p.x < 4294967296 ∧ p.k < 4294967296

theorem Piece.Fit.join {p : Piece} (h : p.Fit) (c : Piece) : (p.join c).Fit := h
theorem Piece.Fit.cond (p : Piece) : p.cond.Fit := ⟨by simp [Piece.cond], by simp [Piece.cond]⟩
theorem Piece.Fit.up {p : Piece} (h : p.Fit) : p.up.Fit := ⟨h.1, Nat.mod_lt _ (by decide)⟩
theorem Piece.Fit.num {k : Nat} (h : k < 4294967296) : (Piece.num k).Fit := ⟨by simp [Piece.num], h⟩
theorem Piece.Fit.par {i : Nat} (h : i < 256) : (Piece.par i).Fit := ⟨by simp only [Piece.par]; omega, by simp [Piece.par]⟩

/-! ## The lists -/

theorem insTwo_ok {e : Piece} : ∀ {L : List Piece} {b : Nat} {M : List Piece} {b' : Nat}, insTwo e L b = some (M, b') →
    M ≠ [] ∧ M.length ≤ L.length + 1 ∧ b' ≤ b ∧ ∀ p ∈ M, p ∈ L ∨ p = e := by
  intro L
  induction L with
  | nil =>
    intro b M b' h
    simp only [insTwo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | cons o L ih =>
    intro b M b' h
    cases b with
    | zero => simp [insTwo] at h
    | succ b =>
      simp only [insTwo] at h
      cases hr : insTwo e L b with
      | none => rw [hr] at h; simp at h
      | some q =>
        obtain ⟨M₀, b₀⟩ := q
        rw [hr] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨h1, rfl⟩ := h
        obtain ⟨i1, i2, i3, i4⟩ := ih hr
        split at h1
        · subst h1
          exact ⟨i1, by simp only [List.length_cons]; omega, by omega, fun p hp => (i4 p hp).imp (List.mem_cons_of_mem _) id⟩
        · subst h1
          refine ⟨by simp, by simp only [List.length_cons]; omega, by omega, fun p hp => ?_⟩
          rcases List.mem_cons.1 hp with rfl | hp
          · exact Or.inl List.mem_cons_self
          · exact (i4 p hp).imp (List.mem_cons_of_mem _) id

theorem insOne_ok {e : Piece} : ∀ {L : List Piece} {b : Nat} {x : Bool} {b' : Nat}, insOne e L b = some (x, b') → b' ≤ b ∧ (x = true → L ≠ []) := by
  intro L
  induction L with
  | nil =>
    intro b x b' h
    simp only [insOne, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | cons q L ih =>
    intro b x b' h
    cases b with
    | zero => simp [insOne] at h
    | succ b =>
      simp only [insOne] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by omega, fun _ => by simp⟩
      · exact ⟨by have := (ih h).1; omega, fun _ => by simp⟩

/-- **What `lvl_nf_ins` leaves**: a list with a piece, at most one longer, of the old pieces and the new one. -/
theorem ins_ok {L : List Piece} {e : Piece} {b : Nat} {M : List Piece} {b' : Nat} (h : ins L e b = some (M, b')) :
    M ≠ [] ∧ M.length ≤ L.length + 1 ∧ b' ≤ b ∧ ∀ p ∈ M, p ∈ L ∨ p = e := by
  unfold ins at h
  cases hr : insOne e L b with
  | none => rw [hr] at h; simp at h
  | some q =>
    obtain ⟨x, b₀⟩ := q
    rw [hr] at h
    obtain ⟨j1, j2⟩ := insOne_ok hr
    cases x with
    | true =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨j2 rfl, by omega, j1, fun p hp => Or.inl hp⟩
    | false =>
      simp only at h
      obtain ⟨i1, i2, i3, i4⟩ := insTwo_ok h
      exact ⟨i1, i2, by omega, i4⟩

/-- **What `lvl_nf_add` leaves**: room for one more piece, and every piece fits. -/
theorem addL_ok {s : Nat} {c : Piece} : ∀ {src acc : List Piece} {b : Nat} {M : List Piece} {b' : Nat}, addL s c acc src b = some (M, b') →
    (∀ p ∈ acc, p.Fit) → (∀ p ∈ src, p.Fit) → s + M.length < 5200 ∧ b' ≤ b ∧ (acc ≠ [] → M ≠ []) ∧ ∀ p ∈ M, p.Fit := by
  intro src
  induction src with
  | nil =>
    intro acc b M b' h ha _
    simp only [addL] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by assumption, Nat.le_refl _, id, ha⟩
    · simp at h
  | cons p src ih =>
    intro acc b M b' h ha hs
    simp only [addL] at h
    split at h
    · cases hr : ins acc (p.join c) b with
      | none => rw [hr] at h; simp at h
      | some q =>
        obtain ⟨M₀, b₀⟩ := q
        rw [hr] at h
        obtain ⟨i1, i2, i3, i4⟩ := ins_ok hr
        obtain ⟨j1, j2, j3, j4⟩ := ih h (fun p' hp' => (i4 p' hp').elim (ha p') (fun e => e ▸ (hs p List.mem_cons_self).join c)) (fun p' hp' => hs p' (List.mem_cons_of_mem _ hp'))
        exact ⟨j1, by omega, fun _ => j3 i1, j4⟩
    · simp at h

theorem conds_ok {s : Nat} : ∀ {src acc : List Piece} {b : Nat} {M : List Piece} {b' : Nat}, conds s acc src b = some (M, b') →
    (∀ p ∈ acc, p.Fit) → s + M.length < 5200 ∧ b' ≤ b ∧ (acc ≠ [] ∨ src ≠ [] → M ≠ []) ∧ ∀ p ∈ M, p.Fit := by
  intro src
  induction src with
  | nil =>
    intro acc b M b' h ha
    simp only [conds] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by assumption, Nat.le_refl _, fun h => h.elim id (fun h => absurd rfl h), ha⟩
    · simp at h
  | cons p src ih =>
    intro acc b M b' h ha
    simp only [conds] at h
    split at h
    · cases hr : ins acc p.cond b with
      | none => rw [hr] at h; simp at h
      | some q =>
        obtain ⟨M₀, b₀⟩ := q
        rw [hr] at h
        obtain ⟨i1, i2, i3, i4⟩ := ins_ok hr
        obtain ⟨j1, j2, j3, j4⟩ := ih h (fun p' hp' => (i4 p' hp').elim (ha p') (fun e => e ▸ Piece.Fit.cond p))
        exact ⟨j1, by omega, fun _ => j3 (Or.inl i1), j4⟩
    · simp at h

theorem each_ok {s : Nat} {A : List Piece} (hA : ∀ p ∈ A, p.Fit) : ∀ {C acc : List Piece} {b : Nat} {M : List Piece} {b' : Nat}, each s A acc C b = some (M, b') →
    (∀ p ∈ acc, p.Fit) → s + acc.length < 5200 → s + M.length < 5200 ∧ b' ≤ b ∧ ∀ p ∈ M, p.Fit := by
  intro C
  induction C with
  | nil =>
    intro acc b M b' h ha hl
    simp only [each, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hl, Nat.le_refl _, ha⟩
  | cons c C ih =>
    intro acc b M b' h ha hl
    simp only [each] at h
    cases hr : addL s c acc A b with
    | none => rw [hr] at h; simp at h
    | some q =>
      obtain ⟨M₀, b₀⟩ := q
      rw [hr] at h
      obtain ⟨i1, i2, i3, i4⟩ := addL_ok hr ha hA
      obtain ⟨j1, j2, j3⟩ := ih h i4 i1
      exact ⟨j1, by omega, j3⟩

/-! ## The state -/

structure Ok (σ : St) : Prop where
  memo : ∀ q ∈ σ.memo, q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ σ.pool.length
  cnt : σ.memo.length + σ.left = 1000
  pool : σ.pool.length ≤ 5200
  par : σ.par.length ≤ 256
  fit : ∀ p ∈ σ.pool, p.Fit
  steps : σ.b ≤ 4194304

theorem Ok.init : Ok St.init := ⟨by simp [St.init], by simp [St.init], by simp [St.init], by simp [St.init], by simp [St.init], by simp [St.init]⟩

/-- The pool, the parameters and the kept lists grow at one end only. -/
structure Grown (σ σ' : St) : Prop where
  pool : σ.pool <+: σ'.pool
  par : σ.par <+: σ'.par
  memo : σ.memo <:+ σ'.memo

theorem Grown.refl (σ : St) : Grown σ σ := ⟨List.prefix_refl _, List.prefix_refl _, List.suffix_refl _⟩
theorem Grown.trans {a b c : St} (h : Grown a b) (k : Grown b c) : Grown a c := ⟨h.pool.trans k.pool, h.par.trans k.par, h.memo.trans k.memo⟩

theorem Ok.slice_fit {σ : St} (h : Ok σ) (f e : Nat) : ∀ p ∈ σ.slice f e, p.Fit := fun p hp => h.fit p (List.mem_of_mem_drop (List.mem_of_mem_take hp))

theorem slice_length {σ : St} {f e : Nat} (h : e ≤ σ.pool.length) : (σ.slice f e).length = e - f := by
  unfold St.slice; rw [List.length_take, List.length_drop]; omega

/-- The keys: of `σ`, or no larger than `n`. -/
def Keys (σ σ' : St) (n : Nat) : Prop := ∀ q ∈ σ'.memo, q ∈ σ.memo ∨ sizeOf q.1 ≤ n

theorem Keys.refl (σ : St) (n : Nat) : Keys σ σ n := fun _ h => Or.inl h
theorem Keys.trans {a b c : St} {n m k : Nat} (h : Keys a b n) (h' : Keys b c m) (hn : n ≤ k) (hm : m ≤ k) : Keys a c k := fun q hq =>
  (h' q hq).elim (fun hq => (h q hq).imp id (fun h => Nat.le_trans h hn)) (fun h => Or.inr (Nat.le_trans h hm))

/-- What a run from `σ` to `σ'` with the list `r` gives, `n` the size of the largest level that it may keep. -/
structure Went (σ σ' : St) (r : Nat × Nat) (n : Nat) : Prop where
  ok : Ok σ'
  ext : Grown σ σ'
  le : r.1 ≤ r.2
  inn : r.2 ≤ σ'.pool.length
  keys : Keys σ σ' n

theorem get_in {σ : St} {l : Level} {r : Nat × Nat} (h : σ.get l = some r) : (l, r) ∈ σ.memo := by
  unfold St.get at h
  cases hf : σ.memo.find? (fun q => q.1 == l) with
  | none => rw [hf] at h; simp at h
  | some q =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp only [beq_iff_eq] at h1
    rw [← h1, ← h]; exact h2

theorem get_no {σ : St} {l : Level} (h : σ.get l = none) : ∀ q ∈ σ.memo, q.1 ≠ l := by
  unfold St.get at h
  simp only [Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq] at h
  exact h

theorem keep_went {σ₀ σ₁ : St} {l : Level} {f e n : Nat} {M : List Piece} {N : List Name} {b' : Nat} {r : Nat × Nat} {σ' : St} (hok : Ok σ₁) (hx : Grown σ₀ σ₁) (hks : Keys σ₀ σ₁ n)
    (h : St.keep { σ₁ with pool := σ₁.pool ++ M, par := σ₁.par ++ N, b := b' } l (f, e) = some (r, σ')) (hle : f ≤ e) (hin : e ≤ σ₁.pool.length + M.length) (hM : ∀ p ∈ M, p.Fit)
    (hl : σ₁.pool.length + M.length ≤ 5200) (hN : σ₁.par.length + N.length ≤ 256) (hb : b' ≤ σ₁.b) (hn : n ≤ sizeOf l) : Went σ₀ σ' r (sizeOf l) := by
  unfold St.keep at h
  cases hlf : σ₁.left with
  | zero => simp only [hlf] at h; simp at h
  | succ m =>
    simp only [hlf, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hcnt := hok.cnt
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hx.trans ⟨List.prefix_append _ _, List.prefix_append _ _, List.suffix_cons _ _⟩, hle, ?_, ?_⟩
    · intro q hq
      simp only [List.length_append]
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨hle, hin⟩
      · have := hok.memo q hq; exact ⟨this.1, by omega⟩
    · simp only [List.length_cons]; omega
    · simp only [List.length_append]; exact hl
    · simp only [List.length_append]; exact hN
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hok.fit p hp
      · exact hM p hp
    · exact Nat.le_trans hb hok.steps
    · simp only [List.length_append]; exact hin
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Or.inr (Nat.le_refl _)
      · exact (hks q hq).imp id (fun h => Nat.le_trans h hn)

theorem side_size (a c : Level) : sizeOf (side a c).1 < sizeOf (Level.max a c) := by
  unfold side
  split
  · simp only [Level.max.sizeOf_spec]; omega
  · split <;> (simp only [Level.max.sizeOf_spec]; omega)

/-- What `goD` gives at every level. -/
def Good (goD : Level → St → Option ((Nat × Nat) × St)) : Prop := ∀ {l : Level} {σ : St} {r : Nat × Nat} {σ' : St}, Ok σ → goD l σ = some (r, σ') → Went σ σ' r (sizeOf l)

theorem first_ok {goD : Level → St → Option ((Nat × Nat) × St)} (hg : Good goD) : ∀ (n : Nat) {l : Level} {σ σ' : St}, sizeOf l ≤ n → Ok σ → first goD l σ = some σ' →
    Ok σ' ∧ Grown σ σ' ∧ Keys σ σ' (sizeOf l) := by
  intro n
  induction n with
  | zero => intro l σ σ' hn; cases l <;> simp at hn
  | succ n ih =>
    intro l σ σ' hn hok h
    cases l with
    | max a c =>
      rw [first] at h
      have h1 := side_size a c
      have h2 := side_lt a c
      cases hr : goD (side a c).1 σ with
      | none => rw [hr] at h; simp at h
      | some q =>
        obtain ⟨r, σ₁⟩ := q
        rw [hr] at h
        simp only at h
        have w := hg hok hr
        split at h
        · obtain ⟨i1, i2, i3⟩ := ih (by omega) w.ok h
          exact ⟨i1, w.ext.trans i2, w.keys.trans i3 (by omega) (by omega)⟩
        · cases hr' : goD (side a c).2 σ₁ with
          | none => rw [hr'] at h; simp at h
          | some q' =>
            obtain ⟨r', σ₂⟩ := q'
            rw [hr'] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            have w' := hg w.ok hr'
            exact ⟨w'.ok, w.ext.trans w'.ext, w.keys.trans w'.keys (by omega) (by omega)⟩
    | _ => rw [first] at h <;> first | (simp only [Option.some.injEq] at h; subst h; exact ⟨hok, Grown.refl _, Keys.refl _ _⟩) | (intros; simp_all)

theorem have_fit {σ : St} (hok : Ok σ) {l : Level} {L : List Piece} (h : σ.have l = some L) : ∀ p ∈ L, p.Fit := by
  unfold St.have at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨r, -, rfl⟩ := h
    exact hok.slice_fit _ _

theorem second_ok {σ : St} (hok : Ok σ) : ∀ (n : Nat) {l : Level} {acc : List Piece} {b : Nat} {M : List Piece} {b' : Nat}, sizeOf l ≤ n → second σ l acc b = some (M, b') → isMax l = true →
    (∀ p ∈ acc, p.Fit) → σ.pool.length + M.length < 5200 ∧ b' ≤ b ∧ ∀ p ∈ M, p.Fit := by
  intro n
  induction n with
  | zero => intro l acc b M b' hn; cases l <;> simp at hn
  | succ n ih =>
    intro l acc b M b' hn h hm ha
    cases l with
    | max a c =>
      rw [second] at h
      have h2 := side_lt a c
      cases hr : σ.have (side a c).1 with
      | none => rw [hr] at h; simp at h
      | some L =>
        rw [hr] at h
        simp only at h
        cases hr1 : addL σ.pool.length (Piece.num 0) acc L b with
        | none => rw [hr1] at h; simp at h
        | some q =>
          obtain ⟨M₀, b₀⟩ := q
          rw [hr1] at h
          simp only at h
          obtain ⟨j1, j2, -, j4⟩ := addL_ok hr1 ha (have_fit hok hr)
          split at h
          · obtain ⟨i1, i2, i3⟩ := ih (by omega) h (by assumption) j4
            exact ⟨i1, by omega, i3⟩
          · cases hr2 : σ.have (side a c).2 with
            | none => rw [hr2] at h; simp at h
            | some L' =>
              rw [hr2] at h
              simp only at h
              obtain ⟨k1, k2, -, k4⟩ := addL_ok h j4 (have_fit hok hr2)
              exact ⟨k1, by omega, k4⟩
    | _ => simp [isMax] at hm

/-- **A run of `go` that has a form.** -/
theorem go_ok : ∀ d : Nat, Good (go d) := by
  intro d
  induction d with
  | zero =>
    intro l σ r σ' hok h
    have hz : ∀ r', σ.get l = some r' → Went σ σ r' (sizeOf l) := fun r' h' => by
      have := hok.memo _ (get_in h')
      exact ⟨hok, Grown.refl _, this.1, this.2, Keys.refl _ _⟩
    cases l with
    | zero =>
      simp only [go, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hok, Grown.refl _, Nat.le_refl _, Nat.le_refl _, Keys.refl _ _⟩
    | _ =>
      simp only [go, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨r', h', rfl, rfl⟩ := h
      exact hz _ h'
  | succ d ih =>
    intro l σ r σ' hok h
    by_cases hlz : l = .zero
    · subst hlz
      simp only [go, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hok, Grown.refl _, Nat.le_refl _, Nat.le_refl _, Keys.refl _ _⟩
    cases hg : σ.get l with
    | some r' =>
      have h' : go (d + 1) l σ = some (r', σ) := by cases l <;> first | exact absurd rfl hlz | (simp only [go, hg])
      rw [h'] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := hok.memo _ (get_in hg)
      exact ⟨hok, Grown.refl _, this.1, this.2, Keys.refl _ _⟩
    | none =>
      cases l with
      | zero => exact absurd rfl hlz
      | succ a =>
        simp only [go, hg] at h
        cases hr : go d a σ with
        | none => rw [hr] at h; simp at h
        | some q =>
          obtain ⟨ra, σ₁⟩ := q
          rw [hr] at h
          simp only at h
          have w := ih hok hr
          split at h
          · rename_i hrm
            cases hi : ins ((σ₁.slice ra.1 ra.2).map Piece.up) (Piece.num 1) σ₁.b with
            | none => rw [hi] at h; simp at h
            | some q =>
              obtain ⟨M, b'⟩ := q
              rw [hi] at h
              simp only at h
              obtain ⟨i1, i2, i3, i4⟩ := ins_ok hi
              refine keep_went (N := []) w.ok w.ext w.keys (by simpa using h) (by omega) (Nat.le_refl _) ?_ (by omega) (by simpa using w.ok.par) i3 (by simp only [Level.succ.sizeOf_spec]; omega)
              intro p hp
              rcases i4 p hp with hp | rfl
              · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
                exact (w.ok.slice_fit _ _ p' hp').up
              · exact Piece.Fit.num (by decide)
          · simp at h
      | param x =>
        simp only [go, hg] at h
        split at h
        · rename_i hrm
          refine keep_went (M := [_]) (N := [x]) (b' := σ.b) hok (Grown.refl _) (Keys.refl _ 0) h (by omega) (Nat.le_refl _) ?_ (by simp only [List.length_singleton]; omega) (by simp only [List.length_singleton]; omega) (Nat.le_refl _) (Nat.zero_le _)
          intro p hp
          rw [List.mem_singleton] at hp
          subst hp
          exact Piece.Fit.par hrm.1
        · simp at h
      | max a c =>
        simp only [go, hg] at h
        cases hr : first (go d) (.max a c) σ with
        | none => rw [hr] at h; simp at h
        | some σ₁ =>
          rw [hr] at h
          simp only at h
          obtain ⟨w1, w2, w3⟩ := first_ok ih _ (Nat.le_refl _) hok hr
          cases hs : second σ₁ (.max a c) [] σ₁.b with
          | none => rw [hs] at h; simp at h
          | some q =>
            obtain ⟨M, b'⟩ := q
            rw [hs] at h
            simp only at h
            obtain ⟨s1, s2, s3⟩ := second_ok w1 _ (Nat.le_refl _) hs rfl (by simp)
            exact keep_went (N := []) w1 w2 w3 (by simpa using h) (by omega) (Nat.le_refl _) s3 (by omega) (by simpa using w1.par) s2 (Nat.le_refl _)
      | imax a c =>
        simp only [go, hg] at h
        have hsz : sizeOf a ≤ sizeOf (Level.imax a c) ∧ sizeOf c ≤ sizeOf (Level.imax a c) := by simp only [Level.imax.sizeOf_spec]; omega
        cases hr : go d c σ with
        | none => rw [hr] at h; simp at h
        | some q =>
          obtain ⟨rc, σ₁⟩ := q
          rw [hr] at h
          simp only at h
          have w := ih hok hr
          split at h
          · exact keep_went (M := []) (N := []) (b' := σ₁.b) w.ok w.ext w.keys (by simpa using h) w.le (by simpa using w.inn) (by simp) (by simpa using w.ok.pool) (by simpa using w.ok.par) (Nat.le_refl _) hsz.2
          · cases hra : go d a σ₁ with
            | none => rw [hra] at h; simp at h
            | some q =>
              obtain ⟨ra, σ₂⟩ := q
              rw [hra] at h
              simp only at h
              have w' := ih w.ok hra
              have hx := w.ext.trans w'.ext
              have hk := w.keys.trans w'.keys hsz.2 hsz.1
              have hpl := w'.ext.pool.length_le
              split at h
              · exact keep_went (M := []) (N := []) (b' := σ₂.b) w'.ok hx hk (by simpa using h) w.le (by have := w.inn; simp only [List.length_nil]; omega) (by simp) (by simpa using w'.ok.pool) (by simpa using w'.ok.par) (Nat.le_refl _) (Nat.le_refl _)
              · cases hc : conds σ₂.pool.length [] (σ₂.slice rc.1 rc.2) σ₂.b with
                | none => rw [hc] at h; simp at h
                | some q =>
                  obtain ⟨D, b₁⟩ := q
                  rw [hc] at h
                  simp only at h
                  obtain ⟨c1, c2, -, c4⟩ := conds_ok hc (by simp)
                  split at h
                  · rename_i hrm
                    cases he : each (σ₂.pool.length + D.length) (σ₂.slice ra.1 ra.2) (σ₂.slice rc.1 rc.2) D b₁ with
                    | none => rw [he] at h; simp at h
                    | some q =>
                      obtain ⟨M, b₂⟩ := q
                      rw [he] at h
                      simp only at h
                      obtain ⟨e1, e2, e3⟩ := each_ok (w'.ok.slice_fit _ _) he (w'.ok.slice_fit _ _) hrm
                      refine keep_went (M := D ++ M) (N := []) w'.ok hx hk (by simpa using h) (by omega) (by simp only [List.length_append]; omega) ?_ (by simp only [List.length_append]; omega) (by simpa using w'.ok.par) (by omega) (Nat.le_refl _)
                      intro p hp
                      exact (List.mem_append.1 hp).elim (c4 p) (e3 p)
                  · simp at h

/-- **No level is kept twice**: a level that is not kept before a smaller one's run is not kept behind it. -/
theorem go_new {d : Nat} {l m : Level} {σ σ' : St} {r : Nat × Nat} (hok : Ok σ) (h : go d l σ = some (r, σ')) (hm : σ.get m = none) (hl : sizeOf l < sizeOf m) : σ'.get m = none := by
  unfold St.get
  simp only [Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
  intro q hq e
  rcases (go_ok d hok h).keys q hq with hq | hs
  · exact get_no hm q hq e
  · rw [e] at hs; omega

end ConLecheX86.Level.Nf
