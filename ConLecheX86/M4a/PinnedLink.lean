-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4a.Pinned
public import ConLecheX86.M1.Link
public import ConLeche.Verify.CheckerF
public import ConLecheX86.M3k.EnvGrow

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-! ## Generic facts: `Option` bind, `List.mapM` in `Option` -/

theorem obind_eq_some {α β : Type} {x : Option α} {f : α → Option β} {b : β} :
    (x >>= f) = some b ↔ ∃ a, x = some a ∧ f a = some b := by
  cases x <;> simp

@[simp] theorem obind_some {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

theorem mapM_nil_some {α β : Type} {f : α → Option β} {M : List β} :
    ([] : List α).mapM f = some M ↔ M = [] := by
  simp [eq_comm]

theorem mapM_cons_some {α β : Type} {f : α → Option β} {a : α} {l : List α} {M : List β} :
    (a :: l).mapM f = some M ↔ ∃ b bs, f a = some b ∧ l.mapM f = some bs ∧ M = b :: bs := by
  simp only [List.mapM_cons]
  constructor
  · intro h
    rcases ha : f a with _ | b
    · simp [ha] at h
    · rcases hl : l.mapM f with _ | bs
      · simp [ha, hl] at h
      · simp [ha, hl] at h
        exact ⟨b, bs, rfl, rfl, h.symm⟩
  · rintro ⟨b, bs, ha, hl, rfl⟩
    simp [ha, hl]

theorem mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {M : List β}, l.mapM f = some M → ∀ a ∈ l, ∃ b, f a = some b
  | [], _, _, a, ha => by simp at ha
  | x :: l, M, h, a, ha => by
    obtain ⟨b, bs, hx, hl, rfl⟩ := mapM_cons_some.mp h
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨b, hx⟩
    · exact mapM_mem hl a ha'

theorem mapM_map_of {α β γ : Type} {f : α → Option β} {g : α → Option γ} {k : β → γ}
    (hfg : ∀ a b, f a = some b → g a = some (k b)) :
    ∀ {l : List α} {M : List β}, l.mapM f = some M → l.mapM g = some (M.map k)
  | [], M, h => by rw [mapM_nil_some.mp h]; rfl
  | x :: l, M, h => by
    obtain ⟨b, bs, hx, hl, rfl⟩ := mapM_cons_some.mp h
    exact mapM_cons_some.mpr ⟨k b, bs.map k, hfg x b hx, mapM_map_of hfg hl, rfl⟩

theorem mapM_mono {α β : Type} {f g : α → Option β} (hfg : ∀ a b, f a = some b → g a = some b)
    {l : List α} {M : List β} (h : l.mapM f = some M) : l.mapM g = some M := by
  have := mapM_map_of (k := id) hfg h
  simpa using this

theorem mapM_append_some {α β : Type} {f : α → Option β} :
    ∀ {l₁ l₂ : List α} {M₁ M₂ : List β}, l₁.mapM f = some M₁ → l₂.mapM f = some M₂ →
      (l₁ ++ l₂).mapM f = some (M₁ ++ M₂)
  | [], l₂, M₁, M₂, h₁, h₂ => by rw [mapM_nil_some.mp h₁]; simpa using h₂
  | x :: l, l₂, M₁, M₂, h₁, h₂ => by
    obtain ⟨b, bs, hx, hl, rfl⟩ := mapM_cons_some.mp h₁
    exact mapM_cons_some.mpr ⟨b, bs ++ M₂, hx, mapM_append_some hl h₂, rfl⟩

theorem mapM_reverse_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {M : List β}, l.mapM f = some M → l.reverse.mapM f = some M.reverse
  | [], M, h => by rw [mapM_nil_some.mp h]; rfl
  | x :: l, M, h => by
    obtain ⟨b, bs, hx, hl, rfl⟩ := mapM_cons_some.mp h
    simp only [List.reverse_cons]
    exact mapM_append_some (mapM_reverse_some hl) (mapM_cons_some.mpr ⟨b, [], hx, rfl, rfl⟩)

/-- `find?` commutes with a total `mapM` when the tests agree on the images. -/
theorem find?_mapM {α β : Type} {f : α → Option β} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, f a = some b → p a = q b) :
    ∀ {l : List α} {M : List β}, l.mapM f = some M → (l.find? p).bind f = M.find? q
  | [], M, h => by rw [mapM_nil_some.mp h]; rfl
  | x :: l, M, h => by
    obtain ⟨b, bs, hx, hl, rfl⟩ := mapM_cons_some.mp h
    simp only [List.find?_cons, hpq x b hx]
    cases q b
    · exact find?_mapM hpq hl
    · simp [hx]

/-! ## Decode facts of the records (no hypothesis) -/

theorem decCV_iff {st : Store} {cv : CValH} {v : ConstantVal} :
    st.decCV cv = some v ↔
      st.decodeN cv.name = some v.name ∧ st.decNs cv.lps = some v.levelParams ∧
        st.decodeE cv.type = some v.type := by
  obtain ⟨n, ps, t⟩ := v
  simp only [Store.decCV]
  constructor
  · intro h
    rcases h1 : st.decodeN cv.name with _ | a <;> rcases h2 : st.decNs cv.lps with _ | b <;>
      rcases h3 : st.decodeE cv.type with _ | c <;> simp_all
  · rintro ⟨h1, h2, h3⟩
    simp [h1, h2, h3]

theorem decCI_some {st : Store} {c : CInfoH} {ci : ConstantInfo} (h : st.decCI c = some ci) :
    match c, ci with
    | .axiomInfo v, .axiomInfo v' => st.decCV v = some v'
    | .defnInfo v x hh, .defnInfo v' x' hh' => st.decCV v = some v' ∧ st.decodeE x = some x' ∧ hh = hh'
    | .thmInfo v, .thmInfo v' => st.decCV v = some v'
    | .indInfo v k, .indInfo v' k' => st.decCV v = some v' ∧ st.decCaps k = some k'
    | .ctorInfo v a b T, .ctorInfo v' a' b' T' =>
      st.decCV v = some v' ∧ a = a' ∧ b = b' ∧ st.decodeN T = some T'
    | .recInfo v a b k rs, .recInfo v' a' b' k' rs' =>
      st.decCV v = some v' ∧ a = a' ∧ b = b' ∧ k = k' ∧ rs.mapM st.decRule = some rs'
    | _, _ => False := by
  cases c <;> simp only [Store.decCI, obind_eq_some, Option.pure_def, Option.some.injEq] at h
  · obtain ⟨a, ha, rfl⟩ := h; exact ha
  · obtain ⟨a, ha, b, hb, rfl⟩ := h; exact ⟨ha, hb, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := h; exact ha
  · obtain ⟨a, ha, b, hb, rfl⟩ := h; exact ⟨ha, hb⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := h; exact ⟨ha, rfl, rfl, hb⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := h; exact ⟨ha, rfl, rfl, rfl, hb⟩

theorem decCI_cv {st : Store} {c : CInfoH} {ci : ConstantInfo} (h : st.decCI c = some ci) :
    st.decCV c.cv = some ci.toConstantVal := by
  have hs := decCI_some h
  cases c <;> cases ci <;> simp only at hs <;>
    first | exact hs | exact hs.1

theorem decCI_name {st : Store} {c : CInfoH} {ci : ConstantInfo} (h : st.decCI c = some ci) :
    st.decodeN c.cv.name = some ci.name :=
  (decCV_iff.mp (decCI_cv h)).1

/-- The names of a decoded block. -/
theorem blockNames_of {st : Store} {block : List CInfoH} {blk : List ConstantInfo}
    (h : block.mapM st.decCI = some blk) : st.blockNames block = some (blk.map ConstantInfo.name) :=
  mapM_map_of (fun _ _ hc => decCI_name hc) h

/-! ## The lockstep compare is the decode's equality (no hypothesis but the decode) -/

/-- What a name's decode says about its node (proved from M1's definition, no M1 theorem used). -/
theorem decodeN_view {st : Store} {h : Handle} {x : Name} (hd : st.decodeN h = some x) :
    ∃ v, st.viewN? h = some v ∧ match x, v with
      | .anonymous, .anonymous => True
      | .str p s, .str a b => st.decodeN a = some p ∧ st.viewS? b = some s
      | .num p k, .num a j => st.decodeN a = some p ∧ k = j
      | _, _ => False := by
  rw [Store.decodeN] at hd
  cases hv : st.viewN? h with
  | none => simp [hv] at hd
  | some v =>
    refine ⟨v, rfl, ?_⟩
    cases v with
    | anonymous =>
      simp only [hv, Option.some.injEq] at hd; subst hd; trivial
    | str a b =>
      simp only [hv] at hd
      split at hd
      · rcases h1 : st.decodeN a with _ | p <;> rcases h2 : st.viewS? b with _ | s <;>
          by_cases hb : b < h <;> simp [h1, h2, below, opt2, Store.decodeS, hb] at hd
        subst hd
        exact ⟨h1, h2⟩
      · simp at hd
    | num a j =>
      simp only [hv] at hd
      split at hd
      · rcases h1 : st.decodeN a with _ | p <;> simp [h1] at hd
        subst hd
        exact ⟨h1, rfl⟩
      · simp at hd

theorem pinEqN_iff {st : Store} :
    ∀ (n : Name) {h : Handle} {x : Name}, st.decodeN h = some x → (st.pinEqN h n = true ↔ x = n) := by
  intro n
  induction n with
  | anonymous =>
    intro h x hd
    obtain ⟨v, hv, hm⟩ := decodeN_view hd
    cases x <;> cases v <;> simp only at hm <;> simp [Store.pinEqN, hv]
  | str p s ih =>
    intro h x hd
    obtain ⟨v, hv, hm⟩ := decodeN_view hd
    cases x <;> cases v <;> simp only at hm <;> simp only [Store.pinEqN, hv] <;>
      first | (simp; done) | skip
    simp only [Bool.and_eq_true, hm.2, ih hm.1, Name.str.injEq]
    simp [and_comm]
  | num p k ih =>
    intro h x hd
    obtain ⟨v, hv, hm⟩ := decodeN_view hd
    cases x <;> cases v <;> simp only at hm <;> simp only [Store.pinEqN, hv] <;>
      first | (simp; done) | skip
    obtain ⟨h1, rfl⟩ := hm
    simp only [Bool.and_eq_true, ih h1, Name.num.injEq, beq_iff_eq]
    exact and_comm

theorem pinEqN_eq {st : Store} {h : Handle} {x : Name} (hd : st.decodeN h = some x) (n : Name) :
    st.pinEqN h n = (x == n) := by
  rw [Bool.eq_iff_iff, pinEqN_iff n hd, beq_iff_eq]

/-- What a level's decode says about its node (proved from M1's definition). -/
theorem decodeL_view {st : Store} {h : Handle} {x : Level} (hd : st.decodeL h = some x) :
    ∃ v, st.viewL? h = some v ∧ match x, v with
      | .zero, .zero => True
      | .succ x, .succ a => st.decodeL a = some x
      | .max x y, .max a b => st.decodeL a = some x ∧ st.decodeL b = some y
      | .imax x y, .imax a b => st.decodeL a = some x ∧ st.decodeL b = some y
      | .param n, .param a => st.decodeN a = some n
      | _, _ => False := by
  rw [Store.decodeL] at hd
  cases hv : st.viewL? h with
  | none => simp [hv] at hd
  | some v =>
    refine ⟨v, rfl, ?_⟩
    cases v with
    | zero => simp only [hv, Option.some.injEq] at hd; subst hd; trivial
    | succ a =>
      simp only [hv] at hd
      split at hd
      · rcases h1 : st.decodeL a with _ | p <;> simp [h1] at hd
        subst hd; exact h1
      · simp at hd
    | max a b =>
      simp only [hv] at hd
      split at hd
      · split at hd
        · rcases h1 : st.decodeL a with _ | p <;> rcases h2 : st.decodeL b with _ | q <;>
            simp [h1, h2, opt2] at hd
          subst hd; exact ⟨h1, h2⟩
        · simp at hd
      · simp at hd
    | imax a b =>
      simp only [hv] at hd
      split at hd
      · split at hd
        · rcases h1 : st.decodeL a with _ | p <;> rcases h2 : st.decodeL b with _ | q <;>
            simp [h1, h2, opt2] at hd
          subst hd; exact ⟨h1, h2⟩
        · simp at hd
      · simp at hd
    | param a =>
      simp only [hv] at hd
      rcases h1 : st.decodeN a with _ | p <;> simp [h1, below] at hd
      obtain ⟨-, rfl⟩ := hd
      exact h1

theorem pinEqL_iff {st : Store} :
    ∀ (u : Level) {h : Handle} {x : Level}, st.decodeL h = some x → (st.pinEqL h u = true ↔ x = u) := by
  intro u
  induction u with
  | zero =>
    intro h x hd
    obtain ⟨v, hv, hm⟩ := decodeL_view hd
    cases x <;> cases v <;> simp only at hm <;> simp [Store.pinEqL, hv]
  | succ u ih =>
    intro h x hd
    obtain ⟨v, hv, hm⟩ := decodeL_view hd
    cases x <;> cases v <;> simp only at hm <;> simp only [Store.pinEqL, hv] <;>
      first | (simp; done) | skip
    rw [ih hm, Level.succ.injEq]
  | max u w ihu ihw =>
    intro h x hd
    obtain ⟨v, hv, hm⟩ := decodeL_view hd
    cases x <;> cases v <;> simp only at hm <;> simp only [Store.pinEqL, hv] <;>
      first | (simp; done) | skip
    simp only [Bool.and_eq_true, ihu hm.1, ihw hm.2, Level.max.injEq]
  | imax u w ihu ihw =>
    intro h x hd
    obtain ⟨v, hv, hm⟩ := decodeL_view hd
    cases x <;> cases v <;> simp only at hm <;> simp only [Store.pinEqL, hv] <;>
      first | (simp; done) | skip
    simp only [Bool.and_eq_true, ihu hm.1, ihw hm.2, Level.imax.injEq]
  | param n =>
    intro h x hd
    obtain ⟨v, hv, hm⟩ := decodeL_view hd
    cases x <;> cases v <;> simp only at hm <;> simp only [Store.pinEqL, hv] <;>
      first | (simp; done) | skip
    rw [pinEqN_eq hm]; simp

theorem pinEqLList_iff {st : Store} :
    ∀ (hs : List Handle) (us : List Level) {xs : List Level}, st.decodeLList hs = some xs →
      (st.pinEqLList hs us = true ↔ xs = us)
  | [], us, xs, hd => by
    simp only [Store.decodeLList, Option.some.injEq] at hd
    subst hd
    cases us <;> simp [Store.pinEqLList]
  | h :: hs, us, xs, hd => by
    rcases ha : st.decodeL h with _ | x <;> rcases hb : st.decodeLList hs with _ | xs' <;>
      simp [Store.decodeLList, ha, hb, opt2] at hd
    subst hd
    cases us with
    | nil => simp [Store.pinEqLList]
    | cons u us =>
      simp only [Store.pinEqLList, Bool.and_eq_true, pinEqL_iff u ha, pinEqLList_iff hs us hb,
        List.cons.injEq]

/-- What a level list's decode says about its node (proved from M1's definition). -/
theorem decodeLs_view {st : Store} {h : Handle} {xs : List Level} (hd : st.decodeLs h = some xs) :
    ∃ hs, st.viewLs? h = some hs ∧ st.decodeLList hs = some xs := by
  simp only [Store.decodeLs] at hd
  cases hv : st.viewLs? h with
  | none => simp [hv] at hd
  | some hs =>
    simp only [hv] at hd
    split at hd
    · exact ⟨hs, rfl, hd⟩
    · simp at hd

theorem pinEqLs_iff {st : Store} (us : List Level) {h : Handle} {xs : List Level}
    (hd : st.decodeLs h = some xs) : st.pinEqLs h us = true ↔ xs = us := by
  obtain ⟨hs, hv, hl⟩ := decodeLs_view hd
  simp only [Store.pinEqLs, hv]
  exact pinEqLList_iff hs us hl

/-- What a term's decode says about its node (proved from M1's definition). -/
theorem decodeE_view {st : Store} {h : Handle} {x : Expr} (hd : st.decodeE h = some x) :
    ∃ v, st.viewE? h = some v ∧ match x, v with
      | .bvar i, .bvar j => i = j
      | .fvar i t, .fvar j a => i = j ∧ st.decodeE a = some t
      | .sort u, .sort a => st.decodeL a = some u
      | .const n us, .const a b => st.decodeN a = some n ∧ st.decodeLs b = some us
      | .app f y, .app a b => st.decodeE a = some f ∧ st.decodeE b = some y
      | .lam t y, .lam a b => st.decodeE a = some t ∧ st.decodeE b = some y
      | .forallE t y, .forallE a b => st.decodeE a = some t ∧ st.decodeE b = some y
      | .letE t y z, .letE a b c =>
        st.decodeE a = some t ∧ st.decodeE b = some y ∧ st.decodeE c = some z
      | .lit (.natVal n), .natLit m => n = m
      | .lit (.strVal s), .strLit a => a < byteMark ∧ st.decodeS a = some s
      | .lit (.byteArrayVal b), .strLit a => ¬ a < byteMark ∧ st.decodeB (a - byteMark) = some b
      | .proj n i e, .proj a j b => st.decodeN a = some n ∧ i = j ∧ st.decodeE b = some e
      | _, _ => False := by
  rw [Store.decodeE] at hd
  cases hv : st.viewE? h with
  | none => simp [hv] at hd
  | some v =>
    refine ⟨v, rfl, ?_⟩
    cases v with
    | bvar i => simp only [hv, Option.some.injEq] at hd; subst hd; rfl
    | fvar i a =>
      simp only [hv] at hd
      split at hd
      · rcases h1 : st.decodeE a with _ | p <;> simp [h1] at hd
        subst hd; exact ⟨rfl, h1⟩
      · simp at hd
    | sort a =>
      simp only [hv] at hd
      rcases h1 : st.decodeL a with _ | p <;> simp [h1, below] at hd
      obtain ⟨-, rfl⟩ := hd
      exact h1
    | const a b =>
      simp only [hv] at hd
      rcases h1 : st.decodeN a with _ | p <;> rcases h2 : st.decodeLs b with _ | q <;>
        by_cases ha : a < h <;> by_cases hb : b < h <;> simp [h1, h2, below, opt2, ha, hb] at hd
      subst hd; exact ⟨h1, h2⟩
    | app a b =>
      simp only [hv] at hd
      split at hd
      · split at hd
        · rcases h1 : st.decodeE a with _ | p <;> rcases h2 : st.decodeE b with _ | q <;>
            simp [h1, h2, opt2] at hd
          subst hd; exact ⟨h1, h2⟩
        · simp at hd
      · simp at hd
    | lam a b =>
      simp only [hv] at hd
      split at hd
      · split at hd
        · rcases h1 : st.decodeE a with _ | p <;> rcases h2 : st.decodeE b with _ | q <;>
            simp [h1, h2, opt2] at hd
          subst hd; exact ⟨h1, h2⟩
        · simp at hd
      · simp at hd
    | forallE a b =>
      simp only [hv] at hd
      split at hd
      · split at hd
        · rcases h1 : st.decodeE a with _ | p <;> rcases h2 : st.decodeE b with _ | q <;>
            simp [h1, h2, opt2] at hd
          subst hd; exact ⟨h1, h2⟩
        · simp at hd
      · simp at hd
    | letE a b c =>
      simp only [hv] at hd
      split at hd
      · split at hd
        · split at hd
          · rcases h1 : st.decodeE a with _ | p <;> rcases h2 : st.decodeE b with _ | q <;>
              rcases h3 : st.decodeE c with _ | r <;> simp [h1, h2, h3, opt3] at hd
            subst hd; exact ⟨h1, h2, h3⟩
          · simp at hd
        · simp at hd
      · simp at hd
    | natLit m => simp only [hv, Option.some.injEq] at hd; subst hd; rfl
    | strLit a =>
      simp only [hv] at hd
      by_cases hm : a < byteMark
      · rcases h1 : st.decodeS a with _ | p <;> by_cases ha : a < h <;> simp [h1, below, ha, hm] at hd
        subst hd; exact ⟨hm, h1⟩
      · rcases h1 : st.decodeB (a - byteMark) with _ | p <;> by_cases ha : a - byteMark < h <;>
          simp [h1, below, ha, hm] at hd
        subst hd; exact ⟨hm, h1⟩
    | proj a j b =>
      simp only [hv] at hd
      split at hd
      · rcases h1 : st.decodeN a with _ | p <;> rcases h2 : st.decodeE b with _ | q <;>
          by_cases ha : a < h <;> simp [h1, h2, below, opt2, ha] at hd
        subst hd; exact ⟨h1, rfl, h2⟩
      · simp at hd

/-- **The lockstep compare is the decode's equality.** -/
theorem pinEqE_iff {st : Store} :
    ∀ (e : Expr) {h : Handle} {x : Expr}, st.decodeE h = some x → (st.pinEqE h e = true ↔ x = e) := by
  intro e
  induction e with
  | bvar i =>
    intro h x hd
    obtain ⟨v, hv, hm⟩ := decodeE_view hd
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> cases v <;> simp only at hm <;>
      simp only [Store.pinEqE, hv] <;> first | (simp; done) | skip
    subst hm; simp
  | fvar i t ih =>
    intro h x hd
    obtain ⟨v, hv, hm⟩ := decodeE_view hd
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> cases v <;> simp only at hm <;>
      simp only [Store.pinEqE, hv] <;> first | (simp; done) | skip
    obtain ⟨rfl, ha⟩ := hm
    simp only [Bool.and_eq_true, beq_iff_eq, ih ha, Expr.fvar.injEq]
  | sort u =>
    intro h x hd
    obtain ⟨v, hv, hm⟩ := decodeE_view hd
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> cases v <;> simp only at hm <;>
      simp only [Store.pinEqE, hv] <;> first | (simp; done) | skip
    rw [pinEqL_iff u hm, Expr.sort.injEq]
  | const n us =>
    intro h x hd
    obtain ⟨v, hv, hm⟩ := decodeE_view hd
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> cases v <;> simp only at hm <;>
      simp only [Store.pinEqE, hv] <;> first | (simp; done) | skip
    simp only [Bool.and_eq_true, pinEqN_eq hm.1, beq_iff_eq, pinEqLs_iff us hm.2, Expr.const.injEq]
  | app f y ihf ihy =>
    intro h x hd
    obtain ⟨v, hv, hm⟩ := decodeE_view hd
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> cases v <;> simp only at hm <;>
      simp only [Store.pinEqE, hv] <;> first | (simp; done) | skip
    simp only [Bool.and_eq_true, ihf hm.1, ihy hm.2, Expr.app.injEq]
  | lam t y iht ihy =>
    intro h x hd
    obtain ⟨v, hv, hm⟩ := decodeE_view hd
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> cases v <;> simp only at hm <;>
      simp only [Store.pinEqE, hv] <;> first | (simp; done) | skip
    simp only [Bool.and_eq_true, iht hm.1, ihy hm.2, Expr.lam.injEq]
  | forallE t y iht ihy =>
    intro h x hd
    obtain ⟨v, hv, hm⟩ := decodeE_view hd
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> cases v <;> simp only at hm <;>
      simp only [Store.pinEqE, hv] <;> first | (simp; done) | skip
    simp only [Bool.and_eq_true, iht hm.1, ihy hm.2, Expr.forallE.injEq]
  | letE t y z iht ihy ihz =>
    intro h x hd
    obtain ⟨v, hv, hm⟩ := decodeE_view hd
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> cases v <;> simp only at hm <;>
      simp only [Store.pinEqE, hv] <;> first | (simp; done) | skip
    simp only [Bool.and_eq_true, iht hm.1, ihy hm.2.1, ihz hm.2.2, Expr.letE.injEq, and_assoc]
  | lit l =>
    intro h x hd
    obtain ⟨v, hv, hm⟩ := decodeE_view hd
    cases l <;>
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> cases v <;> simp only at hm <;>
      simp only [Store.pinEqE, hv] <;> first | (simp; done) | skip
    · subst hm; simp
    · simp [hm.1, hm.2]
    · simp [hm.1]
    · simp [hm.1]
    · simp [hm.1, hm.2]
  | proj n i e ih =>
    intro h x hd
    obtain ⟨v, hv, hm⟩ := decodeE_view hd
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> cases v <;> simp only at hm <;>
      simp only [Store.pinEqE, hv] <;> first | (simp; done) | skip
    obtain ⟨hn, rfl, he⟩ := hm
    simp only [Bool.and_eq_true, pinEqN_eq hn, beq_iff_eq, ih he, Expr.proj.injEq, and_assoc]

theorem pinEqE_eq {st : Store} {h : Handle} {x : Expr} (hd : st.decodeE h = some x) (e : Expr) :
    st.pinEqE h e = (x == e) := by
  rw [Bool.eq_iff_iff, pinEqE_iff e hd, beq_iff_eq]

/-- **`matchesPinH` is `ConstantVal.matchesPin` on the decode.** -/
theorem matchesPinH_eq {st : Store} {cv : CValH} {v : ConstantVal} (hv : st.decCV cv = some v)
    (pin : ConstantVal) : matchesPinH st cv pin = ConstantVal.matchesPin v pin := by
  obtain ⟨h1, h2, h3⟩ := decCV_iff.mp hv
  rw [Bool.eq_iff_iff]
  simp [matchesPinH, ConstantVal.matchesPin, pinEqN_eq h1, h2, pinEqE_eq h3]

/-- **`beqPH` is `ConstantVal.beqP` on the decode.** -/
theorem beqPH_eq {st : Store} {ty : Handle} {t : Expr} (hd : st.decodeE ty = some t) (n : Name)
    (ps : List Name) (b : ConstantVal) : beqPH st n ps ty b = ConstantVal.beqP ⟨n, ps, t⟩ b := by
  simp only [beqPH, ConstantVal.beqP, pinEqE_eq hd]

/-! ## The lookup by a con-leche name constant -/

/-- **A model lookup and a con-leche lookup agree**: the model's record decodes to con-leche's. -/
def FindRel (st : Store) (o : Option CInfoH) (o' : Option ConstantInfo) : Prop :=
  o.bind st.decCI = o' ∧ ∀ c, o = some c → (st.decCI c).isSome

theorem envV_decode_consts {st : Store} {V : EnvV} {env : Env} (h : V.decode st = some env) :
    (V.ovl ++ V.base.consts.toList.reverse).mapM st.decCI = some env.consts := by
  simp only [EnvV.decode, EnvT.decode, obind_eq_some, Option.pure_def, Option.some.injEq] at h
  obtain ⟨envb, ⟨cs, hcs, ts, hts, rfl⟩, os, ho, rfl⟩ := h
  exact mapM_append_some ho (mapM_reverse_some hcs)

/-- **`findN` is `Env.find?` on the decode** (only the `decode` half of `EnvOKV` is needed). -/
theorem findN_rel {st : Store} {V : EnvV} {env : Env} (h : V.decode st = some env) (N : Name) :
    FindRel st (findN st V N) (env.find? N) := by
  have hm := envV_decode_consts h
  constructor
  · unfold findN Env.find?
    exact find?_mapM (fun c ci hc => by rw [pinEqN_eq (decCI_name hc)]) hm
  · intro c hc
    obtain ⟨ci, hci⟩ := mapM_mem hm c (List.mem_of_find?_eq_some hc)
    simp [hci]

theorem FindRel.isSome {st : Store} {o : Option CInfoH} {o' : Option ConstantInfo}
    (hr : FindRel st o o') : o.isSome = o'.isSome := by
  obtain ⟨hb, hs⟩ := hr
  cases o with
  | none => subst hb; rfl
  | some c =>
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hs c rfl)
    rw [← hb]; simp [hci]

theorem FindRel.some {st : Store} {o : Option CInfoH} {o' : Option ConstantInfo}
    (hr : FindRel st o o') {c : CInfoH} (hc : o = some c) : ∃ ci, st.decCI c = some ci ∧ o' = some ci := by
  obtain ⟨hb, hs⟩ := hr
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hs c hc)
  exact ⟨ci, hci, by rw [← hb, hc]; simp [hci]⟩

theorem FindRel.none {st : Store} {o : Option CInfoH} {o' : Option ConstantInfo}
    (hr : FindRel st o o') (hc : o = none) : o' = none := by
  rw [← hr.1, hc]; rfl

/-! ## con-leche's matches on a found record, as functions (con-leche's own patterns, literals included) -/

def indPin (o : Option ConstantInfo) (pin : ConstantVal) : Bool :=
  match o with
  | some (.indInfo cv _) => ConstantVal.matchesPin cv pin
  | _ => false

def ctorPin22 (o : Option ConstantInfo) (pin : ConstantVal) : Bool :=
  match o with
  | some (.ctorInfo cv 2 2 _) => ConstantVal.matchesPin cv pin
  | _ => false

def ctorPin11 (o : Option ConstantInfo) (pin : ConstantVal) : Bool :=
  match o with
  | some (.ctorInfo cv 1 1 _) => ConstantVal.matchesPin cv pin
  | _ => false

def ctorPin00 (o : Option ConstantInfo) (pin : ConstantVal) : Bool :=
  match o with
  | some (.ctorInfo cv 0 0 _) => ConstantVal.matchesPin cv pin
  | _ => false

def recPin44 (o : Option ConstantInfo) (pin : ConstantVal) : Bool :=
  match o with
  | some (.recInfo cv 4 4 _ _) => ConstantVal.matchesPin cv pin
  | _ => false

def recPin33 (o : Option ConstantInfo) (pin : ConstantVal) : Bool :=
  match o with
  | some (.recInfo cv 3 3 _ _) => ConstantVal.matchesPin cv pin
  | _ => false

def axPin (o : Option ConstantInfo) (pin : ConstantVal) : Bool :=
  match o with
  | some (.axiomInfo cv) => ConstantVal.matchesPin cv pin
  | _ => false

def stdAxiomOkS (find : Name → Option ConstantInfo) (cv : ConstantVal) : Bool :=
  if cv.name = propextName then
    (find eqName).isSome &&
    indPin (find iffName) iffA.toConstantVal &&
    ctorPin22 (find iffIntroName) iffIntroA.toConstantVal &&
    recPin44 (find iffRecName) iffRecA.toConstantVal &&
    ConstantVal.matchesPin cv propextA
  else if cv.name = choiceName then
    indPin (find nonemptyName) nonemptyA.toConstantVal &&
    ctorPin11 (find nonemptyIntroName) nonemptyIntroA.toConstantVal &&
    recPin33 (find nonemptyRecName) nonemptyRecA.toConstantVal &&
    ConstantVal.matchesPin cv choiceA
  else false

theorem stdAxiomOkF_S (fe : FEnv) (cv : ConstantVal) : stdAxiomOkF fe cv = stdAxiomOkS fe.find? cv :=
  rfl

def trustCompilerOkS (find : Name → Option ConstantInfo) (cv : ConstantVal) : Bool :=
  indPin (find trueName) trueCvA &&
  ctorPin00 (find trueIntroName) trueIntroCvA &&
  ConstantVal.matchesPin cv trustCompilerA

theorem trustCompilerOkF_S (fe : FEnv) (cv : ConstantVal) :
    trustCompilerOkF fe cv = trustCompilerOkS fe.find? cv := rfl

theorem reduceStoredOkF_S (fe : FEnv) (c : Name) :
    reduceStoredOkF fe c = axPin (fe.find? c) (reduceOpCvA c) := rfl

def reduceElemOkS (find : Name → Option ConstantInfo) (c : Name) : Bool :=
  if c = reduceNatName then indPin (find natName) natA.toConstantVal
  else indPin (find boolName) boolCvA

theorem reduceElemOkF_S (fe : FEnv) (c : Name) : reduceElemOkF fe c = reduceElemOkS fe.find? c := rfl

def ofReduceAxOkS (find : Name → Option ConstantInfo) (cv : ConstantVal) : Bool :=
  let c := ofReduceOp cv.name
  (find eqName).isSome &&
  reduceElemOkS find c &&
  axPin (find c) (reduceOpCvA c) &&
  ConstantVal.matchesPin cv (ofReducePinA cv.name)

theorem ofReduceAxOkF_S (fe : FEnv) (cv : ConstantVal) :
    ofReduceAxOkF fe cv = ofReduceAxOkS fe.find? cv := rfl

/-! ### The model's shape helpers are con-leche's matches on the decode -/

theorem indPinH_eq {st : Store} {o : Option CInfoH} {o' : Option ConstantInfo} (hr : FindRel st o o')
    (pin : ConstantVal) : indPinH st o pin = indPin o' pin := by
  cases ho : o with
  | none => rw [hr.none ho]; rfl
  | some c =>
    obtain ⟨ci, hci, rfl⟩ := hr.some ho
    have hcs := decCI_some hci
    cases c <;> cases ci <;> simp only at hcs <;> simp only [indPinH, indPin]
    exact matchesPinH_eq hcs.1 pin

theorem axPinH_eq {st : Store} {o : Option CInfoH} {o' : Option ConstantInfo} (hr : FindRel st o o')
    (pin : ConstantVal) : axPinH st o pin = axPin o' pin := by
  cases ho : o with
  | none => rw [hr.none ho]; rfl
  | some c =>
    obtain ⟨ci, hci, rfl⟩ := hr.some ho
    have hcs := decCI_some hci
    cases c <;> cases ci <;> simp only at hcs <;> simp only [axPinH, axPin]
    exact matchesPinH_eq hcs pin

theorem ctorPin22_some (v : ConstantVal) (a b : Nat) (T : Name) (pin : ConstantVal) :
    ctorPin22 (some (.ctorInfo v a b T)) pin = (a == 2 && b == 2 && ConstantVal.matchesPin v pin) := by
  unfold ctorPin22; split
  · next heq =>
    simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq; simp
  · next hne =>
    by_cases h1 : a = 2
    · by_cases h2 : b = 2
      · subst h1 h2; exact absurd rfl (hne v T)
      · simp [h2]
    · simp [h1]

theorem ctorPinH_22 {st : Store} {o : Option CInfoH} {o' : Option ConstantInfo} (hr : FindRel st o o')
    (pin : ConstantVal) : ctorPinH st 2 2 o pin = ctorPin22 o' pin := by
  cases ho : o with
  | none => rw [hr.none ho]; rfl
  | some c =>
    obtain ⟨ci, hci, rfl⟩ := hr.some ho
    have hcs := decCI_some hci
    cases c <;> cases ci <;> simp only at hcs <;> simp only [ctorPinH, ctorPin22_some] <;>
      first | rfl | skip
    obtain ⟨hv, rfl, rfl, _⟩ := hcs
    rw [matchesPinH_eq hv]

theorem ctorPin11_some (v : ConstantVal) (a b : Nat) (T : Name) (pin : ConstantVal) :
    ctorPin11 (some (.ctorInfo v a b T)) pin = (a == 1 && b == 1 && ConstantVal.matchesPin v pin) := by
  unfold ctorPin11; split
  · next heq =>
    simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq; simp
  · next hne =>
    by_cases h1 : a = 1
    · by_cases h2 : b = 1
      · subst h1 h2; exact absurd rfl (hne v T)
      · simp [h2]
    · simp [h1]

theorem ctorPinH_11 {st : Store} {o : Option CInfoH} {o' : Option ConstantInfo} (hr : FindRel st o o')
    (pin : ConstantVal) : ctorPinH st 1 1 o pin = ctorPin11 o' pin := by
  cases ho : o with
  | none => rw [hr.none ho]; rfl
  | some c =>
    obtain ⟨ci, hci, rfl⟩ := hr.some ho
    have hcs := decCI_some hci
    cases c <;> cases ci <;> simp only at hcs <;> simp only [ctorPinH, ctorPin11_some] <;>
      first | rfl | skip
    obtain ⟨hv, rfl, rfl, _⟩ := hcs
    rw [matchesPinH_eq hv]

theorem ctorPin00_some (v : ConstantVal) (a b : Nat) (T : Name) (pin : ConstantVal) :
    ctorPin00 (some (.ctorInfo v a b T)) pin = (a == 0 && b == 0 && ConstantVal.matchesPin v pin) := by
  unfold ctorPin00; split
  · next heq =>
    simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq; simp
  · next hne =>
    by_cases h1 : a = 0
    · by_cases h2 : b = 0
      · subst h1 h2; exact absurd rfl (hne v T)
      · simp [h2]
    · simp [h1]

theorem ctorPinH_00 {st : Store} {o : Option CInfoH} {o' : Option ConstantInfo} (hr : FindRel st o o')
    (pin : ConstantVal) : ctorPinH st 0 0 o pin = ctorPin00 o' pin := by
  cases ho : o with
  | none => rw [hr.none ho]; rfl
  | some c =>
    obtain ⟨ci, hci, rfl⟩ := hr.some ho
    have hcs := decCI_some hci
    cases c <;> cases ci <;> simp only at hcs <;> simp only [ctorPinH, ctorPin00_some] <;>
      first | rfl | skip
    obtain ⟨hv, rfl, rfl, _⟩ := hcs
    rw [matchesPinH_eq hv]

theorem recPin44_some (v : ConstantVal) (a b : Nat) (k : Bool) (rs : List RecRule) (pin : ConstantVal) :
    recPin44 (some (.recInfo v a b k rs)) pin = (a == 4 && b == 4 && ConstantVal.matchesPin v pin) := by
  unfold recPin44; split
  · next heq =>
    simp only [Option.some.injEq, ConstantInfo.recInfo.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq; simp
  · next hne =>
    by_cases h1 : a = 4
    · by_cases h2 : b = 4
      · subst h1 h2; exact absurd rfl (hne v k rs)
      · simp [h2]
    · simp [h1]

theorem recPinH_44 {st : Store} {o : Option CInfoH} {o' : Option ConstantInfo} (hr : FindRel st o o')
    (pin : ConstantVal) : recPinH st 4 4 o pin = recPin44 o' pin := by
  cases ho : o with
  | none => rw [hr.none ho]; rfl
  | some c =>
    obtain ⟨ci, hci, rfl⟩ := hr.some ho
    have hcs := decCI_some hci
    cases c <;> cases ci <;> simp only at hcs <;> simp only [recPinH, recPin44_some] <;>
      first | rfl | skip
    obtain ⟨hv, rfl, rfl, _⟩ := hcs
    rw [matchesPinH_eq hv]

theorem recPin33_some (v : ConstantVal) (a b : Nat) (k : Bool) (rs : List RecRule) (pin : ConstantVal) :
    recPin33 (some (.recInfo v a b k rs)) pin = (a == 3 && b == 3 && ConstantVal.matchesPin v pin) := by
  unfold recPin33; split
  · next heq =>
    simp only [Option.some.injEq, ConstantInfo.recInfo.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq; simp
  · next hne =>
    by_cases h1 : a = 3
    · by_cases h2 : b = 3
      · subst h1 h2; exact absurd rfl (hne v k rs)
      · simp [h2]
    · simp [h1]

theorem recPinH_33 {st : Store} {o : Option CInfoH} {o' : Option ConstantInfo} (hr : FindRel st o o')
    (pin : ConstantVal) : recPinH st 3 3 o pin = recPin33 o' pin := by
  cases ho : o with
  | none => rw [hr.none ho]; rfl
  | some c =>
    obtain ⟨ci, hci, rfl⟩ := hr.some ho
    have hcs := decCI_some hci
    cases c <;> cases ci <;> simp only at hcs <;> simp only [recPinH, recPin33_some] <;>
      first | rfl | skip
    obtain ⟨hv, rfl, rfl, _⟩ := hcs
    rw [matchesPinH_eq hv]

/-! ### The shape helpers at a `findN` lookup (forms for `simp`) -/

section AtFind

variable {st : Store} {V : EnvV} {env : Env} (hV : V.decode st = some env)
include hV

theorem findN_isSome (N : Name) : (findN st V N).isSome = (env.find? N).isSome :=
  (findN_rel hV N).isSome

theorem indPinH_findN (N : Name) (pin : ConstantVal) :
    indPinH st (findN st V N) pin = indPin (env.find? N) pin := indPinH_eq (findN_rel hV N) pin

theorem axPinH_findN (N : Name) (pin : ConstantVal) :
    axPinH st (findN st V N) pin = axPin (env.find? N) pin := axPinH_eq (findN_rel hV N) pin

theorem ctorPinH_22_findN (N : Name) (pin : ConstantVal) :
    ctorPinH st 2 2 (findN st V N) pin = ctorPin22 (env.find? N) pin := ctorPinH_22 (findN_rel hV N) pin

theorem ctorPinH_11_findN (N : Name) (pin : ConstantVal) :
    ctorPinH st 1 1 (findN st V N) pin = ctorPin11 (env.find? N) pin := ctorPinH_11 (findN_rel hV N) pin

theorem ctorPinH_00_findN (N : Name) (pin : ConstantVal) :
    ctorPinH st 0 0 (findN st V N) pin = ctorPin00 (env.find? N) pin := ctorPinH_00 (findN_rel hV N) pin

theorem recPinH_44_findN (N : Name) (pin : ConstantVal) :
    recPinH st 4 4 (findN st V N) pin = recPin44 (env.find? N) pin := recPinH_44 (findN_rel hV N) pin

theorem recPinH_33_findN (N : Name) (pin : ConstantVal) :
    recPinH st 3 3 (findN st V N) pin = recPin33 (env.find? N) pin := recPinH_33 (findN_rel hV N) pin

end AtFind

/-! ## 4. The pinned axioms: the links -/

theorem stdAxiomOkH_S {st : Store} {V : EnvV} {env : Env} {cv : CValH} {v : ConstantVal}
    (hV : V.decode st = some env) (hv : st.decCV cv = some v) :
    stdAxiomOkH st V cv = stdAxiomOkS env.find? v := by
  have hn := (decCV_iff.mp hv).1
  simp only [stdAxiomOkH, stdAxiomOkS, pinEqN_eq hn, findN_isSome hV, indPinH_findN hV,
    ctorPinH_22_findN hV, recPinH_44_findN hV, ctorPinH_11_findN hV, recPinH_33_findN hV,
    matchesPinH_eq hv, beq_iff_eq]

/-- **LINK `stdAxiomOkH`**: on a view that denotes `env` and an index `fe` that reads `env`, the model's
value is con-leche's `stdAxiomOkF fe` on the decode. -/
theorem stdAxiomOkH_eq {st : Store} {V : EnvV} {env : Env} {fe : FEnv} {cv : CValH} {v : ConstantVal}
    (hV : EnvOKV st V env) (hfe : fe.find? = env.find?) (hv : st.decCV cv = some v) :
    stdAxiomOkH st V cv = stdAxiomOkF fe v := by
  rw [stdAxiomOkF_S, hfe, stdAxiomOkH_S hV.decode hv]

/-- The same at the pure check (`stdAxiomOk env`, the one `checkDeclKind` calls). -/
theorem stdAxiomOkH_eq_pure {st : Store} {V : EnvV} {env : Env} {cv : CValH} {v : ConstantVal}
    (hV : EnvOKV st V env) (hv : st.decCV cv = some v) : stdAxiomOkH st V cv = stdAxiomOk env v := by
  rw [← stdAxiomOkF_eq, stdAxiomOkH_eq hV (mkFEnv_find?_fun env) hv]

/-- **LINK `trustCompilerOkH`.** -/
theorem trustCompilerOkH_eq {st : Store} {V : EnvV} {env : Env} {fe : FEnv} {cv : CValH}
    {v : ConstantVal} (hV : EnvOKV st V env) (hfe : fe.find? = env.find?) (hv : st.decCV cv = some v) :
    trustCompilerOkH st V cv = trustCompilerOkF fe v := by
  rw [trustCompilerOkF_S, hfe]
  simp only [trustCompilerOkH, trustCompilerOkS, indPinH_findN hV.decode, ctorPinH_00_findN hV.decode,
    matchesPinH_eq hv]

theorem trustCompilerOkH_eq_pure {st : Store} {V : EnvV} {env : Env} {cv : CValH} {v : ConstantVal}
    (hV : EnvOKV st V env) (hv : st.decCV cv = some v) :
    trustCompilerOkH st V cv = trustCompilerOk env v := by
  rw [← trustCompilerOkF_eq, trustCompilerOkH_eq hV (mkFEnv_find?_fun env) hv]

/-- **LINK `reduceStoredOkH`** (no decode hypothesis: the argument is a con-leche name). -/
theorem reduceStoredOkH_eq {st : Store} {V : EnvV} {env : Env} {fe : FEnv} (c : Name)
    (hV : EnvOKV st V env) (hfe : fe.find? = env.find?) :
    reduceStoredOkH st V c = reduceStoredOkF fe c := by
  rw [reduceStoredOkF_S, hfe]
  exact axPinH_findN hV.decode c _

theorem reduceStoredOkH_eq_pure {st : Store} {V : EnvV} {env : Env} (c : Name)
    (hV : EnvOKV st V env) : reduceStoredOkH st V c = reduceStoredOk env c := by
  rw [← reduceStoredOkF_eq, reduceStoredOkH_eq c hV (mkFEnv_find?_fun env)]

theorem reduceElemOkH_S {st : Store} {V : EnvV} {env : Env} (c : Name) (hV : V.decode st = some env) :
    reduceElemOkH st V c = reduceElemOkS env.find? c := by
  simp only [reduceElemOkH, reduceElemOkS, indPinH_findN hV]

/-- **LINK `reduceElemOkH`.** -/
theorem reduceElemOkH_eq {st : Store} {V : EnvV} {env : Env} {fe : FEnv} (c : Name)
    (hV : EnvOKV st V env) (hfe : fe.find? = env.find?) :
    reduceElemOkH st V c = reduceElemOkF fe c := by
  rw [reduceElemOkF_S, hfe, reduceElemOkH_S c hV.decode]

theorem reduceElemOkH_eq_pure {st : Store} {V : EnvV} {env : Env} (c : Name)
    (hV : EnvOKV st V env) : reduceElemOkH st V c = reduceElemOk env c := by
  rw [← reduceElemOkF_eq, reduceElemOkH_eq c hV (mkFEnv_find?_fun env)]

/-- **LINK `ofReduceAxOkH`.** -/
theorem ofReduceAxOkH_eq {st : Store} {V : EnvV} {env : Env} {fe : FEnv} {cv : CValH} {v : ConstantVal}
    (hV : EnvOKV st V env) (hfe : fe.find? = env.find?) (hv : st.decCV cv = some v) :
    ofReduceAxOkH st V cv = ofReduceAxOkF fe v := by
  rw [ofReduceAxOkF_S, hfe]
  have hn := (decCV_iff.mp hv).1
  simp only [ofReduceAxOkH, ofReduceAxOkS, pinEqN_eq hn, findN_isSome hV.decode,
    reduceElemOkH_S _ hV.decode, reduceStoredOkH, axPinH_findN hV.decode, matchesPinH_eq hv,
    ofReduceOp, ofReducePinA]
  by_cases h : v.name = ofReduceNatName <;> simp [h]

theorem ofReduceAxOkH_eq_pure {st : Store} {V : EnvV} {env : Env} {cv : CValH} {v : ConstantVal}
    (hV : EnvOKV st V env) (hv : st.decCV cv = some v) :
    ofReduceAxOkH st V cv = ofReduceAxOk env v := by
  rw [← ofReduceAxOkF_eq, ofReduceAxOkH_eq hV (mkFEnv_find?_fun env) hv]

/-! ## 2-3. The reserved names, the literal shapes: the links -/

/-- `basisNameHit` reads only the members' names. -/
theorem basisNameHit_eq (blk : List ConstantInfo) :
    basisNameHit blk = basisNameHitN (blk.map ConstantInfo.name) := rfl

/-- **LINK `basisNamesOkH`**: on a record that decodes, the model never gives up and answers con-leche's
`basisNamesOk` on the decode. -/
theorem basisNamesOkH_eq {st : Store} {d : DeclH} {D : Declaration} (hd : st.decD d = some D) :
    basisNamesOkH st d = some (basisNamesOk D) := by
  cases d with
  | indDecl block nP =>
    simp only [Store.decD, obind_eq_some, Option.pure_def, Option.some.injEq] at hd
    obtain ⟨blk, hb, rfl⟩ := hd
    simp only [basisNamesOkH, blockNames_of hb, basisNamesOk, basisNameHit_eq]
    cases hk : basisNameHitN (blk.map ConstantInfo.name) <;>
      simp [hk, hb, List.all_map, Function.comp_def]
  | axiomDecl cv | defnDecl cv _ _ | thmDecl cv _ | opaqueDecl cv _ | quotDecl _ cv =>
    simp only [Store.decD, obind_eq_some, Option.pure_def, Option.some.injEq] at hd
    first
      | (obtain ⟨v, hv, rfl⟩ := hd
         simp [basisNamesOkH, basisNamesOk, (decCV_iff.mp hv).1])
      | (obtain ⟨v, hv, x, hx, rfl⟩ := hd
         simp [basisNamesOkH, basisNamesOk, (decCV_iff.mp hv).1])

/-- **LINK `litShapeOkH`**: on a value that decodes, the model never gives up and answers con-leche's
`litShapeOk (.axiomInfo v)`. -/
theorem litShapeOkH_eq {st : Store} {cv : CValH} {v : ConstantVal} (hv : st.decCV cv = some v) :
    litShapeOkH st cv = some (litShapeOk (.axiomInfo v)) := by
  have hn := (decCV_iff.mp hv).1
  by_cases hl : litName v.name = true
  · simp [litShapeOkH, hn, hl, hv]
  · simp only [litShapeOkH, hn, obind_some, hl]
    simp only [litName, Bool.or_eq_true, beq_iff_eq, not_or] at hl
    simp [litShapeOk, ConstantInfo.name, ConstantInfo.toConstantVal, hl]

/-! ## 5. The quotient package: the links -/

theorem quotPinHitAtH_eq {st : Store} {cv : CValH} {v : ConstantVal} (hv : st.decCV cv = some v)
    (pin : ConstantInfo) : quotPinHitAtH st pin cv = some (quotPinHitAt pin v) := by
  obtain ⟨h1, h2, h3⟩ := decCV_iff.mp hv
  simp [quotPinHitAtH, quotPinHitAt, h1, h2, beqPH_eq h3]

theorem quotLiftedH_eq {st : Store} {cv : CValH} {v : ConstantVal} (hv : st.decCV cv = some v)
    (k : QuotKind) : quotLiftedH st k cv = some (quotLifted k v) := by
  cases k <;> simp [quotLiftedH, quotLifted, quotPinHitAtH_eq hv]

/-- **LINK `quotPinHitH`**: on a value that decodes, never gives up, and is con-leche's `quotPinHit`. -/
theorem quotPinHitH_eq {st : Store} {cv : CValH} {v : ConstantVal} (hv : st.decCV cv = some v)
    (k : QuotKind) : quotPinHitH st k cv = some (quotPinHit k v) := by
  simp [quotPinHitH, quotPinHit, quotLiftedH_eq hv, quotPinHitAtH_eq hv]

/-- **LINK `quotPredsOkH`**: con-leche's `quotPredsOk` at the lookup of the environment the view denotes. -/
theorem quotPredsOkH_eq {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) (k : QuotKind) :
    quotPredsOkH st V k = quotPredsOk env.find? k := by
  cases k <;> simp only [quotPredsOkH, quotPredsOk, findN_isSome hV.decode]

theorem quotStoredLiftedH_eq {st : Store} {V : EnvV} {env : Env} (hV : V.decode st = some env) :
    quotStoredLiftedH st V = some (quotStoredLifted env.find?) := by
  have hr := findN_rel hV quotName
  unfold quotStoredLiftedH quotStoredLifted
  cases ho : findN st V quotName with
  | none => rw [hr.none ho]
  | some c =>
    obtain ⟨ci, hci, he⟩ := hr.some ho
    rw [he]
    obtain ⟨h1, h2, h3⟩ := decCV_iff.mp (decCI_cv hci)
    simp [h1, h2, beqPH_eq h3]

/-- **LINK `quotFormOkH`.** -/
theorem quotFormOkH_eq {st : Store} {V : EnvV} {env : Env} {cv : CValH} {v : ConstantVal}
    (hV : EnvOKV st V env) (hv : st.decCV cv = some v) (k : QuotKind) :
    quotFormOkH st V k cv = some (quotFormOk env.find? k v) := by
  cases k <;> simp [quotFormOkH, quotFormOk, quotStoredLiftedH_eq hV.decode, quotLiftedH_eq hv]

/-! ## The tree interns: the store only grows, `WF` is kept, the result decodes to the input -/

/-- The generic list intern. -/
theorem internListT_spec {α β : Type} {f : Store → α → Option (β × Store)} {dec : Store → β → Option α}
    (hf : ∀ {st st' : Store} {a : α} {b : β}, st.WF → f st a = some (b, st') →
      st'.WF ∧ Ext st st' ∧ dec st' b = some a)
    (hmono : ∀ {st st' : Store} {b : β} {a : α}, Ext st st' → dec st b = some a → dec st' b = some a) :
    ∀ {l : List α} {st st' : Store} {bs : List β}, st.WF → internListT f st l = some (bs, st') →
      st'.WF ∧ Ext st st' ∧ bs.mapM (dec st') = some l
  | [], st, st', bs, hw, hi => by
    simp only [internListT, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨hw, Ext.refl _, rfl⟩
  | a :: l, st, st', bs, hw, hi => by
    simp only [internListT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨b, st₁, h1, bs', st₂, h2, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := hf hw h1
    obtain ⟨w2, x2, d2⟩ := internListT_spec hf hmono w1 h2
    exact ⟨w2, Ext.trans x1 x2, mapM_cons_some.mpr ⟨a, l, hmono x2 d1, d2, rfl⟩⟩

/-- **LINK `internNameT`.** -/
theorem internNameT_spec : ∀ (n : Name) {st st' : Store} {h : Handle}, st.WF →
    internNameT st n = some (h, st') → st'.WF ∧ Ext st st' ∧ st'.decodeN h = some n
  | .anonymous, st, st', h, hw, hi => by
    simp only [internNameT] at hi
    exact mkNAnon_spec hw hi
  | .str p s, st, st', h, hw, hi => by
    simp only [internNameT, obind_eq_some, Prod.exists] at hi
    obtain ⟨ph, st₁, h1, sh, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internNameT_spec p hw h1
    obtain ⟨w2, x2, d2⟩ := internS_spec w1 h2
    obtain ⟨w3, x3, d3⟩ := mkNStr_spec w2 (decodeN_ext x2 d1) d2 h3
    exact ⟨w3, Ext.trans (Ext.trans x1 x2) x3, d3⟩
  | .num p k, st, st', h, hw, hi => by
    simp only [internNameT, obind_eq_some, Prod.exists] at hi
    obtain ⟨ph, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internNameT_spec p hw h1
    obtain ⟨w2, x2, d2⟩ := mkNNum_spec w1 d1 h2
    exact ⟨w2, Ext.trans x1 x2, d2⟩

/-- **LINK `internLevelT`.** -/
theorem internLevelT_spec : ∀ (u : Level) {st st' : Store} {h : Handle}, st.WF →
    internLevelT st u = some (h, st') → st'.WF ∧ Ext st st' ∧ st'.decodeL h = some u
  | .zero, st, st', h, hw, hi => by
    simp only [internLevelT] at hi
    exact mkLZero_spec hw hi
  | .succ u, st, st', h, hw, hi => by
    simp only [internLevelT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internLevelT_spec u hw h1
    obtain ⟨w2, x2, d2⟩ := mkLSucc_spec w1 d1 h2
    exact ⟨w2, Ext.trans x1 x2, d2⟩
  | .max u v, st, st', h, hw, hi => by
    simp only [internLevelT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internLevelT_spec u hw h1
    obtain ⟨w2, x2, d2⟩ := internLevelT_spec v w1 h2
    obtain ⟨w3, x3, d3⟩ := mkLMax_spec w2 (decodeL_ext x2 d1) d2 h3
    exact ⟨w3, Ext.trans (Ext.trans x1 x2) x3, d3⟩
  | .imax u v, st, st', h, hw, hi => by
    simp only [internLevelT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internLevelT_spec u hw h1
    obtain ⟨w2, x2, d2⟩ := internLevelT_spec v w1 h2
    obtain ⟨w3, x3, d3⟩ := mkLIMax_spec w2 (decodeL_ext x2 d1) d2 h3
    exact ⟨w3, Ext.trans (Ext.trans x1 x2) x3, d3⟩
  | .param n, st, st', h, hw, hi => by
    simp only [internLevelT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internNameT_spec n hw h1
    obtain ⟨w2, x2, d2⟩ := mkLParam_spec w1 d1 h2
    exact ⟨w2, Ext.trans x1 x2, d2⟩

theorem decodeLList_of_mapM {st : Store} :
    ∀ {hs : List Handle} {us : List Level}, hs.mapM st.decodeL = some us → st.decodeLList hs = some us
  | [], us, h => by rw [mapM_nil_some.mp h]; rfl
  | x :: hs, us, h => by
    obtain ⟨b, bs, hx, hl, rfl⟩ := mapM_cons_some.mp h
    simp [Store.decodeLList, hx, decodeLList_of_mapM hl, opt2]

/-- **LINK `internLsT`.** -/
theorem internLsT_spec {st st' : Store} {us : List Level} {h : Handle} (hw : st.WF)
    (hi : internLsT st us = some (h, st')) : st'.WF ∧ Ext st st' ∧ st'.decodeLs h = some us := by
  simp only [internLsT, obind_eq_some, Prod.exists] at hi
  obtain ⟨hs, st₁, h1, h2⟩ := hi
  obtain ⟨w1, x1, d1⟩ := internListT_spec (dec := fun st h => st.decodeL h)
    (fun hw hi => internLevelT_spec _ hw hi) (fun hx hd => decodeL_ext hx hd) hw h1
  obtain ⟨w2, x2, d2⟩ := internLs_spec w1 (decodeLList_of_mapM d1) h2
  exact ⟨w2, Ext.trans x1 x2, d2⟩

/-- **LINK `internExprT`**: under `WF`, an accepted tree intern keeps `WF`, only grows the store, and the
returned handle decodes to the input term. -/
theorem internExprT_spec : ∀ (e : Expr) {st st' : Store} {h : Handle}, st.WF →
    internExprT st e = some (h, st') → st'.WF ∧ Ext st st' ∧ st'.decodeE h = some e
  | .bvar i, st, st', h, hw, hi => by
    simp only [internExprT] at hi
    exact mkBVar_spec hw hi
  | .fvar i t, st, st', h, hw, hi => by
    simp only [internExprT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internExprT_spec t hw h1
    obtain ⟨w2, x2, d2⟩ := mkFVar_spec w1 d1 h2
    exact ⟨w2, Ext.trans x1 x2, d2⟩
  | .sort u, st, st', h, hw, hi => by
    simp only [internExprT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internLevelT_spec u hw h1
    obtain ⟨w2, x2, d2⟩ := mkSort_spec w1 d1 h2
    exact ⟨w2, Ext.trans x1 x2, d2⟩
  | .const n us, st, st', h, hw, hi => by
    simp only [internExprT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internNameT_spec n hw h1
    obtain ⟨w2, x2, d2⟩ := internLsT_spec w1 h2
    obtain ⟨w3, x3, d3⟩ := mkConst_spec w2 (decodeN_ext x2 d1) d2 h3
    exact ⟨w3, Ext.trans (Ext.trans x1 x2) x3, d3⟩
  | .app f y, st, st', h, hw, hi => by
    simp only [internExprT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internExprT_spec f hw h1
    obtain ⟨w2, x2, d2⟩ := internExprT_spec y w1 h2
    obtain ⟨w3, x3, d3⟩ := mkApp_spec w2 (decodeE_ext x2 d1) d2 h3
    exact ⟨w3, Ext.trans (Ext.trans x1 x2) x3, d3⟩
  | .lam t y, st, st', h, hw, hi => by
    simp only [internExprT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internExprT_spec t hw h1
    obtain ⟨w2, x2, d2⟩ := internExprT_spec y w1 h2
    obtain ⟨w3, x3, d3⟩ := mkLam_spec w2 (decodeE_ext x2 d1) d2 h3
    exact ⟨w3, Ext.trans (Ext.trans x1 x2) x3, d3⟩
  | .forallE t y, st, st', h, hw, hi => by
    simp only [internExprT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internExprT_spec t hw h1
    obtain ⟨w2, x2, d2⟩ := internExprT_spec y w1 h2
    obtain ⟨w3, x3, d3⟩ := mkForallE_spec w2 (decodeE_ext x2 d1) d2 h3
    exact ⟨w3, Ext.trans (Ext.trans x1 x2) x3, d3⟩
  | .letE t y z, st, st', h, hw, hi => by
    simp only [internExprT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, c, st₃, h3, h4⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internExprT_spec t hw h1
    obtain ⟨w2, x2, d2⟩ := internExprT_spec y w1 h2
    obtain ⟨w3, x3, d3⟩ := internExprT_spec z w2 h3
    obtain ⟨w4, x4, d4⟩ :=
      mkLetE_spec w3 (decodeE_ext x3 (decodeE_ext x2 d1)) (decodeE_ext x3 d2) d3 h4
    exact ⟨w4, Ext.trans (Ext.trans (Ext.trans x1 x2) x3) x4, d4⟩
  | .lit (.natVal v), st, st', h, hw, hi => by
    simp only [internExprT] at hi
    exact mkNatLit_spec hw hi
  | .lit (.strVal s), st, st', h, hw, hi => by
    simp only [internExprT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internS_spec hw h1
    obtain ⟨w2, x2, d2⟩ := mkStrLit_spec w1 d1 h2
    exact ⟨w2, Ext.trans x1 x2, d2⟩
  | .lit (.byteArrayVal b), st, st', h, hw, hi => by
    simp only [internExprT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, h2⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internB_spec hw h1
    obtain ⟨w2, x2, d2⟩ := mkByteLit_spec w1 d1 h2
    exact ⟨w2, Ext.trans x1 x2, d2⟩
  | .proj n i e, st, st', h, hw, hi => by
    simp only [internExprT, obind_eq_some, Prod.exists] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, h3⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internNameT_spec n hw h1
    obtain ⟨w2, x2, d2⟩ := internExprT_spec e w1 h2
    obtain ⟨w3, x3, d3⟩ := mkProj_spec w2 (decodeN_ext x2 d1) d2 h3
    exact ⟨w3, Ext.trans (Ext.trans x1 x2) x3, d3⟩

theorem internNamesT_spec {st st' : Store} {ns : List Name} {hs : List Handle} (hw : st.WF)
    (hi : internListT internNameT st ns = some (hs, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decNs hs = some ns :=
  internListT_spec (dec := fun st h => st.decodeN h) (fun hw hi => internNameT_spec _ hw hi)
    (fun hx hd => decodeN_ext hx hd) hw hi

theorem internCVT_spec {st st' : Store} {cv : ConstantVal} {c : CValH} (hw : st.WF)
    (hi : internCVT st cv = some (c, st')) : st'.WF ∧ Ext st st' ∧ st'.decCV c = some cv := by
  simp only [internCVT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at hi
  obtain ⟨n, st₁, h1, ps, st₂, h2, t, st₃, h3, rfl, rfl⟩ := hi
  obtain ⟨w1, x1, d1⟩ := internNameT_spec _ hw h1
  obtain ⟨w2, x2, d2⟩ := internNamesT_spec w1 h2
  obtain ⟨w3, x3, d3⟩ := internExprT_spec _ w2 h3
  exact ⟨w3, Ext.trans (Ext.trans x1 x2) x3,
    decCV_iff.mpr ⟨decodeN_ext x3 (decodeN_ext x2 d1), decNs_ext x3 d2, d3⟩⟩

theorem internFireT_spec {st st' : Store} {F : RecRuleFire} {f : RecRuleFireH} (hw : st.WF)
    (hi : internFireT st F = some (f, st')) : st'.WF ∧ Ext st st' ∧ st'.decFire f = some F := by
  cases F with
  | plain =>
    simp only [internFireT, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨hw, Ext.refl _, rfl⟩
  | nested lv ps =>
    simp only [internFireT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internListT_spec (dec := fun st h => st.decodeL h)
      (fun hw hi => internLevelT_spec _ hw hi) (fun hx hd => decodeL_ext hx hd) hw h1
    obtain ⟨w2, x2, d2⟩ := internListT_spec (dec := fun st h => st.decodeE h)
      (fun hw hi => internExprT_spec _ hw hi) (fun hx hd => decodeE_ext hx hd) w1 h2
    refine ⟨w2, Ext.trans x1 x2, ?_⟩
    have e1 : st₂.decLs a = some lv := decLs_ext x2 d1
    have e2 : st₂.decEs b = some ps := d2
    simp [Store.decFire, e1, e2]
  | levels lv =>
    simp only [internFireT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internListT_spec (dec := fun st h => st.decodeL h)
      (fun hw hi => internLevelT_spec _ hw hi) (fun hx hd => decodeL_ext hx hd) hw h1
    refine ⟨w1, x1, ?_⟩
    have e1 : st₁.decLs a = some lv := d1
    simp [Store.decFire, e1]

theorem internRuleT_spec {st st' : Store} {R : RecRule} {r : RecRuleH} (hw : st.WF)
    (hi : internRuleT st R = some (r, st')) : st'.WF ∧ Ext st st' ∧ st'.decRule r = some R := by
  simp only [internRuleT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at hi
  obtain ⟨c, st₁, h1, f, st₂, h2, x, st₃, h3, rfl, rfl⟩ := hi
  obtain ⟨w1, x1, d1⟩ := internNameT_spec _ hw h1
  obtain ⟨w2, x2, d2⟩ := internFireT_spec w1 h2
  obtain ⟨w3, x3, d3⟩ := internExprT_spec _ w2 h3
  refine ⟨w3, Ext.trans (Ext.trans x1 x2) x3, ?_⟩
  simp [Store.decRule, decodeN_ext x3 (decodeN_ext x2 d1), decFire_ext x3 d2, d3]

theorem internCapsT_spec {st st' : Store} {C : IndCaps} {c : IndCapsH} (hw : st.WF)
    (hi : internCapsT st C = some (c, st')) : st'.WF ∧ Ext st st' ∧ st'.decCaps c = some C := by
  simp only [internCapsT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at hi
  obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
  obtain ⟨w1, x1, d1⟩ := internNamesT_spec hw h1
  obtain ⟨w2, x2, d2⟩ := internNamesT_spec w1 h2
  refine ⟨w2, Ext.trans x1 x2, ?_⟩
  simp [Store.decCaps, decNs_ext x2 d1, d2]

/-- **LINK `internCIT`**: under `WF`, an accepted intern of a constant record keeps `WF`, only grows the
store, and the returned record decodes to the input record. -/
theorem internCIT_spec {st st' : Store} {ci : ConstantInfo} {c : CInfoH} (hw : st.WF)
    (hi : internCIT st ci = some (c, st')) : st'.WF ∧ Ext st st' ∧ st'.decCI c = some ci := by
  cases ci with
  | axiomInfo v =>
    simp only [internCIT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internCVT_spec hw h1
    exact ⟨w1, x1, by simp [Store.decCI, d1]⟩
  | defnInfo v x hh =>
    simp only [internCIT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internCVT_spec hw h1
    obtain ⟨w2, x2, d2⟩ := internExprT_spec _ w1 h2
    exact ⟨w2, Ext.trans x1 x2, by simp [Store.decCI, decCV_ext x2 d1, d2]⟩
  | thmInfo v =>
    simp only [internCIT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internCVT_spec hw h1
    exact ⟨w1, x1, by simp [Store.decCI, d1]⟩
  | indInfo v k =>
    simp only [internCIT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internCVT_spec hw h1
    obtain ⟨w2, x2, d2⟩ := internCapsT_spec w1 h2
    exact ⟨w2, Ext.trans x1 x2, by simp [Store.decCI, decCV_ext x2 d1, d2]⟩
  | ctorInfo v nP nF T =>
    simp only [internCIT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internCVT_spec hw h1
    obtain ⟨w2, x2, d2⟩ := internNameT_spec _ w1 h2
    exact ⟨w2, Ext.trans x1 x2, by simp [Store.decCI, decCV_ext x2 d1, d2]⟩
  | recInfo v mI rP isK rs =>
    simp only [internCIT, obind_eq_some, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨a, st₁, h1, b, st₂, h2, rfl, rfl⟩ := hi
    obtain ⟨w1, x1, d1⟩ := internCVT_spec hw h1
    obtain ⟨w2, x2, d2⟩ := internListT_spec (dec := fun st r => st.decRule r)
      (fun hw hi => internRuleT_spec hw hi) (fun hx hd => decRule_ext hx hd) w1 h2
    have e2 : b.mapM st₂.decRule = some rs := d2
    exact ⟨w2, Ext.trans x1 x2, by simp [Store.decCI, decCV_ext x2 d1, e2]⟩

/-- **LINK `quotAtH`**: under `WF`, an accepted `quotAtH` keeps `WF` and only grows the store, and on a
record whose value decodes to `v` the interned record decodes to con-leche's `quotAt k v`. -/
theorem quotAtH_spec {st st' : Store} {k : QuotKind} {cv : CValH} {c : CInfoH} (hw : st.WF)
    (hq : quotAtH st k cv = some (c, st')) :
    st'.WF ∧ Ext st st' ∧ ∀ {v : ConstantVal}, st.decCV cv = some v → st'.decCI c = some (quotAt k v) := by
  simp only [quotAtH, obind_eq_some] at hq
  obtain ⟨b, hb, ps, hps, hi⟩ := hq
  obtain ⟨w, x, d⟩ := internCIT_spec hw hi
  refine ⟨w, x, fun {v} hv => ?_⟩
  rw [quotLiftedH_eq hv, Option.some.injEq] at hb
  rw [(decCV_iff.mp hv).2.1, Option.some.injEq] at hps
  subst hb hps
  exact d

end ConLecheX86.Link
