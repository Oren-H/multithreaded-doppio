-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4a.Walks
public import ConLecheX86.M1.Link

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-! ## Generic helpers: the sequencing of a walk, visited sets -/

theorem seqW_spec {σ : Type} {Inv : σ → Prop} {r : Option (Bool × σ)} {k : σ → Option (Bool × σ)}
    {b : Bool} {s' : σ} {p q : Bool}
    (hr : ∀ b s, r = some (b, s) → b = p ∧ Inv s)
    (hk : ∀ s, Inv s → p = true → ∀ b s', k s = some (b, s') → b = q ∧ Inv s')
    (h : seqW r k = some (b, s')) : b = (p && q) ∧ Inv s' := by
  cases r with
  | none => simp [seqW] at h
  | some x =>
    obtain ⟨b0, s⟩ := x
    cases b0 with
    | false =>
      simp only [seqW, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hp, hs⟩ := hr _ _ rfl
      exact ⟨by rw [← hp]; rfl, hs⟩
    | true =>
      simp only [seqW] at h
      obtain ⟨hp, hs⟩ := hr _ _ rfl
      obtain ⟨hq, hs'⟩ := hk s hs hp.symm _ _ h
      exact ⟨by rw [← hp, hq]; rfl, hs'⟩

/-- One child, then the mark. -/
theorem seqW1 {σ : Type} {Inv : σ → Prop} {r : Option (Bool × σ)} {fin : σ → σ}
    {b : Bool} {s' : σ} {p : Bool}
    (hr : ∀ b s, r = some (b, s) → b = p ∧ Inv s)
    (hfin : ∀ s, Inv s → p = true → Inv (fin s))
    (h : seqW r (fun s => some (true, fin s)) = some (b, s')) : b = p ∧ Inv s' := by
  have := seqW_spec (q := true) hr (fun s hs hp b s' hk => by
    simp only [Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    exact ⟨rfl, hfin s hs hp⟩) h
  simpa using this

/-- Two children, then the mark. -/
theorem seqW2 {σ : Type} {Inv : σ → Prop} {r1 : Option (Bool × σ)} {r2 : σ → Option (Bool × σ)}
    {fin : σ → σ} {b : Bool} {s' : σ} {p q : Bool}
    (h1 : ∀ b s, r1 = some (b, s) → b = p ∧ Inv s)
    (h2 : ∀ s, Inv s → ∀ b s', r2 s = some (b, s') → b = q ∧ Inv s')
    (hfin : ∀ s, Inv s → p = true → q = true → Inv (fin s))
    (h : seqW r1 (fun s => seqW (r2 s) fun s => some (true, fin s)) = some (b, s')) :
    b = (p && q) ∧ Inv s' :=
  seqW_spec h1 (fun s hs hp _ _ hk => seqW1 (h2 s hs) (fun s hs hq => hfin s hs hp hq) hk) h

/-- Three children, then the mark. -/
theorem seqW3 {σ : Type} {Inv : σ → Prop} {r1 : Option (Bool × σ)} {r2 r3 : σ → Option (Bool × σ)}
    {fin : σ → σ} {b : Bool} {s' : σ} {p q t : Bool}
    (h1 : ∀ b s, r1 = some (b, s) → b = p ∧ Inv s)
    (h2 : ∀ s, Inv s → ∀ b s', r2 s = some (b, s') → b = q ∧ Inv s')
    (h3 : ∀ s, Inv s → ∀ b s', r3 s = some (b, s') → b = t ∧ Inv s')
    (hfin : ∀ s, Inv s → p = true → q = true → t = true → Inv (fin s))
    (h : seqW r1 (fun s => seqW (r2 s) fun s => seqW (r3 s) fun s => some (true, fin s)) =
      some (b, s')) :
    b = (p && q && t) ∧ Inv s' := by
  have := seqW_spec h1 (fun s hs hp b s' hk =>
    seqW2 (h2 s hs) (h3) (fun s hs hq ht => hfin s hs hp hq ht) hk) h
  simpa [Bool.and_assoc] using this

/-- A visited set of expression handles whose decodes all satisfy `P`. -/
def VisE (P : Expr → Bool) (st : Store) (vis : HSet) : Prop :=
  ∀ x, vis.contains x = true → ∃ e, st.decodeE x = some e ∧ P e = true

theorem VisE.empty (P : Expr → Bool) (st : Store) : VisE P st {} := by
  intro x hx; simp at hx

theorem VisE.insert {P : Expr → Bool} {st : Store} {vis : HSet} {x : Handle} {e : Expr}
    (hv : VisE P st vis) (hd : st.decodeE x = some e) (hp : P e = true) : VisE P st (vis.insert x) := by
  intro y hy
  rw [Std.HashSet.contains_insert] at hy
  rcases Bool.or_eq_true_iff.mp hy with hy | hy
  · have : x = y := by simpa using hy
    subst this; exact ⟨e, hd, hp⟩
  · exact hv y hy

theorem VisE.hit {P : Expr → Bool} {st : Store} {vis : HSet} {x : Handle} {e : Expr}
    (hv : VisE P st vis) (hc : vis.contains x = true) (hd : st.decodeE x = some e) : P e = true := by
  obtain ⟨e', hd', hp⟩ := hv x hc
  rw [hd] at hd'; cases hd'; exact hp

/-- Monotone: the visited set only grows from `vis₀`. -/
def Grows (vis₀ vis : HSet) : Prop := ∀ x, vis₀.contains x = true → vis.contains x = true

theorem Grows.insert {vis₀ vis : HSet} (hg : Grows vis₀ vis) (x : Handle) : Grows vis₀ (vis.insert x) := by
  intro y hy; rw [Std.HashSet.contains_insert]; simp [hg y hy]

/-! ## Option helpers -/

theorem wk_opt2_eq_some {α β γ : Type} {f : α → β → γ} {x : Option α} {y : Option β} {z : γ} :
    opt2 f x y = some z ↔ ∃ a b, x = some a ∧ y = some b ∧ f a b = z := by
  cases x <;> cases y <;> simp [opt2]

theorem wk_opt3_eq_some {α β γ δ : Type} {f : α → β → γ → δ} {x : Option α} {y : Option β} {w : Option γ}
    {z : δ} : opt3 f x y w = some z ↔ ∃ a b c, x = some a ∧ y = some b ∧ w = some c ∧ f a b c = z := by
  cases x <;> cases y <;> cases w <;> simp [opt3]

theorem wk_below_eq_some {α : Type} {h c : Handle} {o : Option α} {a : α} :
    below h c o = some a ↔ c < h ∧ o = some a := by
  unfold below
  by_cases hc : c < h <;> simp [hc]

/-! ## Decode inversions at a known view (no hypothesis; from the decode functions' equations) -/

section Inv

variable {st : Store} {h : Handle} {e : Expr}

theorem dE_view (hd : st.decodeE h = some e) : ∃ v, st.viewE? h = some v := by
  rw [Store.decodeE] at hd
  cases hv : st.viewE? h with
  | none => rw [hv] at hd; simp at hd
  | some v => exact ⟨v, rfl⟩

theorem dE_bvar {i : Nat} (hv : st.viewE? h = some (.bvar i)) (hd : st.decodeE h = some e) :
    e = .bvar i := by
  rw [Store.decodeE, hv] at hd; simp at hd; exact hd.symm

theorem dE_fvar {i : Nat} {ty : Handle} (hv : st.viewE? h = some (.fvar i ty))
    (hd : st.decodeE h = some e) : ty < h ∧ ∃ t, st.decodeE ty = some t ∧ e = .fvar (Store.numIn st.ctx h i) t := by
  rw [Store.decodeE, hv] at hd
  by_cases hc : ty < h
  · simp only [hc, dite_true, Option.map_eq_some_iff] at hd
    obtain ⟨t, ht, rfl⟩ := hd
    exact ⟨hc, t, ht, rfl⟩
  · simp [hc] at hd

theorem dE_sort {u : Handle} (hv : st.viewE? h = some (.sort u)) (hd : st.decodeE h = some e) :
    ∃ U, st.decodeL u = some U ∧ e = .sort U := by
  rw [Store.decodeE, hv] at hd
  simp only [Option.map_eq_some_iff, wk_below_eq_some] at hd
  obtain ⟨U, ⟨_, hU⟩, rfl⟩ := hd
  exact ⟨U, hU, rfl⟩

theorem dE_const {n us : Handle} (hv : st.viewE? h = some (.const n us)) (hd : st.decodeE h = some e) :
    ∃ N Us, st.decodeN n = some N ∧ st.decodeLs us = some Us ∧ e = .const N Us := by
  rw [Store.decodeE, hv] at hd
  simp only [wk_opt2_eq_some, wk_below_eq_some] at hd
  obtain ⟨N, Us, ⟨_, hN⟩, ⟨_, hUs⟩, rfl⟩ := hd
  exact ⟨N, Us, hN, hUs, rfl⟩

theorem dE_app {f a : Handle} (hv : st.viewE? h = some (.app f a)) (hd : st.decodeE h = some e) :
    f < h ∧ a < h ∧ ∃ ef ea, st.decodeE f = some ef ∧ st.decodeE a = some ea ∧ e = .app ef ea := by
  rw [Store.decodeE, hv] at hd
  by_cases hf : f < h
  · by_cases ha : a < h
    · simp only [hf, ha, dite_true, wk_opt2_eq_some] at hd
      obtain ⟨x, y, hx, hy, rfl⟩ := hd
      exact ⟨hf, ha, x, y, hx, hy, rfl⟩
    · simp [hf, ha] at hd
  · simp [hf] at hd

theorem dE_lam {ty b : Handle} (hv : st.viewE? h = some (.lam ty b)) (hd : st.decodeE h = some e) :
    ty < h ∧ b < h ∧ ∃ et eb, st.decodeE ty = some et ∧ st.decodeE b = some eb ∧ e = .lam et eb := by
  rw [Store.decodeE, hv] at hd
  by_cases hf : ty < h
  · by_cases ha : b < h
    · simp only [hf, ha, dite_true, wk_opt2_eq_some] at hd
      obtain ⟨x, y, hx, hy, rfl⟩ := hd
      exact ⟨hf, ha, x, y, hx, hy, rfl⟩
    · simp [hf, ha] at hd
  · simp [hf] at hd

theorem dE_forallE {ty b : Handle} (hv : st.viewE? h = some (.forallE ty b))
    (hd : st.decodeE h = some e) :
    ty < h ∧ b < h ∧ ∃ et eb, st.decodeE ty = some et ∧ st.decodeE b = some eb ∧
      e = .forallE et eb := by
  rw [Store.decodeE, hv] at hd
  by_cases hf : ty < h
  · by_cases ha : b < h
    · simp only [hf, ha, dite_true, wk_opt2_eq_some] at hd
      obtain ⟨x, y, hx, hy, rfl⟩ := hd
      exact ⟨hf, ha, x, y, hx, hy, rfl⟩
    · simp [hf, ha] at hd
  · simp [hf] at hd

theorem dE_letE {ty v b : Handle} (hv : st.viewE? h = some (.letE ty v b))
    (hd : st.decodeE h = some e) :
    ty < h ∧ v < h ∧ b < h ∧ ∃ et ev eb, st.decodeE ty = some et ∧ st.decodeE v = some ev ∧
      st.decodeE b = some eb ∧ e = .letE et ev eb := by
  rw [Store.decodeE, hv] at hd
  by_cases h1 : ty < h
  · by_cases h2 : v < h
    · by_cases h3 : b < h
      · simp only [h1, h2, h3, dite_true, wk_opt3_eq_some] at hd
        obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := hd
        exact ⟨h1, h2, h3, x, y, z, hx, hy, hz, rfl⟩
      · simp [h1, h2, h3] at hd
    · simp [h1, h2] at hd
  · simp [h1] at hd

theorem dE_natLit {n : Nat} (hv : st.viewE? h = some (.natLit n)) (hd : st.decodeE h = some e) :
    e = .lit (.natVal n) := by
  rw [Store.decodeE, hv] at hd; simp at hd; exact hd.symm

theorem dE_strLit {x : Handle} (hv : st.viewE? h = some (.strLit x)) (hd : st.decodeE h = some e) :
    (x < byteMark ∧ ∃ s, e = .lit (.strVal s)) ∨ (¬ x < byteMark ∧ ∃ b, e = .lit (.byteArrayVal b)) := by
  rw [Store.decodeE, hv] at hd
  by_cases hx : x < byteMark
  · simp only [hx, ite_true, Option.map_eq_some_iff] at hd
    obtain ⟨s, _, rfl⟩ := hd
    exact .inl ⟨hx, s, rfl⟩
  · simp only [hx, ite_false, Option.map_eq_some_iff] at hd
    obtain ⟨s, _, rfl⟩ := hd
    exact .inr ⟨hx, s, rfl⟩

/-- A literal node over bytes resolves exactly where the flag of its kind is set. -/
theorem dE_strLit_res {x : Handle} (env : Env) (hv : st.viewE? h = some (.strLit x))
    (hd : st.decodeE h = some e) :
    resolves env e = litFlagAt (strLitKept env, byteLitStored env) x := by
  rcases dE_strLit hv hd with ⟨hx, s, rfl⟩ | ⟨hx, s, rfl⟩ <;> simp only [litFlagAt, hx, ite_true, ite_false] <;>
    rfl

theorem dE_proj {sn x : Handle} {i : Nat} (hv : st.viewE? h = some (.proj sn i x))
    (hd : st.decodeE h = some e) :
    x < h ∧ ∃ N ex, st.decodeN sn = some N ∧ st.decodeE x = some ex ∧ e = .proj N i ex := by
  rw [Store.decodeE, hv] at hd
  by_cases hx : x < h
  · simp only [hx, dite_true, wk_opt2_eq_some, wk_below_eq_some] at hd
    obtain ⟨N, ex, ⟨_, hN⟩, hex, rfl⟩ := hd
    exact ⟨hx, N, ex, hN, hex, rfl⟩
  · simp [hx] at hd

variable {u : Level}

theorem dL_view (hd : st.decodeL h = some u) : ∃ v, st.viewL? h = some v := by
  rw [Store.decodeL] at hd
  cases hv : st.viewL? h with
  | none => rw [hv] at hd; simp at hd
  | some v => exact ⟨v, rfl⟩

theorem dL_zero (hv : st.viewL? h = some .zero) (hd : st.decodeL h = some u) : u = .zero := by
  rw [Store.decodeL, hv] at hd; simp at hd; exact hd.symm

theorem dL_succ {a : Handle} (hv : st.viewL? h = some (.succ a)) (hd : st.decodeL h = some u) :
    a < h ∧ ∃ U, st.decodeL a = some U ∧ u = .succ U := by
  rw [Store.decodeL, hv] at hd
  by_cases hc : a < h
  · simp only [hc, dite_true, Option.map_eq_some_iff] at hd
    obtain ⟨U, hU, rfl⟩ := hd
    exact ⟨hc, U, hU, rfl⟩
  · simp [hc] at hd

theorem dL_max {a c : Handle} (hv : st.viewL? h = some (.max a c)) (hd : st.decodeL h = some u) :
    a < h ∧ c < h ∧ ∃ A C, st.decodeL a = some A ∧ st.decodeL c = some C ∧ u = .max A C := by
  rw [Store.decodeL, hv] at hd
  by_cases h1 : a < h
  · by_cases h2 : c < h
    · simp only [h1, h2, dite_true, wk_opt2_eq_some] at hd
      obtain ⟨x, y, hx, hy, rfl⟩ := hd
      exact ⟨h1, h2, x, y, hx, hy, rfl⟩
    · simp [h1, h2] at hd
  · simp [h1] at hd

theorem dL_imax {a c : Handle} (hv : st.viewL? h = some (.imax a c)) (hd : st.decodeL h = some u) :
    a < h ∧ c < h ∧ ∃ A C, st.decodeL a = some A ∧ st.decodeL c = some C ∧ u = .imax A C := by
  rw [Store.decodeL, hv] at hd
  by_cases h1 : a < h
  · by_cases h2 : c < h
    · simp only [h1, h2, dite_true, wk_opt2_eq_some] at hd
      obtain ⟨x, y, hx, hy, rfl⟩ := hd
      exact ⟨h1, h2, x, y, hx, hy, rfl⟩
    · simp [h1, h2] at hd
  · simp [h1] at hd

theorem dL_param {n : Handle} (hv : st.viewL? h = some (.param n)) (hd : st.decodeL h = some u) :
    ∃ N, st.decodeN n = some N ∧ u = .param N := by
  rw [Store.decodeL, hv] at hd
  simp only [Option.map_eq_some_iff, wk_below_eq_some] at hd
  obtain ⟨N, ⟨_, hN⟩, rfl⟩ := hd
  exact ⟨N, hN, rfl⟩

theorem dLs_view {us : List Level} (hd : st.decodeLs h = some us) :
    ∃ hs, st.viewLs? h = some hs ∧ st.decodeLList hs = some us := by
  unfold Store.decodeLs at hd
  cases hv : st.viewLs? h with
  | none => rw [hv] at hd; simp at hd
  | some hs =>
    rw [hv] at hd
    simp only at hd
    split at hd
    · exact ⟨hs, rfl, hd⟩
    · simp at hd

/-- The kinds of a handle exclude each other. -/
theorem viewE_viewL {v : NodeE} {w : NodeL} (h1 : st.viewE? h = some v) (h2 : st.viewL? h = some w) :
    False := by
  unfold Store.viewE? at h1; unfold Store.viewL? at h2
  cases hn : st.node? h with
  | none => rw [hn] at h1; simp at h1
  | some n => rw [hn] at h1 h2; cases n <;> simp at h1 h2

theorem viewE_viewLs {v : NodeE} {w : List Handle} (h1 : st.viewE? h = some v)
    (h2 : st.viewLs? h = some w) : False := by
  unfold Store.viewE? at h1; unfold Store.viewLs? at h2
  cases hn : st.node? h with
  | none => rw [hn] at h1; simp at h1
  | some n => rw [hn] at h1 h2; cases n <;> simp at h1 h2

theorem viewL_viewLs {v : NodeL} {w : List Handle} (h1 : st.viewL? h = some v)
    (h2 : st.viewLs? h = some w) : False := by
  unfold Store.viewL? at h1; unfold Store.viewLs? at h2
  cases hn : st.node? h with
  | none => rw [hn] at h1; simp at h1
  | some n => rw [hn] at h1 h2; cases n <;> simp at h1 h2

end Inv

/-! ## 1. Closedness and free variables -/

/-- The visited pairs of the closedness walk: each decodes to a term bounded at its depth. -/
def LbbVis (st : Store) (vis : PSet) : Prop :=
  ∀ x k, vis.contains (x, k) = true → ∃ e, st.decodeE x = some e ∧ e.looseBVarsBounded k = true

theorem LbbVis.insert {st : Store} {vis : PSet} {x : Handle} {k : Nat} {e : Expr} (hv : LbbVis st vis)
    (hd : st.decodeE x = some e) (hp : e.looseBVarsBounded k = true) : LbbVis st (vis.insert (x, k)) := by
  intro y j hy
  rw [Std.HashSet.contains_insert] at hy
  rcases Bool.or_eq_true_iff.mp hy with hy | hy
  · have : (x, k) = (y, j) := by simpa using hy
    cases this; exact ⟨e, hd, hp⟩
  · exact hv y j hy

theorem decide_le_eq_lbb {e : Expr} {k : Nat} :
    decide (e.bvarBound ≤ k) = e.looseBVarsBounded k := by
  by_cases hb : e.bvarBound ≤ k
  · rw [decide_eq_true hb, Expr.looseBVarsBounded_iff.mpr hb]
  · rw [decide_eq_false hb]
    cases hl : e.looseBVarsBounded k
    · rfl
    · exact absurd (Expr.looseBVarsBounded_iff.mp hl) hb

theorem lbbGo_spec {st : Store} (hwf : st.WF) :
    ∀ (h : Handle) (k : Nat) (vis vis' : PSet) (b : Bool) (e : Expr), LbbVis st vis →
      lbbGo st k h vis = some (b, vis') → st.decodeE h = some e →
      b = e.looseBVarsBounded k ∧ LbbVis st vis' := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro k vis vis' b e hvis hrun hd
  rw [lbbGo] at hrun
  by_cases hlt : st.lbr h < satLbr
  · simp only [hlt, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨?_, hvis⟩
    rw [(lbr_spec hwf hd).2 hlt]; exact decide_le_eq_lbb
  simp only [hlt, ite_false] at hrun
  by_cases hc : vis.contains (h, k) = true
  · simp only [hc, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    obtain ⟨e', hd', hp⟩ := hvis h k hc
    rw [hd] at hd'; cases hd'
    exact ⟨hp.symm, hvis⟩
  simp only [hc, Bool.false_eq_true, ite_false] at hrun
  obtain ⟨v, hv⟩ := dE_view hd
  rw [hv] at hrun
  cases v with
  | bvar i =>
    obtain rfl := dE_bvar hv hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨by simp [Expr.looseBVarsBounded], hvis⟩
  | fvar i ty =>
    obtain ⟨_, t, _, rfl⟩ := dE_fvar hv hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨by simp [Expr.looseBVarsBounded], hvis⟩
  | sort u =>
    obtain ⟨U, _, rfl⟩ := dE_sort hv hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨by simp [Expr.looseBVarsBounded], hvis⟩
  | const n us =>
    obtain ⟨N, Us, _, _, rfl⟩ := dE_const hv hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨by simp [Expr.looseBVarsBounded], hvis⟩
  | natLit n =>
    obtain rfl := dE_natLit hv hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨by simp [Expr.looseBVarsBounded], hvis⟩
  | strLit x =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    rcases dE_strLit hv hd with ⟨-, s, rfl⟩ | ⟨-, s, rfl⟩ <;> exact ⟨by simp [Expr.looseBVarsBounded], hvis⟩
  | app f a =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, rfl⟩ := dE_app hv hd
    simp only [hf, ha, dite_true] at hrun
    have := seqW2 (Inv := LbbVis st)
      (fun b s hr => ih f hf k vis s b ef hvis hr hdf)
      (fun s hs b s' hr => ih a ha k s s' b ea hs hr hda)
      (fun s hs hp hq => hs.insert hd (by simp [Expr.looseBVarsBounded, hp, hq])) hrun
    simpa [Expr.looseBVarsBounded] using this
  | lam ty bd =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, rfl⟩ := dE_lam hv hd
    simp only [hf, ha, dite_true] at hrun
    have := seqW2 (Inv := LbbVis st)
      (fun b s hr => ih ty hf k vis s b ef hvis hr hdf)
      (fun s hs b s' hr => ih bd ha (k + 1) s s' b ea hs hr hda)
      (fun s hs hp hq => hs.insert hd (by simp [Expr.looseBVarsBounded, hp, hq])) hrun
    simpa [Expr.looseBVarsBounded] using this
  | forallE ty bd =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, rfl⟩ := dE_forallE hv hd
    simp only [hf, ha, dite_true] at hrun
    have := seqW2 (Inv := LbbVis st)
      (fun b s hr => ih ty hf k vis s b ef hvis hr hdf)
      (fun s hs b s' hr => ih bd ha (k + 1) s s' b ea hs hr hda)
      (fun s hs hp hq => hs.insert hd (by simp [Expr.looseBVarsBounded, hp, hq])) hrun
    simpa [Expr.looseBVarsBounded] using this
  | letE ty w bd =>
    obtain ⟨h1, h2, h3, et, ew, eb, hd1, hd2, hd3, rfl⟩ := dE_letE hv hd
    simp only [h1, h2, h3, dite_true] at hrun
    have := seqW3 (Inv := LbbVis st)
      (fun b s hr => ih ty h1 k vis s b et hvis hr hd1)
      (fun s hs b s' hr => ih w h2 k s s' b ew hs hr hd2)
      (fun s hs b s' hr => ih bd h3 (k + 1) s s' b eb hs hr hd3)
      (fun s hs hp hq ht => hs.insert hd (by simp [Expr.looseBVarsBounded, hp, hq, ht])) hrun
    simpa [Expr.looseBVarsBounded] using this
  | proj sn i x =>
    obtain ⟨hx, N, ex, _, hdx, rfl⟩ := dE_proj hv hd
    simp only [hx, dite_true] at hrun
    have := seqW1 (Inv := LbbVis st)
      (fun b s hr => ih x hx k vis s b ex hvis hr hdx)
      (fun s hs hp => hs.insert hd (by simp [Expr.looseBVarsBounded, hp])) hrun
    simpa [Expr.looseBVarsBounded] using this

/-- **Link of `closedH`**: its answer is `looseBVarsBounded 0` of the decoded term. -/
theorem closedH_eq {st : Store} (hwf : st.WF) {h : Handle} {e : Expr} (hd : st.decodeE h = some e)
    {b : Bool} (hrun : closedH st h = some b) : b = e.looseBVarsBounded 0 := by
  unfold closedH at hrun
  by_cases hlt : st.lbr h < satLbr
  · simp only [hlt, ite_true, Option.some.injEq] at hrun
    subst hrun
    rw [(lbr_spec hwf hd).2 hlt, ← decide_le_eq_lbb]
    cases e.bvarBound <;> simp
  · simp only [hlt, ite_false, Option.map_eq_some_iff] at hrun
    obtain ⟨⟨b', vis'⟩, hr, rfl⟩ := hrun
    exact (lbbGo_spec hwf h 0 {} vis' b' e (fun x k hx => by simp at hx) hr hd).1

/-- **Link of `hasFvarH`**: the header bit is `hasFvar` of the decoded term (M1's `hasFV_spec`). -/
theorem hasFvarH_eq {st : Store} (hwf : st.WF) {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    hasFvarH st h = e.hasFvar := hasFV_spec hwf hd

/-! ## 2. Level parameters defined -/

/-- A name list's membership is its handle list's membership (names are interned, `beq_decodeN`). -/
theorem contains_decNs {st : Store} (hwf : st.WF) :
    ∀ {ps : List Handle} {Ps : List Name}, st.decNs ps = some Ps →
      ∀ {n : Handle} {N : Name}, st.decodeN n = some N → Ps.contains N = ps.contains n
  | [], Ps, hps, n, N, hn => by
    simp [Store.decNs] at hps; subst hps; rfl
  | p :: ps, Ps, hps, n, N, hn => by
    simp only [Store.decNs, List.mapM_cons] at hps
    cases hp : st.decodeN p with
    | none => simp [hp] at hps
    | some P =>
      cases hr : ps.mapM st.decodeN with
      | none => simp [hp, hr] at hps
      | some Ps' =>
        simp [hp, hr] at hps
        subst hps
        have ih := contains_decNs hwf (ps := ps) (Ps := Ps') hr hn
        simp only [List.contains_cons, ih, beq_decodeN hwf hn hp]

/-- What a visited handle of the level-parameter walk satisfies, at whichever kind it decodes. -/
def LpGood (st : Store) (Ps : List Name) (x : Handle) : Prop :=
  (∀ e, st.decodeE x = some e → e.allLevelParamsDefined Ps = true) ∧
  (∀ u, st.decodeL x = some u → u.allParamsDefined Ps = true) ∧
  (∀ us, st.decodeLs x = some us → us.all (Level.allParamsDefined Ps) = true)

/-- The visited set of the level-parameter walk. -/
def LpVis (st : Store) (Ps : List Name) (vis : HSet) : Prop :=
  ∀ x, vis.contains x = true → LpGood st Ps x

theorem LpVis.empty (st : Store) (Ps : List Name) : LpVis st Ps {} := by
  intro x hx; simp at hx

theorem LpVis.insert {st : Store} {Ps : List Name} {vis : HSet} {x : Handle} (hv : LpVis st Ps vis)
    (hg : LpGood st Ps x) : LpVis st Ps (vis.insert x) := by
  intro y hy
  rw [Std.HashSet.contains_insert] at hy
  rcases Bool.or_eq_true_iff.mp hy with hy | hy
  · have : x = y := by simpa using hy
    subst this; exact hg
  · exact hv y hy

theorem LpGood.ofE {st : Store} {Ps : List Name} {x : Handle} {e : Expr} (hd : st.decodeE x = some e)
    (hp : e.allLevelParamsDefined Ps = true) : LpGood st Ps x := by
  obtain ⟨v, hv⟩ := dE_view hd
  refine ⟨fun e' hd' => ?_, fun u hu => ?_, fun us hus => ?_⟩
  · rw [hd] at hd'; cases hd'; exact hp
  · obtain ⟨w, hw⟩ := dL_view hu; exact (viewE_viewL hv hw).elim
  · obtain ⟨w, hw, _⟩ := dLs_view hus; exact (viewE_viewLs hv hw).elim

theorem LpGood.ofL {st : Store} {Ps : List Name} {x : Handle} {u : Level} (hd : st.decodeL x = some u)
    (hp : u.allParamsDefined Ps = true) : LpGood st Ps x := by
  obtain ⟨v, hv⟩ := dL_view hd
  refine ⟨fun e he => ?_, fun u' hu => ?_, fun us hus => ?_⟩
  · obtain ⟨w, hw⟩ := dE_view he; exact (viewE_viewL hw hv).elim
  · rw [hd] at hu; cases hu; exact hp
  · obtain ⟨w, hw, _⟩ := dLs_view hus; exact (viewL_viewLs hv hw).elim

theorem LpGood.ofLs {st : Store} {Ps : List Name} {x : Handle} {us : List Level}
    (hd : st.decodeLs x = some us) (hp : us.all (Level.allParamsDefined Ps) = true) :
    LpGood st Ps x := by
  obtain ⟨w, hw, _⟩ := dLs_view hd
  refine ⟨fun e he => ?_, fun u hu => ?_, fun us' hus => ?_⟩
  · obtain ⟨v, hv⟩ := dE_view he; exact (viewE_viewLs hv hw).elim
  · obtain ⟨v, hv⟩ := dL_view hu; exact (viewL_viewLs hv hw).elim
  · rw [hd] at hus; cases hus; exact hp

theorem lpGoL_spec {st : Store} (hwf : st.WF) {ps : List Handle} {Ps : List Name}
    (hps : st.decNs ps = some Ps) :
    ∀ (h : Handle) (vis vis' : HSet) (b : Bool) (u : Level), LpVis st Ps vis →
      lpGoL st ps h vis = some (b, vis') → st.decodeL h = some u →
      b = u.allParamsDefined Ps ∧ LpVis st Ps vis' := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro vis vis' b u hvis hrun hd
  rw [lpGoL] at hrun
  by_cases hlp : st.hasLP h = false
  · simp only [hlp, Bool.not_false, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    rw [hasLP_specL hwf hd] at hlp
    exact ⟨(Level.allParamsDefined_of_not_hasParam hlp).symm, hvis⟩
  have hlp' : st.hasLP h = true := by simpa using hlp
  simp only [hlp', Bool.not_true, Bool.false_eq_true, ite_false] at hrun
  by_cases hc : vis.contains h = true
  · simp only [hc, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨((hvis h hc).2.1 u hd).symm, hvis⟩
  simp only [hc, Bool.false_eq_true, ite_false] at hrun
  obtain ⟨v, hv⟩ := dL_view hd
  rw [hv] at hrun
  cases v with
  | zero =>
    obtain rfl := dL_zero hv hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨by simp [Level.allParamsDefined], hvis⟩
  | succ a =>
    obtain ⟨ha, A, hdA, rfl⟩ := dL_succ hv hd
    simp only [ha, dite_true] at hrun
    have := seqW1 (Inv := LpVis st Ps)
      (fun b s hr => ih a ha vis s b A hvis hr hdA)
      (fun s hs hp => hs.insert (LpGood.ofL hd (by simp [Level.allParamsDefined, hp]))) hrun
    simpa [Level.allParamsDefined] using this
  | max a c =>
    obtain ⟨ha, hc', A, C, hdA, hdC, rfl⟩ := dL_max hv hd
    simp only [ha, hc', dite_true] at hrun
    have := seqW2 (Inv := LpVis st Ps)
      (fun b s hr => ih a ha vis s b A hvis hr hdA)
      (fun s hs b s' hr => ih c hc' s s' b C hs hr hdC)
      (fun s hs hp hq => hs.insert (LpGood.ofL hd (by simp [Level.allParamsDefined, hp, hq]))) hrun
    simpa [Level.allParamsDefined] using this
  | imax a c =>
    obtain ⟨ha, hc', A, C, hdA, hdC, rfl⟩ := dL_imax hv hd
    simp only [ha, hc', dite_true] at hrun
    have := seqW2 (Inv := LpVis st Ps)
      (fun b s hr => ih a ha vis s b A hvis hr hdA)
      (fun s hs b s' hr => ih c hc' s s' b C hs hr hdC)
      (fun s hs hp hq => hs.insert (LpGood.ofL hd (by simp [Level.allParamsDefined, hp, hq]))) hrun
    simpa [Level.allParamsDefined] using this
  | param n =>
    obtain ⟨N, hN, rfl⟩ := dL_param hv hd
    have hcn := contains_decNs hwf hps hN
    by_cases hpc : ps.contains n = true
    · simp only [hpc, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      have hgood : (Level.param N).allParamsDefined Ps = true := by
        simp only [Level.allParamsDefined, hcn, hpc]
      exact ⟨hgood.symm, hvis.insert (LpGood.ofL hd hgood)⟩
    · simp only [hpc, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      refine ⟨?_, hvis⟩
      simp only [Level.allParamsDefined, hcn]
      simpa using hpc

theorem lpGoLL_spec {st : Store} (hwf : st.WF) {ps : List Handle} {Ps : List Name}
    (hps : st.decNs ps = some Ps) :
    ∀ (us : List Handle) (vis vis' : HSet) (b : Bool) (Us : List Level), LpVis st Ps vis →
      lpGoLL st ps us vis = some (b, vis') → st.decodeLList us = some Us →
      b = Us.all (Level.allParamsDefined Ps) ∧ LpVis st Ps vis'
  | [], vis, vis', b, Us, hvis, hrun, hd => by
    simp only [lpGoLL, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp only [Store.decodeLList, Option.some.injEq] at hd
    subst hd
    exact ⟨rfl, hvis⟩
  | u :: us, vis, vis', b, Us, hvis, hrun, hd => by
    simp only [Store.decodeLList, wk_opt2_eq_some] at hd
    obtain ⟨U, Us', hU, hUs', rfl⟩ := hd
    simp only [lpGoLL] at hrun
    have := seqW_spec (Inv := LpVis st Ps)
      (fun b s hr => lpGoL_spec hwf hps u vis s b U hvis hr hU)
      (fun s hs _ b s' hr => lpGoLL_spec hwf hps us s s' b Us' hs hr hUs') hrun
    simpa [List.all_cons] using this

theorem lpGoLs_spec {st : Store} (hwf : st.WF) {ps : List Handle} {Ps : List Name}
    (hps : st.decNs ps = some Ps) {h : Handle} {vis vis' : HSet} {b : Bool} {Us : List Level}
    (hvis : LpVis st Ps vis) (hrun : lpGoLs st ps h vis = some (b, vis'))
    (hd : st.decodeLs h = some Us) : b = Us.all (Level.allParamsDefined Ps) ∧ LpVis st Ps vis' := by
  unfold lpGoLs at hrun
  by_cases hlp : st.hasLP h = false
  · simp only [hlp, Bool.not_false, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    rw [hasLP_specLs hwf hd, List.any_eq_false] at hlp
    refine ⟨?_, hvis⟩
    symm
    rw [List.all_eq_true]
    intro x hx
    exact Level.allParamsDefined_of_not_hasParam (by simpa using hlp x hx)
  have hlp' : st.hasLP h = true := by simpa using hlp
  simp only [hlp', Bool.not_true, Bool.false_eq_true, ite_false] at hrun
  by_cases hc : vis.contains h = true
  · simp only [hc, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨((hvis h hc).2.2 Us hd).symm, hvis⟩
  simp only [hc, Bool.false_eq_true, ite_false] at hrun
  obtain ⟨hs, hv, hdl⟩ := dLs_view hd
  rw [hv] at hrun
  exact seqW1 (Inv := LpVis st Ps)
    (fun b s hr => lpGoLL_spec hwf hps hs vis s b Us hvis hr hdl)
    (fun s hs' hp => hs'.insert (LpGood.ofLs hd hp)) hrun

theorem lpGoE_spec {st : Store} (hwf : st.WF) {ps : List Handle} {Ps : List Name}
    (hps : st.decNs ps = some Ps) :
    ∀ (h : Handle) (vis vis' : HSet) (b : Bool) (e : Expr), LpVis st Ps vis →
      lpGoE st ps h vis = some (b, vis') → st.decodeE h = some e →
      b = e.allLevelParamsDefined Ps ∧ LpVis st Ps vis' := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro vis vis' b e hvis hrun hd
  rw [lpGoE] at hrun
  by_cases hlp : st.hasLP h = false
  · simp only [hlp, Bool.not_false, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    rw [hasLP_spec hwf hd] at hlp
    exact ⟨(Expr.allLevelParamsDefined_of_not_hasLevelParam hlp).symm, hvis⟩
  have hlp' : st.hasLP h = true := by simpa using hlp
  simp only [hlp', Bool.not_true, Bool.false_eq_true, ite_false] at hrun
  by_cases hc : vis.contains h = true
  · simp only [hc, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨((hvis h hc).1 e hd).symm, hvis⟩
  simp only [hc, Bool.false_eq_true, ite_false] at hrun
  obtain ⟨v, hv⟩ := dE_view hd
  rw [hv] at hrun
  cases v with
  | bvar i =>
    obtain rfl := dE_bvar hv hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨by simp [Expr.allLevelParamsDefined], hvis⟩
  | natLit n =>
    obtain rfl := dE_natLit hv hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨by simp [Expr.allLevelParamsDefined], hvis⟩
  | strLit x =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    rcases dE_strLit hv hd with ⟨-, s, rfl⟩ | ⟨-, s, rfl⟩ <;> exact ⟨by simp [Expr.allLevelParamsDefined], hvis⟩
  | fvar i ty =>
    obtain ⟨hty, t, hdt, rfl⟩ := dE_fvar hv hd
    simp only [hty, dite_true] at hrun
    have := seqW1 (Inv := LpVis st Ps)
      (fun b s hr => ih ty hty vis s b t hvis hr hdt)
      (fun s hs hp => hs.insert (LpGood.ofE hd (by simp [Expr.allLevelParamsDefined, hp]))) hrun
    simpa [Expr.allLevelParamsDefined] using this
  | sort u =>
    obtain ⟨U, hU, rfl⟩ := dE_sort hv hd
    have := seqW1 (Inv := LpVis st Ps)
      (fun b s hr => lpGoL_spec hwf hps u vis s b U hvis hr hU)
      (fun s hs hp => hs.insert (LpGood.ofE hd (by simp [Expr.allLevelParamsDefined, hp]))) hrun
    simpa [Expr.allLevelParamsDefined] using this
  | const n us =>
    obtain ⟨N, Us, _, hUs, rfl⟩ := dE_const hv hd
    have := seqW1 (Inv := LpVis st Ps)
      (fun b s hr => lpGoLs_spec hwf hps hvis hr hUs)
      (fun s hs hp => hs.insert (LpGood.ofE hd (by simp only [Expr.allLevelParamsDefined]; exact hp)))
      hrun
    simpa [Expr.allLevelParamsDefined] using this
  | app f a =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, rfl⟩ := dE_app hv hd
    simp only [hf, ha, dite_true] at hrun
    have := seqW2 (Inv := LpVis st Ps)
      (fun b s hr => ih f hf vis s b ef hvis hr hdf)
      (fun s hs b s' hr => ih a ha s s' b ea hs hr hda)
      (fun s hs hp hq => hs.insert (LpGood.ofE hd (by simp [Expr.allLevelParamsDefined, hp, hq])))
      hrun
    simpa [Expr.allLevelParamsDefined] using this
  | lam ty bd =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, rfl⟩ := dE_lam hv hd
    simp only [hf, ha, dite_true] at hrun
    have := seqW2 (Inv := LpVis st Ps)
      (fun b s hr => ih ty hf vis s b ef hvis hr hdf)
      (fun s hs b s' hr => ih bd ha s s' b ea hs hr hda)
      (fun s hs hp hq => hs.insert (LpGood.ofE hd (by simp [Expr.allLevelParamsDefined, hp, hq])))
      hrun
    simpa [Expr.allLevelParamsDefined] using this
  | forallE ty bd =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, rfl⟩ := dE_forallE hv hd
    simp only [hf, ha, dite_true] at hrun
    have := seqW2 (Inv := LpVis st Ps)
      (fun b s hr => ih ty hf vis s b ef hvis hr hdf)
      (fun s hs b s' hr => ih bd ha s s' b ea hs hr hda)
      (fun s hs hp hq => hs.insert (LpGood.ofE hd (by simp [Expr.allLevelParamsDefined, hp, hq])))
      hrun
    simpa [Expr.allLevelParamsDefined] using this
  | letE ty w bd =>
    obtain ⟨h1, h2, h3, et, ew, eb, hd1, hd2, hd3, rfl⟩ := dE_letE hv hd
    simp only [h1, h2, h3, dite_true] at hrun
    have := seqW3 (Inv := LpVis st Ps)
      (fun b s hr => ih ty h1 vis s b et hvis hr hd1)
      (fun s hs b s' hr => ih w h2 s s' b ew hs hr hd2)
      (fun s hs b s' hr => ih bd h3 s s' b eb hs hr hd3)
      (fun s hs hp hq ht =>
        hs.insert (LpGood.ofE hd (by simp [Expr.allLevelParamsDefined, hp, hq, ht]))) hrun
    simpa [Expr.allLevelParamsDefined] using this
  | proj sn i x =>
    obtain ⟨hx, N, ex, _, hdx, rfl⟩ := dE_proj hv hd
    simp only [hx, dite_true] at hrun
    have := seqW1 (Inv := LpVis st Ps)
      (fun b s hr => ih x hx vis s b ex hvis hr hdx)
      (fun s hs hp => hs.insert (LpGood.ofE hd (by simp [Expr.allLevelParamsDefined, hp]))) hrun
    simpa [Expr.allLevelParamsDefined] using this

/-- **Link of `allLPDefinedH`**: at the decoded parameter names, its answer is `allLevelParamsDefined`. -/
theorem allLPDefinedH_eq {st : Store} (hwf : st.WF) {ps : List Handle} {Ps : List Name}
    (hps : st.decNs ps = some Ps) {h : Handle} {e : Expr} (hd : st.decodeE h = some e) {b : Bool}
    (hrun : allLPDefinedH st ps h = some b) : b = e.allLevelParamsDefined Ps := by
  unfold allLPDefinedH at hrun
  by_cases hlp : st.hasLP h = false
  · simp only [hlp, Bool.not_false, ite_true, Option.some.injEq] at hrun
    subst hrun
    rw [hasLP_spec hwf hd] at hlp
    exact (Expr.allLevelParamsDefined_of_not_hasLevelParam hlp).symm
  · have hlp' : st.hasLP h = true := by simpa using hlp
    simp only [hlp', Bool.not_true, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at hrun
    obtain ⟨⟨b', vis'⟩, hr, rfl⟩ := hrun
    exact (lpGoE_spec hwf hps h {} vis' b' e (LpVis.empty st Ps) hr hd).1

/-! ## 3. Constants resolve, and the R bit -/

/-- **The R-bit invariant**: every handle whose R bit is set decodes to a term
whose constants resolve in `env`. -/
def ResOK (env : Env) (st : Store) : Prop :=
  ∀ h, st.resBit h = true → ∃ e, st.decodeE h = some e ∧ resolves env e = true

theorem walks_mapM_isSome_of_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ x ∈ l, (f x).isSome = true
  | [], _, _, x, hx => by simp at hx
  | a :: l, l', h, x, hx => by
    simp only [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        rcases List.mem_cons.mp hx with rfl | hx
        · simp [ha]
        · exact walks_mapM_isSome_of_mem hl x hx

/-- A view that decodes has every record of its table and of its overlay decoding. -/
theorem EnvV.decode_parts {st : Store} {V : EnvV} {env : Env} (hd : V.decode st = some env) :
    (∃ cs, V.base.consts.toList.mapM st.decCI = some cs) ∧ (∃ os, V.ovl.mapM st.decCI = some os) := by
  unfold EnvV.decode EnvT.decode at hd
  cases h1 : V.base.consts.toList.mapM st.decCI with
  | none => simp [h1] at hd
  | some cs =>
    cases h2 : V.ovl.mapM st.decCI with
    | none => cases h3 : V.base.tables.toList.mapM st.decPT <;> simp [h1, h2, h3] at hd
    | some os => exact ⟨⟨cs, rfl⟩, ⟨os, rfl⟩⟩

/-- A record the view finds decodes. -/
theorem findV_decodes {st : Store} {V : EnvV} {env : Env} (hok : EnvOKV st V env) {n : Handle}
    {c : CInfoH} (hc : V.findV st n = some c) : (st.decCI c).isSome = true := by
  obtain ⟨⟨cs, hcs⟩, ⟨os, hos⟩⟩ := EnvV.decode_parts hok.decode
  unfold EnvV.findV at hc
  cases hf : V.ovl.find? (fun c => c.cv.name == n) with
  | some c' =>
    rw [hf] at hc
    simp only [Option.some.injEq] at hc
    subst hc
    exact walks_mapM_isSome_of_mem hos _ (List.mem_of_find?_eq_some hf)
  | none =>
    rw [hf] at hc
    simp only at hc
    unfold EnvT.findH at hc
    split at hc
    · exact walks_mapM_isSome_of_mem hcs _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hc))
    · simp at hc

/-- **The view's lookup by handle answers con-leche's `find?` for presence.** -/
theorem findV_isSome {st : Store} {V : EnvV} {env : Env} (hok : EnvOKV st V env) {n : Handle}
    {N : Name} (hn : st.decodeN n = some N) : (V.findV st n).isSome = (env.find? N).isSome := by
  have hf := hok.find n N hn
  cases hc : V.findV st n with
  | none =>
    rw [hc] at hf
    cases hE : env.find? N with
    | none => rfl
    | some x => rw [hE] at hf; simp at hf
  | some c =>
    rw [hc] at hf
    have h1 := findV_decodes hok hc
    simp only [Option.bind_some] at hf
    rw [← hf, h1]; rfl

/-- The invariant of the constants walk: the visited set is good, and it only grew from `vis₀`. -/
def CrInv (st : Store) (env : Env) (vis₀ vis : HSet) : Prop :=
  VisE (fun e => resolves env e) st vis ∧ Grows vis₀ vis

theorem CrInv.insert {st : Store} {env : Env} {vis₀ vis : HSet} {x : Handle} {e : Expr}
    (hv : CrInv st env vis₀ vis) (hd : st.decodeE x = some e) (hp : resolves env e = true) :
    CrInv st env vis₀ (vis.insert x) :=
  ⟨hv.1.insert hd hp, hv.2.insert x⟩

theorem crGo_spec {st : Store} {V : EnvV} {env : Env} {litNat : Bool} {litStr : Bool × Bool}
    (hok : EnvOKV st V env) (hN : litNat = natLitStored env) (hS : litStr = (strLitKept env, byteLitStored env))
    {base : HSet} (hbase : VisE (fun e => resolves env e) st base) (vis₀ : HSet) :
    ∀ (h : Handle) (vis vis' : HSet) (b : Bool) (e : Expr), CrInv st env vis₀ vis →
      crGo st V litNat litStr base h vis = some (b, vis') → st.decodeE h = some e →
      b = resolves env e ∧ CrInv st env vis₀ vis' := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro vis vis' b e hvis hrun hd
  rw [crGo] at hrun
  by_cases hc : (base.contains h || vis.contains h) = true
  · simp only [hc, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    rcases Bool.or_eq_true_iff.mp hc with hc | hc
    · exact ⟨(hbase.hit hc hd).symm, hvis⟩
    · exact ⟨(hvis.1.hit hc hd).symm, hvis⟩
  simp only [hc, Bool.false_eq_true, ite_false] at hrun
  obtain ⟨v, hv⟩ := dE_view hd
  rw [hv] at hrun
  cases v with
  | bvar i =>
    obtain rfl := dE_bvar hv hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    have hp : resolves env (Expr.bvar i) = true := by simp [resolves]
    exact ⟨hp.symm, hvis.insert hd hp⟩
  | sort u =>
    obtain ⟨U, _, rfl⟩ := dE_sort hv hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    have hp : resolves env (Expr.sort U) = true := by simp [resolves]
    exact ⟨hp.symm, hvis.insert hd hp⟩
  | natLit n =>
    obtain rfl := dE_natLit hv hd
    have hval : resolves env (Expr.lit (.natVal n)) = natLitStored env := by
      simp [resolves, natLitStored]
    cases hl : litNat with
    | true =>
      simp only [hl, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      have hp : resolves env (Expr.lit (.natVal n)) = true := by rw [hval, ← hN, hl]
      exact ⟨hp.symm, hvis.insert hd hp⟩
    | false =>
      simp only [hl, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨by rw [hval, ← hN, hl], hvis⟩
  | strLit x =>
    have hval := dE_strLit_res env hv hd
    cases hl : litFlagAt litStr x with
    | true =>
      simp only [hl, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      have hp : resolves env e = true := by rw [hval, ← hS, hl]
      exact ⟨hp.symm, hvis.insert hd hp⟩
    | false =>
      simp only [hl, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨by rw [hval, ← hS, hl], hvis⟩
  | const n us =>
    obtain ⟨N, Us, hN', _, rfl⟩ := dE_const hv hd
    have hval : resolves env (Expr.const N Us) = (V.findV st n).isSome := by
      simp only [resolves, findV_isSome hok hN']
    by_cases hf : (V.findV st n).isSome = true
    · simp only [hf, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      have hp : resolves env (Expr.const N Us) = true := by rw [hval, hf]
      exact ⟨hp.symm, hvis.insert hd hp⟩
    · simp only [hf, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨by rw [hval]; simpa using hf, hvis⟩
  | fvar i ty =>
    obtain ⟨hty, t, hdt, rfl⟩ := dE_fvar hv hd
    simp only [hty, dite_true] at hrun
    have := seqW1 (Inv := CrInv st env vis₀)
      (fun b s hr => ih ty hty vis s b t hvis hr hdt)
      (fun s hs hp => hs.insert hd (by simp [resolves, hp])) hrun
    simpa [resolves] using this
  | app f a =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, rfl⟩ := dE_app hv hd
    simp only [hf, ha, dite_true] at hrun
    have := seqW2 (Inv := CrInv st env vis₀)
      (fun b s hr => ih f hf vis s b ef hvis hr hdf)
      (fun s hs b s' hr => ih a ha s s' b ea hs hr hda)
      (fun s hs hp hq => hs.insert hd (by simp [resolves, hp, hq])) hrun
    simpa [resolves] using this
  | lam ty bd =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, rfl⟩ := dE_lam hv hd
    simp only [hf, ha, dite_true] at hrun
    have := seqW2 (Inv := CrInv st env vis₀)
      (fun b s hr => ih ty hf vis s b ef hvis hr hdf)
      (fun s hs b s' hr => ih bd ha s s' b ea hs hr hda)
      (fun s hs hp hq => hs.insert hd (by simp [resolves, hp, hq])) hrun
    simpa [resolves] using this
  | forallE ty bd =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, rfl⟩ := dE_forallE hv hd
    simp only [hf, ha, dite_true] at hrun
    have := seqW2 (Inv := CrInv st env vis₀)
      (fun b s hr => ih ty hf vis s b ef hvis hr hdf)
      (fun s hs b s' hr => ih bd ha s s' b ea hs hr hda)
      (fun s hs hp hq => hs.insert hd (by simp [resolves, hp, hq])) hrun
    simpa [resolves] using this
  | letE ty w bd =>
    obtain ⟨h1, h2, h3, et, ew, eb, hd1, hd2, hd3, rfl⟩ := dE_letE hv hd
    simp only [h1, h2, h3, dite_true] at hrun
    have := seqW3 (Inv := CrInv st env vis₀)
      (fun b s hr => ih ty h1 vis s b et hvis hr hd1)
      (fun s hs b s' hr => ih w h2 s s' b ew hs hr hd2)
      (fun s hs b s' hr => ih bd h3 s s' b eb hs hr hd3)
      (fun s hs hp hq ht => hs.insert hd (by simp [resolves, hp, hq, ht])) hrun
    simpa [resolves] using this
  | proj sn i x =>
    obtain ⟨hx, N, ex, hN', hdx, rfl⟩ := dE_proj hv hd
    have hfind := findV_isSome hok hN'
    by_cases hf : (V.findV st sn).isSome = true
    · simp only [hf, ite_true, hx, dite_true] at hrun
      have := seqW1 (Inv := CrInv st env vis₀)
        (fun b s hr => ih x hx vis s b ex hvis hr hdx)
        (fun s hs hp => hs.insert hd (by simp [resolves, ← hfind, hf, hp])) hrun
      simpa [resolves, ← hfind, hf] using this
    · simp only [hf, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      refine ⟨?_, hvis⟩
      have : (env.find? N).isSome = false := by rw [← hfind]; simpa using hf
      simp [resolves, this]

/-- The walk's read-only set is good: the R bits at a boundary view (by `ResOK`), else the empty set. -/
theorem crBase_ok {st : Store} {V : EnvV} {env : Env} (hR : V.ovl = [] → ResOK env st) :
    VisE (fun e => resolves env e) st (crBase st V) := by
  unfold crBase
  by_cases ho : V.ovl.isEmpty = true
  · simp only [ho, ↓reduceIte]
    exact fun x hx => hR (List.isEmpty_iff.mp ho) x hx
  · simp only [ho, Bool.false_eq_true, ↓reduceIte]
    exact VisE.empty _ st

/-- **Link of `constsResolveH`**: its answer is `resolves` of the decoded term in the view's
environment. (`hwf` is not needed by the proof: the walk reads only views and the environment.) -/
theorem constsResolveH_eq {st : Store} {V : EnvV} {env : Env} {litNat : Bool} {litStr : Bool × Bool}
    (_hwf : st.WF) (hok : EnvOKV st V env) (hR : V.ovl = [] → ResOK env st)
    (hN : litNat = natLitStored env) (hS : litStr = (strLitKept env, byteLitStored env)) {h : Handle} {e : Expr}
    (hd : st.decodeE h = some e) {b : Bool} (hrun : constsResolveH st V litNat litStr h = some b) :
    b = resolves env e := by
  unfold constsResolveH at hrun
  simp only [Option.map_eq_some_iff] at hrun
  obtain ⟨⟨b', vis'⟩, hr, rfl⟩ := hrun
  exact (crGo_spec hok hN hS (crBase_ok hR) {} h {} vis' b' e
    ⟨VisE.empty _ st, fun x hx => by simp at hx⟩ hr hd).1

/-! ### The store with only its R bits changed: decodes, `WF` and `EnvOKV` are unchanged -/

section ResCongr

variable (st : Store) (r : HSet)

theorem decodeS_res (x : Handle) : ({ st with res := r } : Store).decodeS x = st.decodeS x := rfl

theorem decodeN_res : ∀ x, ({ st with res := r } : Store).decodeN x = st.decodeN x := by
  intro x
  induction x using Nat.strongRecOn with
  | _ x ih =>
  rw [Store.decodeN, Store.decodeN]
  have hv : ({ st with res := r } : Store).viewN? x = st.viewN? x := rfl
  rw [hv]
  cases st.viewN? x with
  | none => rfl
  | some v =>
    cases v with
    | anonymous => rfl
    | str p s =>
      simp only
      by_cases hp : p < x
      · simp only [hp, dite_true, ih p hp, decodeS_res]
      · simp only [hp, dite_false]
    | num p k =>
      simp only
      by_cases hp : p < x
      · simp only [hp, dite_true, ih p hp]
      · simp only [hp, dite_false]

theorem decodeL_res : ∀ x, ({ st with res := r } : Store).decodeL x = st.decodeL x := by
  intro x
  induction x using Nat.strongRecOn with
  | _ x ih =>
  rw [Store.decodeL, Store.decodeL]
  have hv : ({ st with res := r } : Store).viewL? x = st.viewL? x := rfl
  rw [hv]
  cases st.viewL? x with
  | none => rfl
  | some v =>
    cases v with
    | zero => rfl
    | succ a =>
      simp only
      by_cases ha : a < x
      · simp only [ha, dite_true, ih a ha]
      · simp only [ha, dite_false]
    | max a c =>
      simp only
      by_cases ha : a < x
      · by_cases hc : c < x
        · simp only [ha, hc, dite_true, ih a ha, ih c hc]
        · simp only [ha, hc, dite_true, dite_false]
      · simp only [ha, dite_false]
    | imax a c =>
      simp only
      by_cases ha : a < x
      · by_cases hc : c < x
        · simp only [ha, hc, dite_true, ih a ha, ih c hc]
        · simp only [ha, hc, dite_true, dite_false]
      · simp only [ha, dite_false]
    | param n => simp only [below, decodeN_res]

theorem decodeLList_res : ∀ us, ({ st with res := r } : Store).decodeLList us = st.decodeLList us
  | [] => rfl
  | u :: us => by simp only [Store.decodeLList, decodeL_res, decodeLList_res us]

theorem decodeLs_res (x : Handle) : ({ st with res := r } : Store).decodeLs x = st.decodeLs x := by
  unfold Store.decodeLs
  have hv : ({ st with res := r } : Store).viewLs? x = st.viewLs? x := rfl
  rw [hv]
  cases st.viewLs? x with
  | none => rfl
  | some us => simp only [decodeLList_res]

theorem decodeE_res : ∀ x, ({ st with res := r } : Store).decodeE x = st.decodeE x := by
  intro x
  induction x using Nat.strongRecOn with
  | _ x ih =>
  rw [Store.decodeE, Store.decodeE]
  have hv : ({ st with res := r } : Store).viewE? x = st.viewE? x := rfl
  rw [hv]
  cases st.viewE? x with
  | none => rfl
  | some v =>
    cases v with
    | bvar i => rfl
    | natLit n => rfl
    | fvar i ty =>
      simp only
      by_cases h1 : ty < x
      · simp only [h1, dite_true, ih ty h1]
      · simp only [h1, dite_false]
    | sort u => simp only [below, decodeL_res]
    | const n us => simp only [below, decodeN_res, decodeLs_res]
    | strLit s => rfl
    | app f a =>
      simp only
      by_cases h1 : f < x
      · by_cases h2 : a < x
        · simp only [h1, h2, dite_true, ih f h1, ih a h2]
        · simp only [h1, h2, dite_true, dite_false]
      · simp only [h1, dite_false]
    | lam ty b =>
      simp only
      by_cases h1 : ty < x
      · by_cases h2 : b < x
        · simp only [h1, h2, dite_true, ih ty h1, ih b h2]
        · simp only [h1, h2, dite_true, dite_false]
      · simp only [h1, dite_false]
    | forallE ty b =>
      simp only
      by_cases h1 : ty < x
      · by_cases h2 : b < x
        · simp only [h1, h2, dite_true, ih ty h1, ih b h2]
        · simp only [h1, h2, dite_true, dite_false]
      · simp only [h1, dite_false]
    | letE ty w b =>
      simp only
      by_cases h1 : ty < x
      · by_cases h2 : w < x
        · by_cases h3 : b < x
          · simp only [h1, h2, h3, dite_true, ih ty h1, ih w h2, ih b h3]
          · simp only [h1, h2, h3, dite_true, dite_false]
        · simp only [h1, h2, dite_true, dite_false]
      · simp only [h1, dite_false]
    | proj sn i e =>
      simp only
      by_cases h1 : e < x
      · simp only [h1, dite_true, ih e h1, below, decodeN_res]
      · simp only [h1, dite_false]

/-- **A store whose R bits alone changed is well formed when the old one is.** -/
theorem WF_res (hwf : st.WF) : ({ st with res := r } : Store).WF := by
  have hD : ∀ (x : Handle) (v : Node), ({ st with res := r } : Store).Decodes x v ↔ st.Decodes x v := by
    intro x v
    cases v <;> simp only [Store.Decodes, decodeE_res, decodeL_res, decodeLs_res, decodeN_res]
  exact ⟨hwf.top_pos, hwf.top_le, hwf.cap_le, hwf.span, hwf.apart,
    fun h ent he => (hD h ent.node).mpr (hwf.decodes h ent he), hwf.fits, hwf.hdr, hwf.index⟩

/-- The store only grows (nothing changes but the R bits). -/
theorem Ext_res : Ext st ({ st with res := r } : Store) := ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩

theorem decodeE_res' : Store.decodeE ({ st with res := r } : Store) = st.decodeE :=
  funext (decodeE_res st r)
theorem decodeN_res' : Store.decodeN ({ st with res := r } : Store) = st.decodeN :=
  funext (decodeN_res st r)
theorem decodeL_res' : Store.decodeL ({ st with res := r } : Store) = st.decodeL :=
  funext (decodeL_res st r)

theorem decCV_res (c : CValH) : ({ st with res := r } : Store).decCV c = st.decCV c := by
  simp only [Store.decCV, Store.decNs, decodeE_res', decodeN_res']

theorem decCI_res (c : CInfoH) : ({ st with res := r } : Store).decCI c = st.decCI c := by
  have hR : Store.decRule ({ st with res := r } : Store) = st.decRule := by
    funext x
    have hF : ∀ f, ({ st with res := r } : Store).decFire f = st.decFire f := by
      intro f; cases f <;> simp only [Store.decFire, Store.decLs, Store.decEs, decodeE_res', decodeL_res']
    simp only [Store.decRule, decodeE_res', decodeN_res', hF]
  cases c <;> simp only [Store.decCI, decCV_res, decodeE_res', decodeN_res', Store.decCaps,
    Store.decNs, hR]

theorem decPT_res (t : ProjTableH) : ({ st with res := r } : Store).decPT t = st.decPT t := by
  simp only [Store.decPT, Store.decNs, decodeE_res', decodeN_res']

theorem decCI_res' : Store.decCI ({ st with res := r } : Store) = st.decCI := funext (decCI_res st r)
theorem decPT_res' : Store.decPT ({ st with res := r } : Store) = st.decPT := funext (decPT_res st r)

/-- **The environment invariant is unchanged when only the R bits change.** -/
theorem EnvOKV_res {V : EnvV} {env : Env} (hok : EnvOKV st V env) :
    EnvOKV ({ st with res := r } : Store) V env := by
  refine ⟨?_, fun n N hn => ?_, fun k => by rw [decodeN_res]; exact hok.wk k⟩
  · have := hok.decode
    unfold EnvV.decode EnvT.decode at this ⊢
    simpa only [decCI_res', decPT_res'] using this
  · rw [decodeN_res] at hn
    have := hok.find n N hn
    rw [decCI_res']
    exact this

end ResCongr

/-- **The spec of `resMarkH`**: its answer is `resolves` of the decoded term in the view's
environment; only the R bits change; no R bit is cleared; `ResOK` is kept (at a boundary view); the result
store is well formed and still denotes the same environment, and it extends the old one. -/
theorem resMarkH_spec {st : Store} {V : EnvV} {env : Env} {litNat : Bool} {litStr : Bool × Bool} (hwf : st.WF)
    (hok : EnvOKV st V env) (hR : V.ovl = [] → ResOK env st) (hN : litNat = natLitStored env)
    (hS : litStr = (strLitKept env, byteLitStored env)) {h : Handle} {e : Expr} (hd : st.decodeE h = some e) {b : Bool}
    {st' : Store} (hrun : resMarkH st V litNat litStr h = some (b, st')) :
    b = resolves env e ∧ st' = { st with res := st'.res } ∧
      (∀ x, st.resBit x = true → st'.resBit x = true) ∧ (V.ovl = [] → ResOK env st') ∧
      st'.WF ∧ EnvOKV st' V env ∧ Ext st st' := by
  unfold resMarkH at hrun
  by_cases ho : V.ovl.isEmpty = true
  · simp only [ho, ite_true, Option.map_eq_some_iff] at hrun
    obtain ⟨⟨b', r⟩, hr, heq⟩ := hrun
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hR0 : ResOK env st := hR (List.isEmpty_iff.mp ho)
    have hok0 := EnvOKV_res st {} hok
    have hd0 : ({ st with res := {} } : Store).decodeE h = some e := by rw [decodeE_res]; exact hd
    have hI : CrInv ({ st with res := {} } : Store) env st.res st.res :=
      ⟨fun x hx => by
        obtain ⟨e', hd', hp⟩ := hR0 x hx
        exact ⟨e', by rw [decodeE_res]; exact hd', hp⟩, fun x hx => hx⟩
    obtain ⟨hb, hvis, hgrow⟩ := crGo_spec hok0 hN hS (VisE.empty _ _) st.res h st.res r b' e hI hr hd0
    refine ⟨hb, rfl, fun x hx => hgrow x hx, fun _ x hx => ?_, WF_res st r hwf, EnvOKV_res st r hok,
      Ext_res st r⟩
    obtain ⟨e', hd', hp⟩ := hvis x hx
    rw [decodeE_res] at hd'
    exact ⟨e', by rw [decodeE_res]; exact hd', hp⟩
  · simp only [ho, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at hrun
    obtain ⟨b', hr, heq⟩ := hrun
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    refine ⟨constsResolveH_eq hwf hok hR hN hS hd hr, rfl, fun x hx => hx, fun h0 => ?_, hwf, hok,
      Ext.refl st⟩
    exact absurd (List.isEmpty_iff.mpr h0) ho

/-! ## 5. No duplicate level parameter names -/

/-- **Link of `nodupH`**: on the decoded names it is `Name.nodup`. -/
theorem nodupH_eq {st : Store} (hwf : st.WF) :
    ∀ {hs : List Handle} {Ns : List Name}, st.decNs hs = some Ns → nodupH hs = Name.nodup Ns
  | [], Ns, hd => by simp [Store.decNs] at hd; subst hd; rfl
  | n :: ns, Ns, hd => by
    simp only [Store.decNs, List.mapM_cons] at hd
    cases hn : st.decodeN n with
    | none => simp [hn] at hd
    | some N =>
      cases hr : ns.mapM st.decodeN with
      | none => simp [hn, hr] at hd
      | some Ns' =>
        simp [hn, hr] at hd
        subst hd
        have ih := nodupH_eq hwf (hs := ns) (Ns := Ns') hr
        simp only [nodupH, Name.nodup, ih, contains_decNs hwf hr hn]

/-! ## 6. The error class of a failed constants check -/

/-- `sorryH` stands for the name `sorryAx` in name compares: a decodable name handle equals it exactly when
its name is `sorryAxName`. -/
def SorryH (st : Store) (sorryH : Handle) : Prop :=
  ∀ n N, st.decodeN n = some N → (N == sorryAxName) = (n == sorryH)

/-- `SorryH` when the name `sorryAx` is interned at `sorryH`. -/
theorem SorryH.of_interned {st : Store} (hwf : st.WF) {sorryH : Handle}
    (hs : st.decodeN sorryH = some sorryAxName) : SorryH st sorryH :=
  fun _ _ hn => beq_decodeN hwf hn hs

theorem dN_view {st : Store} {h : Handle} {N : Name} (hd : st.decodeN h = some N) :
    ∃ v, st.viewN? h = some v := by
  rw [Store.decodeN] at hd
  cases hv : st.viewN? h with
  | none => rw [hv] at hd; simp at hd
  | some v => exact ⟨v, rfl⟩

theorem SorryH.of_absent {st : Store} (hwf : st.WF) (hno : ∀ n, st.decodeN n ≠ some sorryAxName) :
    SorryH st 0 := by
  intro n N hn
  have hN : (N == sorryAxName) = false := by
    cases hb : N == sorryAxName with
    | false => rfl
    | true => exact absurd (by rw [beq_iff_eq.mp hb] at hn; exact hn) (hno n)
  have hn0 : n ≠ 0 := by
    obtain ⟨v, hv⟩ := dN_view hn
    unfold Store.viewN? Store.node? at hv
    cases he : st.nodes[n]? with
    | none => rw [he] at hv; simp at hv
    | some ent => exact Nat.pos_iff_ne_zero.mp (hwf.span n ent he).1
  rw [hN]
  exact (beq_eq_false_iff_ne.mpr hn0).symm

/-- The visited set of the `sorryAx` walk ("does not mention"). -/
abbrev NsP : Expr → Bool := fun e => !e.mentionsAnyConst [sorryAxName]

theorem nsGo_spec {st : Store} {sorryH : Handle} (hS : SorryH st sorryH) :
    ∀ (h : Handle) (vis vis' : HSet) (b : Bool) (e : Expr), VisE NsP st vis →
      nsGo st sorryH h vis = some (b, vis') → st.decodeE h = some e →
      b = NsP e ∧ VisE NsP st vis' := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro vis vis' b e hvis hrun hd
  rw [nsGo] at hrun
  by_cases hc : vis.contains h = true
  · simp only [hc, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨(hvis.hit hc hd).symm, hvis⟩
  simp only [hc, Bool.false_eq_true, ite_false] at hrun
  obtain ⟨v, hv⟩ := dE_view hd
  rw [hv] at hrun
  cases v with
  | bvar i =>
    obtain rfl := dE_bvar hv hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨by simp [NsP, Expr.mentionsAnyConst], hvis⟩
  | sort u =>
    obtain ⟨U, _, rfl⟩ := dE_sort hv hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨by simp [NsP, Expr.mentionsAnyConst], hvis⟩
  | natLit n =>
    obtain rfl := dE_natLit hv hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨by simp [NsP, Expr.mentionsAnyConst], hvis⟩
  | strLit x =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    rcases dE_strLit hv hd with ⟨-, s, rfl⟩ | ⟨-, s, rfl⟩ <;> exact ⟨by simp [NsP, Expr.mentionsAnyConst], hvis⟩
  | const n us =>
    obtain ⟨N, Us, hN, _, rfl⟩ := dE_const hv hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨?_, hvis⟩
    have hc1 : [sorryAxName].contains N = (N == sorryAxName) := by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false]
    simp only [NsP, Expr.mentionsAnyConst, hc1, hS n N hN]
    rfl
  | fvar i ty =>
    obtain ⟨hty, t, hdt, rfl⟩ := dE_fvar hv hd
    simp only [hty, dite_true] at hrun
    have := seqW1 (Inv := VisE NsP st)
      (fun b s hr => ih ty hty vis s b t hvis hr hdt)
      (fun s hs hp => hs.insert hd (by simpa [NsP, Expr.mentionsAnyConst] using hp)) hrun
    simpa [NsP, Expr.mentionsAnyConst] using this
  | app f a =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, rfl⟩ := dE_app hv hd
    simp only [hf, ha, dite_true] at hrun
    have := seqW2 (Inv := VisE NsP st)
      (fun b s hr => ih f hf vis s b ef hvis hr hdf)
      (fun s hs b s' hr => ih a ha s s' b ea hs hr hda)
      (fun s hs hp hq => hs.insert hd (by
        simp only [NsP, Bool.not_eq_true'] at hp hq
        simp [NsP, Expr.mentionsAnyConst, hp, hq])) hrun
    simpa [NsP, Expr.mentionsAnyConst] using this
  | lam ty bd =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, rfl⟩ := dE_lam hv hd
    simp only [hf, ha, dite_true] at hrun
    have := seqW2 (Inv := VisE NsP st)
      (fun b s hr => ih ty hf vis s b ef hvis hr hdf)
      (fun s hs b s' hr => ih bd ha s s' b ea hs hr hda)
      (fun s hs hp hq => hs.insert hd (by
        simp only [NsP, Bool.not_eq_true'] at hp hq
        simp [NsP, Expr.mentionsAnyConst, hp, hq])) hrun
    simpa [NsP, Expr.mentionsAnyConst] using this
  | forallE ty bd =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, rfl⟩ := dE_forallE hv hd
    simp only [hf, ha, dite_true] at hrun
    have := seqW2 (Inv := VisE NsP st)
      (fun b s hr => ih ty hf vis s b ef hvis hr hdf)
      (fun s hs b s' hr => ih bd ha s s' b ea hs hr hda)
      (fun s hs hp hq => hs.insert hd (by
        simp only [NsP, Bool.not_eq_true'] at hp hq
        simp [NsP, Expr.mentionsAnyConst, hp, hq])) hrun
    simpa [NsP, Expr.mentionsAnyConst] using this
  | letE ty w bd =>
    obtain ⟨h1, h2, h3, et, ew, eb, hd1, hd2, hd3, rfl⟩ := dE_letE hv hd
    simp only [h1, h2, h3, dite_true] at hrun
    have := seqW3 (Inv := VisE NsP st)
      (fun b s hr => ih ty h1 vis s b et hvis hr hd1)
      (fun s hs b s' hr => ih w h2 s s' b ew hs hr hd2)
      (fun s hs b s' hr => ih bd h3 s s' b eb hs hr hd3)
      (fun s hs hp hq ht => hs.insert hd (by
        simp only [NsP, Bool.not_eq_true'] at hp hq ht
        simp [NsP, Expr.mentionsAnyConst, hp, hq, ht])) hrun
    simpa [NsP, Expr.mentionsAnyConst, Bool.and_assoc] using this
  | proj sn i x =>
    obtain ⟨hx, N, ex, hN, hdx, rfl⟩ := dE_proj hv hd
    have hc1 : [sorryAxName].contains N = (sn == sorryH) := by
      rw [← hS sn N hN]; simp only [List.contains_cons, List.contains_nil, Bool.or_false]
    have hval : NsP (Expr.proj N i ex) = (!(sn == sorryH) && NsP ex) := by
      simp only [NsP, Expr.mentionsAnyConst, hc1, Bool.not_or]
    by_cases hs : (sn == sorryH) = true
    · simp only [hs, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      refine ⟨?_, hvis⟩
      rw [hval, hs]; rfl
    · simp only [hs, Bool.false_eq_true, ite_false, hx, dite_true] at hrun
      have hs' : (sn == sorryH) = false := by simpa using hs
      have := seqW1 (Inv := VisE NsP st)
        (fun b s hr => ih x hx vis s b ex hvis hr hdx)
        (fun s hs2 hp => hs2.insert hd (by rw [hval, hs', hp]; rfl)) hrun
      rw [hval, hs']
      simpa using this

/-- **Link of `mentionsSorryH`**: its answer is `mentionsAnyConst [sorryAxName]` of the decoded term. -/
theorem mentionsSorryH_eq {st : Store} {sorryH : Handle} (hS : SorryH st sorryH) {h : Handle}
    {e : Expr} (hd : st.decodeE h = some e) {b : Bool} (hrun : mentionsSorryH st sorryH h = some b) :
    b = e.mentionsAnyConst [sorryAxName] := by
  unfold mentionsSorryH at hrun
  simp only [Option.map_eq_some_iff] at hrun
  obtain ⟨⟨b', vis'⟩, hr, rfl⟩ := hrun
  have := (nsGo_spec hS h {} vis' b' e (VisE.empty _ st) hr hd).1
  simp [this, NsP]

/-- **What con-leche's `Expr.hasStrLitGo {} e` computes**, as a structural function: does the term contain a
string literal (`fvar` types and `proj` subjects included). `hasStrLitGo` is a `partial def` (no equations
in Lean), so this function is its reading, not a theorem about it. -/
def strLitIn : Expr → Bool
  | .lit (.strVal _) => true
  | .lit (.natVal _) | .lit (.byteArrayVal _) | .bvar _ | .sort _ | .const _ _ => false
  | .fvar _ ty => strLitIn ty
  | .app f a => strLitIn f || strLitIn a
  | .lam t b | .forallE t b => strLitIn t || strLitIn b
  | .letE t v b => strLitIn t || strLitIn v || strLitIn b
  | .proj _ _ x => strLitIn x

abbrev NslP : Expr → Bool := fun e => !strLitIn e

theorem nslGo_spec {st : Store} :
    ∀ (h : Handle) (vis vis' : HSet) (b : Bool) (e : Expr), VisE NslP st vis →
      nslGo st h vis = some (b, vis') → st.decodeE h = some e →
      b = NslP e ∧ VisE NslP st vis' := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro vis vis' b e hvis hrun hd
  rw [nslGo] at hrun
  by_cases hc : vis.contains h = true
  · simp only [hc, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨(hvis.hit hc hd).symm, hvis⟩
  simp only [hc, Bool.false_eq_true, ite_false] at hrun
  obtain ⟨v, hv⟩ := dE_view hd
  rw [hv] at hrun
  cases v with
  | bvar i =>
    obtain rfl := dE_bvar hv hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨by simp [NslP, strLitIn], hvis⟩
  | sort u =>
    obtain ⟨U, _, rfl⟩ := dE_sort hv hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨by simp [NslP, strLitIn], hvis⟩
  | natLit n =>
    obtain rfl := dE_natLit hv hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨by simp [NslP, strLitIn], hvis⟩
  | strLit x =>
    rcases dE_strLit hv hd with ⟨hx, s, rfl⟩ | ⟨hx, s, rfl⟩ <;>
      simp only [hx, ite_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hrun <;>
      obtain ⟨rfl, rfl⟩ := hrun <;> exact ⟨by simp [NslP, strLitIn], hvis⟩
  | const n us =>
    obtain ⟨N, Us, _, _, rfl⟩ := dE_const hv hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨by simp [NslP, strLitIn], hvis⟩
  | fvar i ty =>
    obtain ⟨hty, t, hdt, rfl⟩ := dE_fvar hv hd
    simp only [hty, dite_true] at hrun
    have := seqW1 (Inv := VisE NslP st)
      (fun b s hr => ih ty hty vis s b t hvis hr hdt)
      (fun s hs hp => hs.insert hd (by simpa [NslP, strLitIn] using hp)) hrun
    simpa [NslP, strLitIn] using this
  | app f a =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, rfl⟩ := dE_app hv hd
    simp only [hf, ha, dite_true] at hrun
    have := seqW2 (Inv := VisE NslP st)
      (fun b s hr => ih f hf vis s b ef hvis hr hdf)
      (fun s hs b s' hr => ih a ha s s' b ea hs hr hda)
      (fun s hs hp hq => hs.insert hd (by
        simp only [NslP, Bool.not_eq_true'] at hp hq
        simp [NslP, strLitIn, hp, hq])) hrun
    simpa [NslP, strLitIn] using this
  | lam ty bd =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, rfl⟩ := dE_lam hv hd
    simp only [hf, ha, dite_true] at hrun
    have := seqW2 (Inv := VisE NslP st)
      (fun b s hr => ih ty hf vis s b ef hvis hr hdf)
      (fun s hs b s' hr => ih bd ha s s' b ea hs hr hda)
      (fun s hs hp hq => hs.insert hd (by
        simp only [NslP, Bool.not_eq_true'] at hp hq
        simp [NslP, strLitIn, hp, hq])) hrun
    simpa [NslP, strLitIn] using this
  | forallE ty bd =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, rfl⟩ := dE_forallE hv hd
    simp only [hf, ha, dite_true] at hrun
    have := seqW2 (Inv := VisE NslP st)
      (fun b s hr => ih ty hf vis s b ef hvis hr hdf)
      (fun s hs b s' hr => ih bd ha s s' b ea hs hr hda)
      (fun s hs hp hq => hs.insert hd (by
        simp only [NslP, Bool.not_eq_true'] at hp hq
        simp [NslP, strLitIn, hp, hq])) hrun
    simpa [NslP, strLitIn] using this
  | letE ty w bd =>
    obtain ⟨h1, h2, h3, et, ew, eb, hd1, hd2, hd3, rfl⟩ := dE_letE hv hd
    simp only [h1, h2, h3, dite_true] at hrun
    have := seqW3 (Inv := VisE NslP st)
      (fun b s hr => ih ty h1 vis s b et hvis hr hd1)
      (fun s hs b s' hr => ih w h2 s s' b ew hs hr hd2)
      (fun s hs b s' hr => ih bd h3 s s' b eb hs hr hd3)
      (fun s hs hp hq ht => hs.insert hd (by
        simp only [NslP, Bool.not_eq_true'] at hp hq ht
        simp [NslP, strLitIn, hp, hq, ht])) hrun
    simpa [NslP, strLitIn, Bool.and_assoc] using this
  | proj sn i x =>
    obtain ⟨hx, N, ex, _, hdx, rfl⟩ := dE_proj hv hd
    simp only [hx, dite_true] at hrun
    have := seqW1 (Inv := VisE NslP st)
      (fun b s hr => ih x hx vis s b ex hvis hr hdx)
      (fun s hs hp => hs.insert hd (by simpa [NslP, strLitIn] using hp)) hrun
    simpa [NslP, strLitIn] using this

/-- **Link of `hasStrLitH`**: its answer is `strLitIn` of the decoded term (con-leche's `hasStrLitGo` as it
reads; see `strLitIn`). -/
theorem hasStrLitH_eq {st : Store} {h : Handle} {e : Expr} (hd : st.decodeE h = some e) {b : Bool}
    (hrun : hasStrLitH st h = some b) : b = strLitIn e := by
  unfold hasStrLitH at hrun
  simp only [Option.map_eq_some_iff] at hrun
  obtain ⟨⟨b', vis'⟩, hr, rfl⟩ := hrun
  have := (nslGo_spec h {} vis' b' e (VisE.empty _ st) hr hd).1
  simp [this, NslP]

/-- con-leche's error classes onto the exits (`invalid` → reject, `notImplemented` → decline). -/
def exitOfError : CheckError → Exit
  | .notImplemented _ => .decline
  | .invalid _ => .reject
  | .internal _ => .exhausted

/-- con-leche's `unresolvedConstsErrorL` with its `partial` string-literal test read as `strLitIn`. -/
def unresolvedConstsErrorS (strOk : Bool) (where_ : String) (e : Expr) : CheckError :=
  if !strOk && strLitIn e then .notImplemented "string literals before the String support declarations"
  else unresolvedConstsError where_ e

/-- The reading is exact wherever `hasStrLitGo` computes what its text says (a hypothesis: no theorem can
open a `partial def`). -/
theorem unresolvedConstsErrorL_eq_S {strOk : Bool} {where_ : String} {e : Expr}
    (hGo : (Expr.hasStrLitGo {} e).1 = strLitIn e) :
    unresolvedConstsErrorL strOk where_ e = unresolvedConstsErrorS strOk where_ e := by
  simp only [unresolvedConstsErrorL, unresolvedConstsErrorS, hGo]

/-- **Link of `unresolvedExitH`**: its exit is the class of con-leche's error (read with `strLitIn`). -/
theorem unresolvedExitH_eq {st : Store} {sorryH : Handle} (hS : SorryH st sorryH) {strOk : Bool}
    {h : Handle} {e : Expr} (hd : st.decodeE h = some e) {x : Exit}
    (hrun : unresolvedExitH st sorryH strOk h = some x) (where_ : String) :
    x = exitOfError (unresolvedConstsErrorS strOk where_ e) := by
  have hrest : ∀ x, (match mentionsSorryH st sorryH h with
      | some true => some Exit.decline
      | some false => some Exit.reject
      | none => none) = some x → x = exitOfError (unresolvedConstsError where_ e) := by
    intro x hx
    cases hm : mentionsSorryH st sorryH h with
    | none => rw [hm] at hx; simp at hx
    | some m =>
      have hm' := mentionsSorryH_eq hS hd hm
      rw [hm] at hx
      cases m with
      | true =>
        simp only [Option.some.injEq] at hx; subst hx
        simp [unresolvedConstsError, ← hm', exitOfError]
      | false =>
        simp only [Option.some.injEq] at hx; subst hx
        simp [unresolvedConstsError, ← hm', exitOfError]
  unfold unresolvedExitH at hrun
  cases hso : strOk with
  | true =>
    rw [hso] at hrun
    simp only [ite_true] at hrun
    simpa [unresolvedConstsErrorS] using hrest x hrun
  | false =>
    rw [hso] at hrun
    simp only [Bool.false_eq_true, ite_false] at hrun
    cases hl : hasStrLitH st h with
    | none => rw [hl] at hrun; simp at hrun
    | some l =>
      have hl' := hasStrLitH_eq hd hl
      rw [hl] at hrun
      cases l with
      | true =>
        simp only [Option.some.injEq] at hrun; subst hrun
        simp [unresolvedConstsErrorS, ← hl', exitOfError]
      | false =>
        simpa [unresolvedConstsErrorS, ← hl'] using hrest x hrun

end ConLecheX86.Link
