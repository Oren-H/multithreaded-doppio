module

public import ConLecheX86.M3a.CloseH
public import ConLecheX86.M3a.AbstractLink
public import ConLecheX86.M3a.WalkGrowLink
public import ConLecheX86.M3k.OpenLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-- **`vs` is the nest open from the depth `d` on**, the oldest first: below the depth 65,536 `vs[i]` stands at the place `d + i` and nowhere before, and has a
name; from there on it has the number `d + i`. -/
structure Nest (st : Store) (vs : List Handle) (d : Nat) : Prop where
  near : ∀ (i : Nat) v, vs[i]? = some v → d + i < 65536 → st.ctx.idxOf? v = some (d + i) ∧ v ≠ 0 ∧ ∃ k T, st.viewE? v = some (.fvar k T) ∧ 2 ^ 29 ≤ k
  far : ∀ (i : Nat) v, vs[i]? = some v → 65536 ≤ d + i → d + i < 2 ^ 29 ∧ ∃ T, st.viewE? v = some (.fvar (d + i) T)

theorem Nest.nil {st : Store} {d : Nat} : Nest st [] d := ⟨fun i v h => by simp at h, fun i v h => by simp at h⟩

theorem Nest.ext {st st' : Store} {vs : List Handle} {d : Nat} (h : Nest st vs d) (hx : Store.Ext st st') : Nest st' vs d :=
  ⟨fun i v hv hi => by
    obtain ⟨h1, h0, k, T, h2, h3⟩ := h.near i v hv hi
    exact ⟨by rw [hx.ctx]; exact h1, h0, k, T, hx.viewE? h2, h3⟩, fun i v hv hi => by
    obtain ⟨h1, T, h2⟩ := h.far i v hv hi
    exact ⟨h1, T, hx.viewE? h2⟩⟩

/-- No name stands at a place from 65,536 on. -/
abbrev NoFar (st : Store) : Prop := ∀ (p : Nat) v, st.ctx[p]? = some v → v ≠ 0 → p < 65536

theorem NoFar.ext {st st' : Store} (h : NoFar st) (hx : Store.Ext st st') : NoFar st' := fun p v hp => h p v (by rw [← hx.ctx]; exact hp)

theorem idxOf_get {l : List Handle} {v : Handle} {p : Nat} (h : l.idxOf? v = some p) : l[p]? = some v := by
  rw [List.idxOf?_eq_some_iff] at h
  obtain ⟨h1, h2, -⟩ := h
  rw [List.getElem?_eq_getElem h1, h2]

/-- A variable's number from the depth 65,536 on is its number in con-leche. -/
theorem NoFar.num {st : Store} (hF : NoFar st) {h k : Nat} (hk : farNum k = true) : numIn st.ctx h k = k := by
  have hk : 65536 ≤ k ∧ k < 2 ^ 29 := by simpa only [farNum, decide_eq_true_eq] using hk
  have h1 : st.ctx[k]?.getD 0 = 0 := by
    cases hp : st.ctx[k]? with
    | none => rfl
    | some v => exact Classical.byContradiction fun h0 => absurd (hF k v hp h0) (by omega)
  simp only [numIn, hk.2, h1, if_true]

/-- A variable of the nest that has a name has its place as number. -/
theorem Nest.num_mem {st : Store} {vs : List Handle} {d j : Nat} (hN : Nest st vs d) {h k T : Nat} (hv : st.viewE? h = some (.fvar k T))
    (hk : ¬ farNum k = true) (hj : vs.idxOf? h = some j) : j < vs.length ∧ numIn st.ctx h k = d + j := by
  have hk : ¬ (65536 ≤ k ∧ k < 2 ^ 29) := by simpa only [farNum, decide_eq_true_eq] using hk
  have h1 := idxOf_get hj
  refine ⟨(List.getElem?_eq_some_iff.mp h1).1, ?_⟩
  by_cases hd : d + j < 65536
  · obtain ⟨h4, -, k', T', h2, h3⟩ := hN.near j h h1 hd
    rw [hv] at h2
    simp only [Option.some.injEq, NodeE.fvar.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    simp only [numIn, Nat.not_lt.mpr h3, if_false, h4]
  · obtain ⟨h4, T', h2⟩ := hN.far j h h1 (by omega)
    rw [hv] at h2
    simp only [Option.some.injEq, NodeE.fvar.injEq] at h2
    exact absurd ⟨by omega, by omega⟩ hk

/-- A variable that is not of the nest has no number of the nest's: a named one, and every one where the nest ends below the depth 65,536. -/
theorem Nest.num_other {st : Store} {vs : List Handle} {d : Nat} (hN : Nest st vs d) (hF : NoFar st) {h k T : Nat} (hv : st.viewE? h = some (.fvar k T))
    (h0 : h ≠ 0) (hk : farNum k = true → d + vs.length ≤ 65536) (hj : ∀ j : Nat, vs[j]? ≠ some h) :
    ¬ (d ≤ numIn st.ctx h k ∧ numIn st.ctx h k < d + vs.length) := by
  rintro ⟨h1, h2⟩
  by_cases hf : farNum k = true
  · rw [hF.num hf] at h1 h2
    have := hk hf
    have hf : 65536 ≤ k ∧ k < 2 ^ 29 := by simpa only [farNum, decide_eq_true_eq] using hf
    omega
  have hf : ¬ (65536 ≤ k ∧ k < 2 ^ 29) := by simpa only [farNum, decide_eq_true_eq] using hf
  obtain ⟨j, hj1⟩ : ∃ j, numIn st.ctx h k = d + j := ⟨numIn st.ctx h k - d, by omega⟩
  have hj2 : j < vs.length := by omega
  have hw := List.getElem?_eq_getElem hj2
  by_cases hd : d + j < 65536
  · obtain ⟨h3', h4, -⟩ := hN.near j _ hw hd
    have h3 := idxOf_get h3'
    have h5 : d + j < st.ctx.length := (List.getElem?_eq_some_iff.mp h3).1
    unfold numIn at hj1
    split at hj1
    · split at hj1
      · rename_i hz
        rw [hj1, h3, Option.getD_some] at hz
        exact h4 hz
      · omega
    · split at hj1
      · rename_i p hp
        subst hj1
        rw [idxOf_get hp] at h3
        exact hj j (by rw [hw, ← h3])
      · omega
  · have h5 := (hN.far j _ hw (by omega)).1
    unfold numIn at hj1
    split at hj1
    · split at hj1 <;> omega
    · split at hj1
      · rename_i p hp
        have := hF p h (idxOf_get hp) h0
        omega
      · omega

theorem idxOf_none {l : List Handle} {v : Handle} (h : l.idxOf? v = none) : ∀ j : Nat, l[j]? ≠ some v := by
  intro j hj
  rw [List.idxOf?_eq_none_iff] at h
  exact h (List.mem_of_getElem? hj)

/-- **A part older than the whole nest holds none of its variables.** -/
theorem Nest.old {st : Store} {vs : List Handle} {d : Nat} (hwf : st.WF) (hN : Nest st vs d) (hF : NoFar st) (hnear : d + vs.length ≤ 65536) : ∀ {E : Expr} {x : Handle} (c : Nat), st.decodeE x = some E →
    (∀ v ∈ vs, x < v) → E.abstractRange d vs.length c = E := by
  intro E
  induction E with
  | bvar i => intro x c _ _; simp [Expr.abstractRange]
  | sort u => intro x c _ _; simp [Expr.abstractRange]
  | const n us => intro x c _ _; simp [Expr.abstractRange]
  | lit l => intro x c _ _; simp [Expr.abstractRange]
  | fvar idx T _ =>
    intro x c hd hlt
    obtain ⟨i, ty, hcode, hv, -, -⟩ := decodeE_fvar_inv hd
    have h1 := hN.num_other hF hv (Nat.ne_of_gt (viewE_pos hwf hv)) (fun _ => hnear) fun j hj => Nat.lt_irrefl _ (hlt x (List.mem_of_getElem? hj))
    rw [← hcode] at h1
    simp only [Expr.abstractRange, h1, if_false]
  | app F A ihf iha =>
    intro x c hd hlt
    obtain ⟨f, a, -, hfl, hal, hf, ha⟩ := decodeE_app_inv hd
    simp only [Expr.abstractRange, ihf c hf fun v hv => Nat.lt_trans hfl (hlt v hv), iha c ha fun v hv => Nat.lt_trans hal (hlt v hv)]
  | lam T B iht ihb =>
    intro x c hd hlt
    obtain ⟨t, b, -, htl, hbl, ht, hb⟩ := decodeE_lam_inv hd
    simp only [Expr.abstractRange, iht c ht fun v hv => Nat.lt_trans htl (hlt v hv), ihb (c + 1) hb fun v hv => Nat.lt_trans hbl (hlt v hv)]
  | forallE T B iht ihb =>
    intro x c hd hlt
    obtain ⟨t, b, -, htl, hbl, ht, hb⟩ := decodeE_forallE_inv hd
    simp only [Expr.abstractRange, iht c ht fun v hv => Nat.lt_trans htl (hlt v hv), ihb (c + 1) hb fun v hv => Nat.lt_trans hbl (hlt v hv)]
  | letE T X B iht ihx ihb =>
    intro x c hd hlt
    obtain ⟨t, y, b, -, htl, hyl, hbl, ht, hy, hb⟩ := decodeE_letE_inv hd
    simp only [Expr.abstractRange, iht c ht fun v hv => Nat.lt_trans htl (hlt v hv), ihx c hy fun v hv => Nat.lt_trans hyl (hlt v hv),
      ihb (c + 1) hb fun v hv => Nat.lt_trans hbl (hlt v hv)]
  | proj N i P ih =>
    intro x c hd hlt
    obtain ⟨nh, eh, -, -, hel, -, he⟩ := decodeE_proj_inv hd
    simp only [Expr.abstractRange, ih c he fun v hv => Nat.lt_trans hel (hlt v hv)]

/-- What a step of the walk gives. -/
abbrev ClRes (st st' : Store) (r : Handle) (X : Expr) : Prop := st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some X

/-- **The walk computes `abstractRange`**, or gives up. -/
theorem clGo_spec {vs : List Handle} {d : Nat} : ∀ (E : Expr) (h c : Nat) (st : Store) (r : Handle) (st' : Store), st.WF → Nest st vs d → NoFar st →
    st.decodeE h = some E → clGo d vs h c st = some (r, st') → ClRes st st' r (E.abstractRange d vs.length c) := by
  have enter : ∀ {E : Expr}, (∀ (h c : Nat) (st : Store) (r : Handle) (st' : Store), st.WF → Nest st vs d → NoFar st →
      st.decodeE h = some E → clGo d vs h c st = some (r, st') → ClRes st st' r (E.abstractRange d vs.length c)) →
      ∀ (x c : Nat) (st : Store) (r : Handle) (st' : Store), st.WF → Nest st vs d → NoFar st → st.decodeE x = some E → clEnter d vs x c st = some (r, st') →
      ClRes st st' r (E.abstractRange d vs.length c) := by
    intro E hgo x c st r st' hwf hN hF hd hrun
    rw [clEnter] at hrun
    split at hrun
    · rename_i hc
      cases hrun
      refine ⟨hwf, Kept.Grows.refl _, ?_⟩
      rcases Bool.or_eq_true_iff.mp hc with h1 | h2
      · rw [abstractRange_cut (fvCut_hasFvar hwf hd h1)]; exact hd
      · obtain ⟨h3, h2⟩ := Bool.and_eq_true_iff.mp h2
        rw [hN.old hwf hF (of_decide_eq_true h3) c hd fun v hv => by simpa using List.all_eq_true.mp h2 v hv]; exact hd
    · exact hgo x c st r st' hwf hN hF hd hrun
  intro E
  induction E with
  | bvar i =>
    intro h c st r st' hwf hN hF hd hrun
    rw [clGo] at hrun
    simp only [decodeE_bvar_inv hd] at hrun
    cases hrun
    exact ⟨hwf, Kept.Grows.refl _, by simpa [Expr.abstractRange] using hd⟩
  | sort u =>
    intro h c st r st' hwf hN hF hd hrun
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
    rw [clGo] at hrun
    simp only [hv] at hrun
    cases hrun
    exact ⟨hwf, Kept.Grows.refl _, by simpa [Expr.abstractRange] using hd⟩
  | const n us =>
    intro h c st r st' hwf hN hF hd hrun
    obtain ⟨nh, ush, hv, -⟩ := decodeE_const_inv hd
    rw [clGo] at hrun
    simp only [hv] at hrun
    cases hrun
    exact ⟨hwf, Kept.Grows.refl _, by simpa [Expr.abstractRange] using hd⟩
  | lit l =>
    intro h c st r st' hwf hN hF hd hrun
    rw [clGo] at hrun
    cases l with
    | natVal v =>
      simp only [decodeE_natLit_inv hd] at hrun
      cases hrun
      exact ⟨hwf, Kept.Grows.refl _, by simpa [Expr.abstractRange] using hd⟩
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact ⟨hwf, Kept.Grows.refl _, by simpa [Expr.abstractRange] using hd⟩
    | byteArrayVal x =>
      obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hd
      simp only [hv] at hrun
      cases hrun
      exact ⟨hwf, Kept.Grows.refl _, by simpa [Expr.abstractRange] using hd⟩
  | fvar idx T _ =>
    intro h c st r st' hwf hN hF hd hrun
    obtain ⟨i, ty, hcode, hv, -, -⟩ := decodeE_fvar_inv hd
    rw [clGo] at hrun
    simp only [hv] at hrun
    split at hrun
    · rename_i hf
      have h2 : idx = i := by rw [hcode, hF.num hf]
      split at hrun
      · rename_i h3
        obtain ⟨g1, g2, g3⟩ := mkBVar_spec hwf hrun
        refine ⟨g1, Kept.intern_grows (v := .e (.bvar _)) hwf trivial hrun, ?_⟩
        rw [g3, ← h2]
        rw [← h2] at h3
        simp only [Expr.abstractRange, h3, and_self, if_true]
      · rename_i h3
        cases hrun
        rw [← h2] at h3
        refine ⟨hwf, Kept.Grows.refl _, ?_⟩
        simp only [Expr.abstractRange, h3, if_false]; exact hd
    rename_i hf
    split at hrun
    · rename_i j hj
      obtain ⟨h1, h2⟩ := hN.num_mem hv hf hj
      obtain ⟨g1, g2, g3⟩ := mkBVar_spec hwf hrun
      refine ⟨g1, Kept.intern_grows (v := .e (.bvar _)) hwf trivial hrun, ?_⟩
      have h3 : d ≤ idx ∧ idx < d + vs.length := by rw [hcode, h2]; omega
      have h4 : c + (vs.length - 1 - j) = c + (d + vs.length - 1 - idx) := by rw [hcode, h2]; omega
      rw [g3, h4]
      simp only [Expr.abstractRange, h3, and_self, if_true]
    · rename_i hj
      cases hrun
      have h1 := hN.num_other hF hv (Nat.ne_of_gt (viewE_pos hwf hv)) (fun h => absurd h hf) (idxOf_none hj)
      rw [← hcode] at h1
      refine ⟨hwf, Kept.Grows.refl _, ?_⟩
      simp only [Expr.abstractRange, h1, if_false]; exact hd
  | app F A ihf iha =>
    intro h c st r st' hwf hN hF hd hrun
    obtain ⟨f, a, hv, hfl, hal, hf, ha⟩ := decodeE_app_inv hd
    rw [clGo] at hrun
    simp only [hv, dif_pos hfl, dif_pos hal] at hrun
    split at hrun
    · cases hrun
    rename_i f' s₁ hr₁
    obtain ⟨w₁, x₁, d₁⟩ := enter ihf f c st f' s₁ hwf hN hF hf hr₁
    split at hrun
    · cases hrun
    rename_i a' s₂ hr₂
    obtain ⟨w₂, x₂, d₂⟩ := enter iha a c s₁ a' s₂ w₁ (hN.ext x₁.ext) (hF.ext x₁.ext) (decodeE_ext x₁.ext ha) hr₂
    obtain ⟨w₃, x₃, d₃⟩ := grows_mkApp w₂ (decodeE_ext x₂.ext d₁) d₂ hrun
    exact ⟨w₃, (x₁.trans x₂).trans x₃, by simpa [Expr.abstractRange] using d₃⟩
  | lam T B iht ihb =>
    intro h c st r st' hwf hN hF hd hrun
    obtain ⟨t, b, hv, htl, hbl, ht, hb⟩ := decodeE_lam_inv hd
    rw [clGo] at hrun
    simp only [hv, dif_pos htl, dif_pos hbl] at hrun
    split at hrun
    case isFalse => cases hrun
    split at hrun
    · cases hrun
    rename_i t' s₁ hr₁
    obtain ⟨w₁, x₁, d₁⟩ := enter iht t c st t' s₁ hwf hN hF ht hr₁
    split at hrun
    · cases hrun
    rename_i b' s₂ hr₂
    obtain ⟨w₂, x₂, d₂⟩ := enter ihb b (c + 1) s₁ b' s₂ w₁ (hN.ext x₁.ext) (hF.ext x₁.ext) (decodeE_ext x₁.ext hb) hr₂
    obtain ⟨w₃, x₃, d₃⟩ := grows_mkLam w₂ (decodeE_ext x₂.ext d₁) d₂ hrun
    exact ⟨w₃, (x₁.trans x₂).trans x₃, by simpa [Expr.abstractRange] using d₃⟩
  | forallE T B iht ihb =>
    intro h c st r st' hwf hN hF hd hrun
    obtain ⟨t, b, hv, htl, hbl, ht, hb⟩ := decodeE_forallE_inv hd
    rw [clGo] at hrun
    simp only [hv, dif_pos htl, dif_pos hbl] at hrun
    split at hrun
    case isFalse => cases hrun
    split at hrun
    · cases hrun
    rename_i t' s₁ hr₁
    obtain ⟨w₁, x₁, d₁⟩ := enter iht t c st t' s₁ hwf hN hF ht hr₁
    split at hrun
    · cases hrun
    rename_i b' s₂ hr₂
    obtain ⟨w₂, x₂, d₂⟩ := enter ihb b (c + 1) s₁ b' s₂ w₁ (hN.ext x₁.ext) (hF.ext x₁.ext) (decodeE_ext x₁.ext hb) hr₂
    obtain ⟨w₃, x₃, d₃⟩ := grows_mkForallE w₂ (decodeE_ext x₂.ext d₁) d₂ hrun
    exact ⟨w₃, (x₁.trans x₂).trans x₃, by simpa [Expr.abstractRange] using d₃⟩
  | letE T X B iht ihx ihb =>
    intro h c st r st' hwf hN hF hd hrun
    obtain ⟨t, x, b, hv, htl, hxl, hbl, ht, hx, hb⟩ := decodeE_letE_inv hd
    rw [clGo] at hrun
    simp only [hv, dif_pos htl, dif_pos hxl, dif_pos hbl] at hrun
    split at hrun
    case isFalse => cases hrun
    split at hrun
    · cases hrun
    rename_i t' s₁ hr₁
    obtain ⟨w₁, x₁, d₁⟩ := enter iht t c st t' s₁ hwf hN hF ht hr₁
    split at hrun
    · cases hrun
    rename_i y' s₂ hr₂
    obtain ⟨w₂, x₂, d₂⟩ := enter ihx x c s₁ y' s₂ w₁ (hN.ext x₁.ext) (hF.ext x₁.ext) (decodeE_ext x₁.ext hx) hr₂
    split at hrun
    · cases hrun
    rename_i b' s₃ hr₃
    obtain ⟨w₃, x₃, d₃⟩ := enter ihb b (c + 1) s₂ b' s₃ w₂ (hN.ext (x₁.trans x₂).ext) (hF.ext (x₁.trans x₂).ext) (decodeE_ext (x₁.trans x₂).ext hb) hr₃
    obtain ⟨w₄, x₄, d₄⟩ := grows_mkLetE w₃ (decodeE_ext (x₂.trans x₃).ext d₁) (decodeE_ext x₃.ext d₂) d₃ hrun
    exact ⟨w₄, ((x₁.trans x₂).trans x₃).trans x₄, by simpa [Expr.abstractRange] using d₄⟩
  | proj N i P ih =>
    intro h c st r st' hwf hN hF hd hrun
    obtain ⟨nh, eh, hv, -, hel, hn, he⟩ := decodeE_proj_inv hd
    rw [clGo] at hrun
    simp only [hv, dif_pos hel] at hrun
    split at hrun
    · cases hrun
    rename_i e' s₁ hr₁
    obtain ⟨w₁, x₁, d₁⟩ := enter ih eh c st e' s₁ hwf hN hF he hr₁
    obtain ⟨w₂, x₂, d₂⟩ := grows_mkProj w₁ (decodeN_ext x₁.ext hn) d₁ hrun
    exact ⟨w₂, x₁.trans x₂, by simpa [Expr.abstractRange] using d₂⟩

/-- **`closeW d vs e` is `abstractRange (decode e) d n`.** -/
theorem closeW_spec {vs : List Handle} {d : Nat} {st st' : Store} {e r : Handle} {c : Nat} {E : Expr} (hwf : st.WF) (hN : Nest st vs d) (hF : NoFar st)
    (hd : st.decodeE e = some E) (hrun : closeW d vs e c st = some (r, st')) : ClRes st st' r (E.abstractRange d vs.length c) := by
  unfold closeW at hrun
  split at hrun
  · rename_i h0
    cases hrun
    exact ⟨hwf, Kept.Grows.refl _, by rw [h0, abstractRange_zero']; exact hd⟩
  · rw [clEnter] at hrun
    split at hrun
    · rename_i hc
      cases hrun
      refine ⟨hwf, Kept.Grows.refl _, ?_⟩
      rcases Bool.or_eq_true_iff.mp hc with h1 | h2
      · rw [abstractRange_cut (fvCut_hasFvar hwf hd h1)]; exact hd
      · obtain ⟨h3, h2⟩ := Bool.and_eq_true_iff.mp h2
        rw [hN.old hwf hF (of_decide_eq_true h3) c hd fun v hv => by simpa using List.all_eq_true.mp h2 v hv]; exact hd
    · exact clGo_spec E e c st r st' hwf hN hF hd hrun

variable {P env : Env} {fe : EnvV}

theorem closeH_runs {s₀ : RState} {vs : List Handle} {d : Nat} {e : Handle} {E : Expr} (hs : KOKL P env fe s₀) (hN : Nest s₀.store vs d)
    (he : s₀.store.decodeE e = some E) : RunsA P env fe s₀ (closeH d vs e) (fun st r => st.decodeE r = some (E.abstractRange d vs.length)) := by
  intro r s' hr
  obtain ⟨st', h1, rfl⟩ := open_runW_ok hr
  obtain ⟨w, x, h2⟩ := closeW_spec hs.wf hN (fun p v hp h0 => (hs.names.entry p v hp h0).1) he h1
  exact ⟨hs.grow w x, x.ext, h2⟩

/-- **An opening behind the nest makes it one longer.** -/
theorem Nest.snoc {s₀ s₁ : RState} {vs : List Handle} {d₀ d : Nat} {v : Handle} {DOM : Expr} (hN : Nest s₀.store vs d₀) (hd : d = d₀ + vs.length)
    (h : OpenOK P env fe s₀ s₁ d v DOM) : Nest s₁.store (vs ++ [v]) d₀ := by
  subst hd
  constructor
  · intro i w hw hi'
    rcases snoc_get_some rfl hw with ⟨hi, h1⟩ | ⟨rfl, rfl⟩
    · obtain ⟨h4, h0, k, T, h2, h3⟩ := hN.near i w h1 hi'
      exact ⟨h.older _ w h4 (by omega) h0, h0, k, T, h.ext.viewE? (st := s₀.store.withCtx s₁.store.ctx) h2, h3⟩
    · rcases h.place with ⟨-, h1⟩ | ⟨h1, -⟩
      · exact h1
      · omega
  · intro i w hw hi'
    rcases snoc_get_some rfl hw with ⟨hi, h1⟩ | ⟨rfl, rfl⟩
    · obtain ⟨h4, T, h2⟩ := hN.far i w h1 hi'
      exact ⟨h4, T, h.ext.viewE? (st := s₀.store.withCtx s₁.store.ctx) h2⟩
    · rcases h.place with ⟨h1, -⟩ | ⟨-, h1⟩
      · omega
      · exact ⟨h.low, h1⟩

/-- The nest of one opened binder. -/
theorem OpenOK.nest {s₀ s₁ : RState} {d : Nat} {v : Handle} {DOM : Expr} (h : OpenOK P env fe s₀ s₁ d v DOM) : Nest s₁.store [v] d :=
  Nest.nil.snoc rfl h

end ConLecheX86.Link
