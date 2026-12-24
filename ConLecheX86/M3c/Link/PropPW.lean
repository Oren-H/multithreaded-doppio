module

public import ConLecheX86.M3c.PropPW
public import ConLecheX86.M3b.Runs
public import ConLecheX86.M3a.SubstLLink
public import ConLecheX86.M3k.Grow
public import ConLecheX86.M1.Link
public import ConLecheX86.M4a.NamesLink
public import ConLeche.Verify.PropWhen

@[expose] public section

namespace ConLecheX86.Link.M3c

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV} {s₀ : RState}

namespace PropRdL

/-! ## Run equations of the reads -/

theorem bind_det {α β : Type} {c : RM α} {f : α → RM β} {R : Store → β → Prop} {a₀ : α}
    (hc : c s₀ = .ok (a₀, s₀)) (hf : Runs P env fe s₀ (f a₀) R) : Runs P env fe s₀ (c >>= f) R := by
  refine Runs.bind_read (fun a s₁ h => ?_) (fun a h => ?_)
  · rw [hc] at h; cases h; rfl
  · rw [hc] at h; cases h; exact hf

theorem readS_run {α : Type} {f : Store → Option α} {s : RState} {a : α} (h : f s.store = some a) :
    Red.readS f s = .ok (a, s) := by
  unfold Red.readS; rm_simp [h]

theorem decLH_run {u : H} {U : Level} {s : RState} (h : s.store.decodeL u = some U) :
    decLH u s = .ok (U, s) := by
  unfold decLH; rm_simp [h]

theorem decLsH_run {u : H} {U : List Level} {s : RState} (h : s.store.decodeLs u = some U) :
    decLsH u s = .ok (U, s) := by
  unfold decLsH; rm_simp [h]

theorem decNsH_run {u : List H} {U : List Name} {s : RState} (h : s.store.decNs u = some U) :
    decNsH u s = .ok (U, s) := by
  unfold decNsH; rm_simp [h]

/-! ## Decodes and views -/

theorem view_some {st : Store} {h : H} {E : Expr} (hd : st.decodeE h = some E) :
    ∃ v, st.viewE? h = some v := by
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE.eq_def, hv] at hd; cases hd
  | some v => exact ⟨v, rfl⟩

theorem not_app_of {st : Store} {h : H} {v : NodeE} {E : Expr} (hv : st.viewE? h = some v)
    (hd : st.decodeE h = some E) (hn : ∀ f a, v = .app f a → False) : ∀ F A, E ≠ .app F A := by
  rintro F A rfl
  obtain ⟨f, a, hv', -⟩ := decodeE_app_inv hd
  rw [hv] at hv'; cases hv'; exact hn f a rfl

theorem not_const_of {st : Store} {h : H} {v : NodeE} {E : Expr} (hv : st.viewE? h = some v)
    (hd : st.decodeE h = some E) (hn : ∀ n us, v = .const n us → False) : ∀ N US, E ≠ .const N US := by
  rintro N US rfl
  obtain ⟨n, us, hv', -⟩ := decodeE_const_inv hd
  rw [hv] at hv'; cases hv'; exact hn n us rfl

theorem not_fvar_of {st : Store} {h : H} {v : NodeE} {E : Expr} (hv : st.viewE? h = some v)
    (hd : st.decodeE h = some E) (hn : ∀ i t, v = .fvar i t → False) : ∀ i T, E ≠ .fvar i T := by
  rintro i T rfl
  obtain ⟨n, t, -, hv', -⟩ := decodeE_fvar_inv hd
  rw [hv] at hv'; cases hv'; exact hn n t rfl

theorem not_bvar_of {st : Store} {h : H} {v : NodeE} {E : Expr} (hv : st.viewE? h = some v)
    (hd : st.decodeE h = some E) (hn : ∀ i, v = .bvar i → False) : ∀ i, E ≠ .bvar i := by
  rintro i rfl
  have hv' := decodeE_bvar_inv hd
  rw [hv] at hv'; cases hv'; exact hn i rfl

theorem not_sort_of {st : Store} {h : H} {v : NodeE} {E : Expr} (hv : st.viewE? h = some v)
    (hd : st.decodeE h = some E) (hn : ∀ u, v = .sort u → False) : ∀ U, E ≠ .sort U := by
  rintro U rfl
  obtain ⟨u, hv', -⟩ := decodeE_sort_inv hd
  rw [hv] at hv'; cases hv'; exact hn u rfl

theorem not_forallE_of {st : Store} {h : H} {v : NodeE} {E : Expr} (hv : st.viewE? h = some v)
    (hd : st.decodeE h = some E) (hn : ∀ t b, v = .forallE t b → False) :
    ∀ T B, E ≠ .forallE T B := by
  rintro T B rfl
  obtain ⟨t, b, hv', -⟩ := decodeE_forallE_inv hd
  rw [hv] at hv'; cases hv'; exact hn t b rfl

theorem not_lam_of {st : Store} {h : H} {v : NodeE} {E : Expr} (hv : st.viewE? h = some v)
    (hd : st.decodeE h = some E) (hn : ∀ t b, v = .lam t b → False) : ∀ T B, E ≠ .lam T B := by
  rintro T B rfl
  obtain ⟨t, b, hv', -⟩ := decodeE_lam_inv hd
  rw [hv] at hv'; cases hv'; exact hn t b rfl

theorem not_letE_of {st : Store} {h : H} {v : NodeE} {E : Expr} (hv : st.viewE? h = some v)
    (hd : st.decodeE h = some E) (hn : ∀ t x b, v = .letE t x b → False) :
    ∀ T X B, E ≠ .letE T X B := by
  rintro T X B rfl
  obtain ⟨t, x, b, hv', -⟩ := decodeE_letE_inv hd
  rw [hv] at hv'; cases hv'; exact hn t x b rfl

theorem not_natLit_of {st : Store} {h : H} {v : NodeE} {E : Expr} (hv : st.viewE? h = some v)
    (hd : st.decodeE h = some E) (hn : ∀ n, v = .natLit n → False) : ∀ n, E ≠ .lit (.natVal n) := by
  rintro n rfl
  have hv' := decodeE_natLit_inv hd
  rw [hv] at hv'; cases hv'; exact hn n rfl

theorem not_strLit_of {st : Store} {h : H} {v : NodeE} {E : Expr} (hv : st.viewE? h = some v)
    (hd : st.decodeE h = some E) (hn : ∀ x, v = .strLit x → False) : ∀ s, E ≠ .lit (.strVal s) := by
  rintro s rfl
  obtain ⟨x, hv', -⟩ := decodeE_strLit_inv hd
  rw [hv] at hv'; cases hv'; exact hn x rfl

theorem not_byteLit_of {st : Store} {h : H} {v : NodeE} {E : Expr} (hv : st.viewE? h = some v)
    (hd : st.decodeE h = some E) (hn : ∀ x, v = .strLit x → False) : ∀ b, E ≠ .lit (.byteArrayVal b) := by
  rintro b rfl
  obtain ⟨x, hv', -⟩ := decodeE_byteLit_inv hd
  rw [hv] at hv'; cases hv'; exact hn x rfl

theorem not_proj_of {st : Store} {h : H} {v : NodeE} {E : Expr} (hv : st.viewE? h = some v)
    (hd : st.decodeE h = some E) (hn : ∀ n i x, v = .proj n i x → False) :
    ∀ N i X, E ≠ .proj N i X := by
  rintro N i X rfl
  obtain ⟨n, x, hv', -⟩ := decodeE_proj_inv hd
  rw [hv] at hv'; cases hv'; exact hn n i x rfl

theorem appFnS_spec {st : Store} (hwf : st.WF) {E : Expr} {h : H} (hd : st.decodeE h = some E) :
    ∃ f, Red.appFnS st h = some f ∧ st.decodeE f = some E.getAppFn := by
  induction E generalizing h with
  | app F A ihF _ =>
    obtain ⟨f, a, hv, hf, -, hdf, -⟩ := decodeE_app_inv hd
    obtain ⟨g, hg, hdg⟩ := ihF hdf
    exact ⟨g, by rw [Red.appFnS, hv]; simp [hf, hg], hdg⟩
  | _ =>
    obtain ⟨v, hv⟩ := view_some hd
    refine ⟨h, ?_, hd⟩
    rw [Red.appFnS, hv]
    cases v with
    | app f a =>
      have h0 := decodeE_of_view hwf hv
      rw [hd] at h0
      obtain ⟨_, _, _, _, h1⟩ := opt2_eq_some.mp h0.symm
      cases h1
    | _ => rfl

theorem decodeList_cons {st : Store} {a : H} {l : List H} {A : Expr} {L : List Expr}
    (ha : st.decodeE a = some A) (hl : st.decodeList l = some L) :
    st.decodeList (a :: l) = some (A :: L) := by
  unfold Store.decodeList at hl ⊢; simp [List.mapM_cons, ha, hl]

theorem appArgsAccS_spec {st : Store} (hwf : st.WF) {E : Expr} {h : H} {acc : List H} {As : List Expr}
    (hd : st.decodeE h = some E) (ha : st.decodeList acc = some As) :
    ∃ l, Red.appArgsAccS st h acc = some l ∧ st.decodeList l = some (E.getAppArgs ++ As) := by
  induction E generalizing h acc As with
  | app F A ihF _ =>
    obtain ⟨f, a, hv, hf, -, hdf, hda⟩ := decodeE_app_inv hd
    obtain ⟨l, hl, hdl⟩ := ihF hdf (decodeList_cons hda ha)
    refine ⟨l, by rw [Red.appArgsAccS, hv]; simp [hf, hl], ?_⟩
    rw [hdl]; simp [Expr.getAppArgs]
  | _ =>
    obtain ⟨v, hv⟩ := view_some hd
    refine ⟨acc, ?_, by simpa [Expr.getAppArgs] using ha⟩
    rw [Red.appArgsAccS, hv]
    cases v with
    | app f a =>
      have h0 := decodeE_of_view hwf hv
      rw [hd] at h0
      obtain ⟨_, _, _, _, h1⟩ := opt2_eq_some.mp h0.symm
      cases h1
    | _ => rfl

theorem numArgsS_spec {st : Store} (hwf : st.WF) {E : Expr} {h : H} {n : Nat}
    (hd : st.decodeE h = some E) : Red.numArgsS st h n = some (E.getAppArgs.length + n) := by
  induction E generalizing h n with
  | app F A ihF _ =>
    obtain ⟨f, a, hv, hf, -, hdf, -⟩ := decodeE_app_inv hd
    rw [Red.numArgsS, hv]; simp only [hf, ↓reduceIte, ihF hdf, Expr.getAppArgs,
      List.length_append, List.length_singleton]
    congr 1; omega
  | _ =>
    obtain ⟨v, hv⟩ := view_some hd
    rw [Red.numArgsS, hv]
    cases v with
    | app f a =>
      have h0 := decodeE_of_view hwf hv
      rw [hd] at h0
      obtain ⟨_, _, _, _, h1⟩ := opt2_eq_some.mp h0.symm
      cases h1
    | _ => simp [Expr.getAppArgs]

theorem numArgs_eq (E : Expr) : E.numArgs = E.getAppArgs.length := by
  induction E with
  | app F A ihF _ => simp [Expr.numArgs, Expr.getAppArgs, ihF]
  | _ => rfl

theorem appFn_run {s : RState} {e : H} {E : Expr} (hwf : s.store.WF) (he : s.store.decodeE e = some E) :
    ∃ f, Red.appFn e s = .ok (f, s) ∧ s.store.decodeE f = some E.getAppFn := by
  obtain ⟨f, hf, hd⟩ := appFnS_spec hwf he
  exact ⟨f, readS_run hf, hd⟩

theorem appArgs_run {s : RState} {e : H} {E : Expr} (hwf : s.store.WF) (he : s.store.decodeE e = some E) :
    ∃ l, Red.appArgs e s = .ok (l, s) ∧ s.store.decodeList l = some E.getAppArgs := by
  obtain ⟨l, hl, hd⟩ := appArgsAccS_spec hwf he (acc := []) (As := []) (by simp [Store.decodeList])
  exact ⟨l, readS_run hl, by simpa using hd⟩

theorem numArgs_run {s : RState} {e : H} {E : Expr} (hwf : s.store.WF) (he : s.store.decodeE e = some E) :
    Red.numArgs e s = .ok (E.numArgs, s) := by
  rw [numArgs_eq]; exact readS_run (numArgsS_spec hwf he)

theorem decodeList_length {st : Store} : ∀ {l : List H} {L : List Expr}, st.decodeList l = some L →
    l.length = L.length
  | [], L, h => by simp [Store.decodeList] at h; subst h; rfl
  | a :: l, L, h => by
    unfold Store.decodeList at h
    rw [List.mapM_cons] at h
    cases ha : st.decodeE a with
    | none => simp [ha] at h
    | some A =>
      cases hl : l.mapM st.decodeE with
      | none => simp [ha, hl] at h
      | some L' =>
        simp [ha, hl] at h; subst h
        simp [decodeList_length (l := l) (L := L') hl]

theorem decodeList_getD {st : Store} {e : H} {E : Expr} (he : st.decodeE e = some E) :
    ∀ {l : List H} {L : List Expr} (i : Nat), st.decodeList l = some L →
      st.decodeE (l.getD i e) = some (L.getD i E)
  | [], L, i, h => by simp [Store.decodeList] at h; subst h; simpa using he
  | a :: l, L, i, h => by
    unfold Store.decodeList at h
    rw [List.mapM_cons] at h
    cases ha : st.decodeE a with
    | none => simp [ha] at h
    | some A =>
      cases hl : l.mapM st.decodeE with
      | none => simp [ha, hl] at h
      | some L' =>
        simp [ha, hl] at h; subst h
        cases i with
        | zero => simpa using ha
        | succ i => simpa using decodeList_getD he (l := l) (L := L') i hl

/-! ## The environment view -/

theorem decCV_parts {st : Store} {cv : CValH} {CV : ConstantVal} (h : st.decCV cv = some CV) :
    st.decodeN cv.name = some CV.name ∧ st.decNs cv.lps = some CV.levelParams ∧
      st.decodeE cv.type = some CV.type := by
  unfold Store.decCV at h
  cases h1 : st.decodeN cv.name <;> cases h2 : st.decNs cv.lps <;> cases h3 : st.decodeE cv.type <;>
    simp_all [bind, Option.bind] <;> subst h <;> simp

theorem decCI_cv {st : Store} {ci : CInfoH} {CI : ConstantInfo} (h : st.decCI ci = some CI) :
    st.decCV ci.cv = some CI.toConstantVal := by
  cases ci <;> simp only [Store.decCI, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h <;>
    simp only [CInfoH.cv]
  all_goals
    obtain ⟨CV, hCV, h⟩ := h
    first
    | (subst h; exact hCV)
    | (obtain ⟨_, _, rfl⟩ := h; exact hCV)

/-- A decoded definition record. -/
theorem decCI_defn {st : Store} {cv : CValH} {v : H} {hint : ReducibilityHint} {CI : ConstantInfo}
    (h : st.decCI (.defnInfo cv v hint) = some CI) :
    ∃ CV V, CI = .defnInfo CV V hint ∧ st.decCV cv = some CV ∧ st.decodeE v = some V := by
  simp only [Store.decCI, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨CV, hCV, V, hV, rfl⟩ := h
  exact ⟨CV, V, rfl, hCV, hV⟩

/-- A decoded record that is not a definition is not one. -/
theorem decCI_not_defn {st : Store} {ci : CInfoH} {CI : ConstantInfo} (h : st.decCI ci = some CI)
    (hn : ∀ cv v hint, ci = .defnInfo cv v hint → False) :
    ∀ CV V hint, CI ≠ .defnInfo CV V hint := by
  intro CV V hint hCI
  subst hCI
  cases ci <;> simp only [Store.decCI, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  all_goals first
    | (obtain ⟨_, _, _, _, h⟩ := h; cases h; first | done | exact hn _ _ _ rfl)
    | (obtain ⟨_, _, h⟩ := h; cases h; done)

theorem decNs_length {st : Store} : ∀ {l : List H} {L : List Name}, st.decNs l = some L →
    l.length = L.length
  | [], L, h => by simp [Store.decNs] at h; subst h; rfl
  | a :: l, L, h => by
    unfold Store.decNs at h
    rw [List.mapM_cons] at h
    cases ha : st.decodeN a with
    | none => simp [ha] at h
    | some A =>
      cases hl : l.mapM st.decodeN with
      | none => simp [ha, hl] at h
      | some L' =>
        simp [ha, hl] at h; subst h
        simp [decNs_length (l := l) (L := L') hl]

theorem decNs_ext' {st st' : Store} (hx : st.Ext st') : ∀ {l : List H} {L : List Name},
    st.decNs l = some L → st'.decNs l = some L
  | [], L, h => h
  | a :: l, L, h => by
    unfold Store.decNs at h ⊢
    rw [List.mapM_cons] at h ⊢
    cases ha : st.decodeN a with
    | none => simp [ha] at h
    | some A =>
      cases hl : l.mapM st.decodeN with
      | none => simp [ha, hl] at h
      | some L' =>
        simp [ha, hl] at h; subst h
        have := decNs_ext' hx (l := l) (L := L') hl
        unfold Store.decNs at this
        simp [decodeN_ext hx ha, this]

theorem find_some (hs : KOK P env fe s₀) {c : H} {C : Name} (hc : s₀.store.decodeN c = some C)
    {ci : CInfoH} (hf : fe.findV s₀.store c = some ci) :
    ∃ CI, s₀.store.decCI ci = some CI ∧ env.find? C = some CI := by
  have h1 := hs.view.find c C hc
  rw [hf] at h1
  obtain ⟨CI, hCI⟩ := Option.isSome_iff_exists.mp (findV_decCI_isSome hs.view hf)
  rw [Option.bind_some, hCI] at h1
  exact ⟨CI, hCI, h1.symm⟩

theorem find_none (hs : KOK P env fe s₀) {c : H} {C : Name} (hc : s₀.store.decodeN c = some C)
    (hf : fe.findV s₀.store c = none) : env.find? C = none := by
  have h1 := hs.view.find c C hc
  rw [hf] at h1
  exact h1.symm

/-! ## A view read off the decode, one lemma per node kind -/

theorem view_app {st : Store} (hwf : st.WF) {h f a : H} {E : Expr} (hv : st.viewE? h = some (.app f a))
    (hd : st.decodeE h = some E) :
    ∃ F A, E = .app F A ∧ st.decodeE f = some F ∧ st.decodeE a = some A := by
  have h0 := decodeE_of_view hwf hv; rw [hd] at h0
  obtain ⟨F, A, h1, h2, rfl⟩ := opt2_eq_some.mp h0.symm
  exact ⟨F, A, rfl, h1, h2⟩

theorem view_lam {st : Store} (hwf : st.WF) {h t b : H} {E : Expr} (hv : st.viewE? h = some (.lam t b))
    (hd : st.decodeE h = some E) :
    ∃ T B, E = .lam T B ∧ st.decodeE t = some T ∧ st.decodeE b = some B := by
  have h0 := decodeE_of_view hwf hv; rw [hd] at h0
  obtain ⟨T, B, h1, h2, rfl⟩ := opt2_eq_some.mp h0.symm
  exact ⟨T, B, rfl, h1, h2⟩

theorem view_forallE {st : Store} (hwf : st.WF) {h t b : H} {E : Expr}
    (hv : st.viewE? h = some (.forallE t b)) (hd : st.decodeE h = some E) :
    ∃ T B, E = .forallE T B ∧ st.decodeE t = some T ∧ st.decodeE b = some B := by
  have h0 := decodeE_of_view hwf hv; rw [hd] at h0
  obtain ⟨T, B, h1, h2, rfl⟩ := opt2_eq_some.mp h0.symm
  exact ⟨T, B, rfl, h1, h2⟩

theorem view_letE {st : Store} (hwf : st.WF) {h t x b : H} {E : Expr}
    (hv : st.viewE? h = some (.letE t x b)) (hd : st.decodeE h = some E) :
    ∃ T X B, E = .letE T X B ∧ st.decodeE t = some T ∧ st.decodeE x = some X ∧
      st.decodeE b = some B := by
  have h0 := decodeE_of_view hwf hv; rw [hd] at h0
  obtain ⟨T, X, B, h1, h2, h3, rfl⟩ := opt3_eq_some.mp h0.symm
  exact ⟨T, X, B, rfl, h1, h2, h3⟩

theorem view_const {st : Store} (hwf : st.WF) {h n us : H} {E : Expr}
    (hv : st.viewE? h = some (.const n us)) (hd : st.decodeE h = some E) :
    ∃ N US, E = .const N US ∧ st.decodeN n = some N ∧ st.decodeLs us = some US := by
  have h0 := decodeE_of_view hwf hv; rw [hd] at h0
  obtain ⟨N, US, h1, h2, rfl⟩ := opt2_eq_some.mp h0.symm
  exact ⟨N, US, rfl, h1, h2⟩

theorem view_proj {st : Store} (hwf : st.WF) {h n x : H} {i : Nat} {E : Expr}
    (hv : st.viewE? h = some (.proj n i x)) (hd : st.decodeE h = some E) :
    ∃ N X, E = .proj N i X ∧ st.decodeN n = some N ∧ st.decodeE x = some X := by
  have h0 := decodeE_of_view hwf hv; rw [hd] at h0
  obtain ⟨N, X, h1, h2, rfl⟩ := opt2_eq_some.mp h0.symm
  exact ⟨N, X, rfl, h1, h2⟩

theorem view_fvar {st : Store} (hwf : st.WF) {h t : H} {i : Nat} {E : Expr}
    (hv : st.viewE? h = some (.fvar i t)) (hd : st.decodeE h = some E) :
    ∃ T, E = .fvar (Store.numIn st.ctx h i) T ∧ st.decodeE t = some T := by
  have h0 := decodeE_of_view hwf hv; rw [hd] at h0
  obtain ⟨T, h1, rfl⟩ := Option.map_eq_some_iff.mp h0.symm
  exact ⟨T, rfl, h1⟩

theorem view_sort {st : Store} (hwf : st.WF) {h u : H} {E : Expr}
    (hv : st.viewE? h = some (.sort u)) (hd : st.decodeE h = some E) :
    ∃ U, E = .sort U ∧ st.decodeL u = some U := by
  have h0 := decodeE_of_view hwf hv; rw [hd] at h0
  obtain ⟨U, h1, rfl⟩ := Option.map_eq_some_iff.mp h0.symm
  exact ⟨U, rfl, h1⟩

theorem view_bvar {st : Store} (hwf : st.WF) {h : H} {i : Nat} {E : Expr}
    (hv : st.viewE? h = some (.bvar i)) (hd : st.decodeE h = some E) : E = .bvar i := by
  have h0 := decodeE_of_view hwf hv; rw [hd] at h0
  simpa using h0

theorem view_natLit {st : Store} (hwf : st.WF) {h : H} {n : Nat} {E : Expr}
    (hv : st.viewE? h = some (.natLit n)) (hd : st.decodeE h = some E) : E = .lit (.natVal n) := by
  have h0 := decodeE_of_view hwf hv; rw [hd] at h0
  simpa using h0

theorem view_strLit {st : Store} (hwf : st.WF) {h x : H} {E : Expr}
    (hv : st.viewE? h = some (.strLit x)) (hd : st.decodeE h = some E) :
    ∃ l, E = .lit l ∧ ∀ n, l ≠ .natVal n := by
  obtain ⟨l, hl, hn⟩ := decodeE_strLit_lit hwf hv
  rw [hd] at hl
  exact ⟨l, Option.some.inj hl, hn⟩

/-! ## Optional handles against optional terms -/

def OD (st : Store) : Option H → Option Expr → Prop
  | none, none => True
  | some h, some X => st.decodeE h = some X
  | _, _ => False

theorem lamProjH_spec (hs : KOKL P env fe s₀) (h : H) : ∀ {k : Nat} {X : Expr},
    s₀.store.decodeE h = some X → Runs P env fe s₀ (lamProjH? k h) (fun _ x => x = lamProj? k X) := by
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro k X hd
  obtain ⟨v, hv⟩ := view_some hd
  rw [lamProjH?]
  refine bind_det (viewE_ok.mpr ⟨hv, rfl⟩) ?_
  split
  · rename_i t b
    obtain ⟨T, B, rfl, -, hB⟩ := view_lam hs.wf hv hd
    split
    · rename_i hb
      exact ih b hb hB
    · exact Runs.throw'
  · rename_i j
    obtain rfl := view_bvar hs.wf hv hd
    exact Runs.pure' hs rfl
  · rename_i hn1 hn2
    refine Runs.pure' hs ?_
    cases X <;> first | rfl | exact absurd rfl (not_lam_of hv hd hn1 _ _) |
      exact absurd rfl (not_bvar_of hv hd hn2 _)

theorem binderDomH_spec (k : Nat) : ∀ {s₀ : RState} {e : H} {E : Expr}, KOKL P env fe s₀ →
    s₀.store.decodeE e = some E →
    Runs P env fe s₀ (binderDomH k e) (fun st o => OD st o (E.binderDom k)) := by
  induction k with
  | zero =>
    intro s₀ e E hs he
    obtain ⟨v, hv⟩ := view_some he
    rw [binderDomH]
    refine bind_det (viewE_ok.mpr ⟨hv, rfl⟩) ?_
    split
    · rename_i a b
      obtain ⟨A, B, rfl, hA, -⟩ := view_forallE hs.wf hv he
      exact Runs.pure' hs hA
    · rename_i hn
      refine Runs.pure' hs ?_
      cases E <;> first | trivial | exact absurd rfl (not_forallE_of hv he hn _ _)
  | succ k ih =>
    intro s₀ e E hs he
    obtain ⟨v, hv⟩ := view_some he
    rw [binderDomH]
    refine bind_det (viewE_ok.mpr ⟨hv, rfl⟩) ?_
    split
    · rename_i a b
      obtain ⟨A, B, rfl, -, hB⟩ := view_forallE hs.wf hv he
      exact ih hs hB
    · rename_i hn
      refine Runs.pure' hs ?_
      cases E <;> first | trivial | exact absurd rfl (not_forallE_of hv he hn _ _)

theorem unwrapIdDefsH_spec (fuel : Nat) : ∀ {s₀ : RState} {e : H} {E : Expr}, KOKL P env fe s₀ →
    s₀.store.decodeE e = some E →
    Runs P env fe s₀ (unwrapIdDefsH fe fuel e)
      (fun st r => st.decodeE r = some (unwrapIdDefs env.find? fuel E)) := by
  induction fuel with
  | zero =>
    intro s₀ e E hs he
    exact Runs.pure' hs he
  | succ fuel ih =>
    intro s₀ e E hs he
    obtain ⟨f, hf, hdf⟩ := appFn_run hs.wf he
    obtain ⟨v, hv⟩ := view_some hdf
    rw [unwrapIdDefsH]
    refine bind_det hf ?_
    refine bind_det (viewE_ok.mpr ⟨hv, rfl⟩) ?_
    split
    · rename_i c us
      obtain ⟨C, US, hfn, hC, -⟩ := view_const hs.wf hv hdf
      refine bind_det (findC_ok.mpr ⟨rfl, rfl⟩) ?_
      split
      · rename_i cv w hint hfind
        obtain ⟨CI, hCI, hfC⟩ := find_some hs.toKOK hC hfind
        obtain ⟨CV, W, rfl, -, hW⟩ := decCI_defn hCI
        refine Runs.bind (lamProjH_spec hs w hW) fun o s₁ _ hs₁ hx₁ ho => ?_
        subst ho
        split
        · rename_i k j hlp
          obtain ⟨l, hl, hdl⟩ := appArgs_run hs₁.wf (decodeE_ext hx₁ he)
          refine bind_det hl ?_
          rw [decodeList_length hdl]
          split
          · rename_i hcond
            refine (ih hs₁ (decodeList_getD (decodeE_ext hx₁ he) _ hdl)).mono fun st r _ hr => ?_
            rw [hr]; simp only [unwrapIdDefs, hfn, hfC, hlp, hcond, ↓reduceIte]
          · rename_i hcond
            refine Runs.pure' hs₁ ?_
            rw [decodeE_ext hx₁ he]; simp only [unwrapIdDefs, hfn, hfC, hlp, hcond]; rfl
        · rename_i hlp
          refine Runs.pure' hs₁ ?_
          rw [decodeE_ext hx₁ he]; simp only [unwrapIdDefs, hfn, hfC, hlp]
      · rename_i hn
        refine Runs.pure' hs ?_
        rw [he]
        cases hfv : fe.findV s₀.store c with
        | none => simp only [unwrapIdDefs, hfn, find_none hs.toKOK hC hfv]
        | some ci =>
          obtain ⟨CI, hCI, hfC⟩ := find_some hs.toKOK hC hfv
          have hnd := decCI_not_defn hCI (fun cv w hint h' => hn cv w hint (by rw [hfv, h']))
          simp only [unwrapIdDefs, hfn, hfC]
          cases CI with
          | defnInfo CV W hint => exact absurd rfl (hnd CV W hint)
          | _ => rfl
    · rename_i hn
      refine Runs.pure' hs ?_
      rw [he]
      have hnc := not_const_of hv hdf hn
      simp only [unwrapIdDefs]
      try (split
           · rename_i c us hc; exact absurd hc (hnc _ _)
           · rfl)

theorem peel_succ {find? : Name → Option ConstantInfo} {k : Nat} {E : Expr}
    (h : ∀ T B, E ≠ .forallE T B) :
    peelPisW find? (k + 1) E = match unwrapIdDefs find? 4 E with
      | .forallE _ b => peelPisW find? k b
      | _ => none := by
  cases E <;> first | rfl | exact absurd rfl (h _ _)

theorem peelPisWH_spec (k : Nat) : ∀ {s₀ : RState} {e : H} {E : Expr}, KOKL P env fe s₀ →
    s₀.store.decodeE e = some E →
    Runs P env fe s₀ (peelPisWH fe k e) (fun st o => OD st o (peelPisW env.find? k E)) := by
  induction k with
  | zero =>
    intro s₀ e E hs he
    rw [peelPisWH]
    exact Runs.bind (unwrapIdDefsH_spec 4 hs he) fun r s₁ _ hs₁ _ hr => Runs.pure' hs₁ hr
  | succ k ih =>
    intro s₀ e E hs he
    obtain ⟨v, hv⟩ := view_some he
    rw [peelPisWH]
    refine bind_det (viewE_ok.mpr ⟨hv, rfl⟩) ?_
    split
    · rename_i a b
      obtain ⟨A, B, rfl, -, hB⟩ := view_forallE hs.wf hv he
      exact ih hs hB
    · rename_i hn
      have hnf := not_forallE_of hv he hn
      refine Runs.bind (unwrapIdDefsH_spec 4 hs he) fun e' s₁ _ hs₁ hx₁ he' => ?_
      obtain ⟨v', hv'⟩ := view_some he'
      refine bind_det (viewE_ok.mpr ⟨hv', rfl⟩) ?_
      split
      · rename_i a b
        obtain ⟨A, B, hE', -, hB⟩ := view_forallE hs₁.wf hv' he'
        refine (ih hs₁ hB).mono fun st o _ ho => ?_
        rw [peel_succ hnf, hE']; exact ho
      · rename_i hn'
        refine Runs.pure' hs₁ ?_
        rw [peel_succ hnf]
        have hnf' := not_forallE_of hv' he' hn'
        revert hnf'
        generalize unwrapIdDefs env.find? 4 E = E''
        intro hnf'
        cases E'' <;> first | trivial | exact absurd rfl (hnf' _ _)

theorem lsLen_run {s : RState} {us : H} {US : List Level} (h : s.store.decodeLs us = some US) :
    lsLen us s = .ok (US.length, s) := lsLen_ok.mpr ⟨lsLen_spec h, rfl⟩

theorem tsGo_other {find? : Name → Option ConstantInfo} {root X : Expr} {d : Nat}
    (h1 : ∀ T B, X ≠ .forallE T B) (h2 : ∀ U, X ≠ .sort U) :
    typeSortPWGo find? root X d = headTypePW find? root d X.getAppFn X.numArgs := by
  cases X <;> first | rfl | exact absurd rfl (h1 _ _) | exact absurd rfl (h2 _)

/-! ## Level-list views -/

theorem decLs_ext' {st st' : Store} (hx : st.Ext st') : ∀ {l : List H} {L : List Level},
    st.decLs l = some L → st'.decLs l = some L
  | [], L, h => h
  | a :: l, L, h => by
    unfold Store.decLs at h ⊢
    rw [List.mapM_cons] at h ⊢
    cases ha : st.decodeL a with
    | none => simp [ha] at h
    | some A =>
      cases hl : l.mapM st.decodeL with
      | none => simp [ha, hl] at h
      | some L' =>
        simp [ha, hl] at h; subst h
        have := decLs_ext' hx (l := l) (L := L') hl
        unfold Store.decLs at this
        simp [decodeL_ext hx ha, this]

theorem viewLs_of_decodeLs {st : Store} {h : H} {US : List Level} (hd : st.decodeLs h = some US) :
    ∃ l, st.viewLs? h = some l ∧ st.decLs l = some US := by
  obtain ⟨l, hv, -, hl⟩ := decodeLs_inv hd
  refine ⟨l, hv, ?_⟩
  have : ∀ (l : List Handle) (L : List Level), st.decodeLList l = some L → l.mapM st.decodeL = some L := by
    intro l
    induction l with
    | nil => intro L h; simp only [Store.decodeLList, Option.some.injEq] at h; subst h; rfl
    | cons u us ih =>
      intro L h
      simp only [Store.decodeLList] at h
      obtain ⟨a, b, ha, hb, rfl⟩ := opt2_eq_some.mp h
      simp only [List.mapM_cons, ha, ih b hb, bind, Option.bind, pure]
  exact this _ _ hl

/-! ## The level datum against con-leche's `PropWhen` -/

/-- The substitutions a datum carries decode, pointwise: the name handles to the const's level
parameters, the level handles to its level arguments. -/
inductive SubsD (st : Store) : List (List H × List H) → List (List Name × List Level) → Prop
  | nil : SubsD st [] []
  | cons {ks us : List H} {r : List (List H × List H)} {KS : List Name} {US : List Level}
      {R : List (List Name × List Level)} :
      st.decNs ks = some KS → st.decLs us = some US → SubsD st r R → SubsD st ((ks, us) :: r) ((KS, US) :: R)

/-- con-leche's datum pushed through the substitutions, inner first (`Level.substPW`). -/
def pwSubs : List (List Name × List Level) → PropWhen → PropWhen
  | [], p => p
  | (KS, US) :: R, p => pwSubs R (Level.substPW KS US p)

/-- A level pushed through the substitutions, inner first (`Level.subst`). -/
def lvSubs : List (List Name × List Level) → Level → Level
  | [], l => l
  | (KS, US) :: R, l => lvSubs R (Level.subst KS US l)

/-- What a datum means on a store: `never`, or the decoded level's `zeronessOf` through the decoded
substitutions. -/
abbrev DM (st : Store) : PWDatum → PropWhen → Prop
  | .never, pw => pw = .never
  | .lvl u subs, pw => ∃ U SUBS, st.decodeL u = some U ∧ SubsD st subs SUBS ∧
      pw = pwSubs SUBS (Level.zeronessOf U)

/-- An optional datum against con-leche's optional answer. -/
abbrev DMO (st : Store) : Option PWDatum → Option PropWhen → Prop
  | none, r => r = none
  | some d, r => ∃ pw, DM st d pw ∧ r = some pw

/-- The walk's answer against con-leche's `headProofPW` / `proofPW`: a datum marked by the proj arm means
the answer filtered by `isNever`. -/
abbrev DMP (st : Store) : Option (PWDatum × Bool) → Option PropWhen → Prop
  | none, r => r = none
  | some (d, false), r => ∃ pw, DM st d pw ∧ r = some pw
  | some (d, true), r => ∃ pw, DM st d pw ∧ r = (if pw.isNever then some pw else none)

/-- A residual's level handle against con-leche's `residualPW`. -/
abbrev RO (st : Store) : Option H → Option PropWhen → Prop
  | none, r => r = none
  | some u, r => ∃ U, st.decodeL u = some U ∧ r = some (Level.zeronessOf U)

theorem SubsD.ext {st st' : Store} (hx : st.Ext st') {l : List (List H × List H)}
    {L : List (List Name × List Level)} (h : SubsD st l L) : SubsD st' l L := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 _ ih => exact .cons (decNs_ext' hx h1) (decLs_ext' hx h2) ih

theorem SubsD.append {st : Store} {ks us : List H} {KS : List Name} {US : List Level}
    (h1 : st.decNs ks = some KS) (h2 : st.decLs us = some US) {l : List (List H × List H)}
    {L : List (List Name × List Level)} (h : SubsD st l L) :
    SubsD st (l ++ [(ks, us)]) (L ++ [(KS, US)]) := by
  induction h with
  | nil => exact .cons h1 h2 .nil
  | cons g1 g2 _ ih => exact .cons g1 g2 ih

theorem pwSubs_append (KS : List Name) (US : List Level) :
    ∀ (R : List (List Name × List Level)) (p : PropWhen),
      pwSubs (R ++ [(KS, US)]) p = Level.substPW KS US (pwSubs R p)
  | [], _ => rfl
  | (_, _) :: R, p => pwSubs_append KS US R _

theorem zeronessOf_lvSubs : ∀ (R : List (List Name × List Level)) (l : Level),
    Level.zeronessOf (lvSubs R l) = pwSubs R (Level.zeronessOf l)
  | [], _ => rfl
  | (KS, US) :: R, l => by
    show Level.zeronessOf (lvSubs R (Level.subst KS US l)) = pwSubs R (Level.substPW KS US (Level.zeronessOf l))
    rw [zeronessOf_lvSubs R, Level.zeronessOf_subst]

theorem substPW_fix {KS : List Name} {US : List Level} {p : PropWhen} (h : PropWhen.isClass2 p = false) :
    Level.substPW KS US p = p := by
  cases p with
  | never => rfl
  | ifAllZero ps =>
    cases ps with
    | nil => rfl
    | cons _ _ => simp [PropWhen.isClass2] at h

theorem pwSubs_fix : ∀ (R : List (List Name × List Level)) {p : PropWhen}, PropWhen.isClass2 p = false →
    pwSubs R p = p
  | [], _, _ => rfl
  | (_, _) :: R, p, h => by
    show pwSubs R (Level.substPW _ _ p) = p
    rw [substPW_fix h]; exact pwSubs_fix R h

theorem DM.ext {st st' : Store} (hx : st.Ext st') {d : PWDatum} {pw : PropWhen} (h : DM st d pw) :
    DM st' d pw := by
  cases d with
  | never => exact h
  | lvl u subs =>
    obtain ⟨U, SUBS, hU, hD, hpw⟩ := h
    exact ⟨U, SUBS, decodeL_ext hx hU, hD.ext hx, hpw⟩

theorem DM.addSub {st : Store} {ks us : List H} {KS : List Name} {US : List Level}
    (h1 : st.decNs ks = some KS) (h2 : st.decLs us = some US) {d : PWDatum} {pw : PropWhen}
    (h : DM st d pw) : DM st (d.addSub (ks, us)) (Level.substPW KS US pw) := by
  cases d with
  | never =>
    have h' : pw = .never := h
    subst h'; rfl
  | lvl u subs =>
    obtain ⟨U, SUBS, hU, hD, hpw⟩ := h
    exact ⟨U, SUBS ++ [(KS, US)], hU, hD.append h1 h2, by rw [pwSubs_append, hpw]⟩

/-! ## The datum readers, bottom up -/

theorem residualLH_spec (hs : KOKL P env fe s₀) {o : Option H} {O : Option Expr}
    (hO : OD s₀.store o O) :
    Runs P env fe s₀ (residualLH o) (fun st x => RO st x (residualPW O)) := by
  cases o with
  | none =>
    cases O with
    | none => exact Runs.pure' hs rfl
    | some _ => exact hO.elim
  | some h =>
    cases O with
    | none => exact hO.elim
    | some X =>
      have hX : s₀.store.decodeE h = some X := hO
      obtain ⟨v, hv⟩ := view_some hX
      simp only [residualLH]
      refine bind_det (viewE_ok.mpr ⟨hv, rfl⟩) ?_
      split
      · rename_i u
        obtain ⟨U, rfl, hU⟩ := view_sort hs.wf hv hX
        exact Runs.pure' hs ⟨U, hU, rfl⟩
      · rename_i hn
        refine Runs.pure' hs ?_
        show residualPW (some X) = none
        cases X <;> first | rfl | exact absurd rfl (not_sort_of hv hX hn _)

theorem RO.ext {st st' : Store} (hx : st.Ext st') {o : Option H} {r : Option PropWhen} (h : RO st o r) :
    RO st' o r := by
  cases o with
  | none => exact h
  | some u =>
    obtain ⟨U, hU, hr⟩ := h
    exact ⟨U, decodeL_ext hx hU, hr⟩

/-- A residual's level with no substitution. -/
theorem dmo_of_ro {st : Store} {o : Option H} {r : Option PropWhen} (h : RO st o r) :
    DMO st (o.map (PWDatum.lvl · [])) r := by
  cases o with
  | none => exact h
  | some u =>
    obtain ⟨U, hU, hr⟩ := h
    exact ⟨_, ⟨U, [], hU, .nil, rfl⟩, hr⟩

theorem headTypePWLH_spec {d n : Nat} {root hd : H} {ROOT HD : Expr} {s₀ : RState}
    (hs : KOKL P env fe s₀) (hr : s₀.store.decodeE root = some ROOT) (hh : s₀.store.decodeE hd = some HD) :
    Runs P env fe s₀ (headTypePWLH fe root d hd n)
      (fun st x => DMO st x (headTypePW env.find? ROOT d HD n)) := by
  obtain ⟨v, hv⟩ := view_some hh
  unfold headTypePWLH
  refine bind_det (viewE_ok.mpr ⟨hv, rfl⟩) ?_
  split
  · rename_i c us
    obtain ⟨C, US, rfl, hC, hUS⟩ := view_const hs.wf hv hh
    refine bind_det (findC_ok.mpr ⟨rfl, rfl⟩) ?_
    split
    · rename_i ci hfind
      obtain ⟨CI, hCI, hfC⟩ := find_some hs.toKOK hC hfind
      obtain ⟨-, hlps, hty⟩ := decCV_parts (decCI_cv hCI)
      refine bind_det (lsLen_run hUS) ?_
      rw [decNs_length hlps]
      split
      · rename_i hlen
        refine Runs.bind (peelPisWH_spec n hs hty) fun o s₁ _ hs₁ hx₁ ho => ?_
        refine Runs.bind (residualLH_spec hs₁ ho) fun r s₂ _ hs₂ hx₂ hr' => ?_
        cases r with
        | none =>
          refine Runs.pure' hs₂ ?_
          have hr'' : residualPW (peelPisW env.find? n CI.toConstantVal.type) = none := hr'
          show headTypePW env.find? ROOT d (.const C US) n = none
          simp only [headTypePW, hfC, hlen, ↓reduceIte, hr'', Option.map_none]
        | some u =>
          obtain ⟨U, hU, hR⟩ := hr'
          obtain ⟨l, hvl, hdl⟩ := viewLs_of_decodeLs (decodeLs_ext (hx₁.trans hx₂) hUS)
          refine bind_det (readS_run (f := (·.viewLs? us)) hvl) ?_
          refine Runs.pure' hs₂ ⟨_, ⟨U, [(CI.toConstantVal.levelParams, US)], hU,
            .cons (decNs_ext' (hx₁.trans hx₂) hlps) hdl .nil, rfl⟩, ?_⟩
          simp only [headTypePW, hfC, hlen, ↓reduceIte, hR, Option.map_some]
          rfl
      · rename_i hlen
        refine Runs.pure' hs ?_
        show headTypePW env.find? ROOT d (.const C US) n = none
        simp only [headTypePW, hfC, hlen, ↓reduceIte]
    · rename_i hfind
      refine Runs.pure' hs ?_
      show headTypePW env.find? ROOT d (.const C US) n = none
      simp only [headTypePW, find_none hs.toKOK hC hfind]
  · rename_i i ty
    obtain ⟨T, rfl, hT⟩ := view_fvar hs.wf hv hh
    refine Runs.bind (peelPisWH_spec n hs hT) fun o s₁ _ hs₁ hx₁ ho => ?_
    refine Runs.bind (residualLH_spec hs₁ ho) fun r s₂ _ hs₂ hx₂ hr' => ?_
    cases r with
    | none => exact Runs.pure' hs₂ hr'
    | some u => exact Runs.pure' hs₂ (dmo_of_ro hr')
  · rename_i i
    obtain rfl := view_bvar hs.wf hv hh
    split
    · rename_i hi
      refine Runs.bind (binderDomH_spec (d - 1 - i) hs hr) fun o s₁ _ hs₁ hx₁ ho => ?_
      revert ho
      cases o with
      | none =>
        intro ho
        refine Runs.pure' hs₁ ?_
        show headTypePW env.find? ROOT d (.bvar i) n = none
        simp only [headTypePW, hi, ↓reduceIte]
        revert ho; cases ROOT.binderDom (d - 1 - i) <;> intro ho
        · rfl
        · exact ho.elim
      | some D =>
        intro ho
        cases hbd : ROOT.binderDom (d - 1 - i) with
        | none => rw [hbd] at ho; exact ho.elim
        | some DD =>
          rw [hbd] at ho
          refine Runs.bind (peelPisWH_spec n hs₁ ho) fun o' s₂ _ hs₂ hx₂ ho' => ?_
          refine Runs.bind (residualLH_spec hs₂ ho') fun r s₃ _ hs₃ hx₃ hr' => ?_
          have e : headTypePW env.find? ROOT d (.bvar i) n = residualPW (peelPisW env.find? n DD) := by
            simp only [headTypePW, hi, ↓reduceIte, hbd]
          rw [e]
          cases r with
          | none => exact Runs.pure' hs₃ hr'
          | some u => exact Runs.pure' hs₃ (dmo_of_ro hr')
    · rename_i hi
      refine Runs.pure' hs ?_
      show headTypePW env.find? ROOT d (.bvar i) n = none
      simp only [headTypePW, hi, ↓reduceIte]
  · rename_i hn1 hn2 hn3
    refine Runs.pure' hs ?_
    show headTypePW env.find? ROOT d HD n = none
    cases HD <;> first | rfl | exact absurd rfl (not_const_of hv hh hn1 _ _) |
      exact absurd rfl (not_fvar_of hv hh hn2 _ _) | exact absurd rfl (not_bvar_of hv hh hn3 _)

theorem typeSortPWGoLH_spec {root : H} {ROOT : Expr} (h : H) : ∀ {s₀ : RState} {d : Nat} {X : Expr},
    KOKL P env fe s₀ → s₀.store.decodeE root = some ROOT → s₀.store.decodeE h = some X →
    Runs P env fe s₀ (typeSortPWGoLH fe root h d) (fun st x => DMO st x (typeSortPWGo env.find? ROOT X d)) := by
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro s₀ d X hs hr hd
  obtain ⟨v, hv⟩ := view_some hd
  rw [typeSortPWGoLH]
  refine bind_det (viewE_ok.mpr ⟨hv, rfl⟩) ?_
  split
  · rename_i t b
    obtain ⟨T, B, rfl, -, hB⟩ := view_forallE hs.wf hv hd
    split
    · rename_i hb
      exact ih b hb hs hr hB
    · exact Runs.throw'
  · rename_i u
    obtain ⟨U, rfl, -⟩ := view_sort hs.wf hv hd
    exact Runs.pure' hs ⟨.never, rfl, rfl⟩
  · rename_i hn1 hn2
    obtain ⟨f, hf, hdf⟩ := appFn_run hs.wf hd
    refine bind_det hf ?_
    refine bind_det (numArgs_run hs.wf hd) ?_
    refine (headTypePWLH_spec hs hr hdf).mono fun _ _ _ h' => ?_
    rw [tsGo_other (not_forallE_of hv hd hn1) (not_sort_of hv hd hn2)]
    exact h'

theorem typeSortPWLH_spec {s₀ : RState} {t : H} {T : Expr} (hs : KOKL P env fe s₀)
    (ht : s₀.store.decodeE t = some T) :
    Runs P env fe s₀ (typeSortPWLH fe t) (fun st x => DMO st x (typeSortPW env.find? T)) :=
  typeSortPWGoLH_spec t hs ht ht

/-! ## The projection tables -/

theorem mapM_reverse_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {L : List β}, l.mapM f = some L → l.reverse.mapM f = some L.reverse
  | [], L, h => by simp at h; subst h; rfl
  | a :: l, L, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some L' =>
        simp [ha, hl] at h; subst h
        rw [List.reverse_cons, List.mapM_append, mapM_reverse_some hl]
        simp [ha]

theorem decPT_parts {st : Store} {t : ProjTableH} {PT : ProjTable} (h : st.decPT t = some PT) :
    st.decodeN t.structName = some PT.structName ∧ PT.numFields = t.numFields ∧
      ∃ bs, t.bodies.toList.mapM st.decodeE = some bs ∧ PT.bodies = bs.toArray := by
  simp only [Store.decPT, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, c, hc, bs, hbs, rfl⟩ := h
  exact ⟨ha, rfl, bs, hbs, rfl⟩

theorem find_decPT {st : Store} (hwf : st.WF) {S : H} {SN : Name} (hS : st.decodeN S = some SN) :
    ∀ {l : List ProjTableH} {L : List ProjTable}, l.mapM st.decPT = some L →
      (l.find? (·.structName == S)).bind st.decPT = L.find? (·.structName == SN)
  | [], L, h => by simp at h; subst h; rfl
  | t :: l, L, h => by
    rw [List.mapM_cons] at h
    cases ht : st.decPT t with
    | none => simp [ht] at h
    | some PT =>
      cases hl : l.mapM st.decPT with
      | none => simp [ht, hl] at h
      | some L' =>
        simp [ht, hl] at h; subst h
        have hb : (t.structName == S) = (PT.structName == SN) :=
          (beq_decodeN hwf (decPT_parts ht).1 hS).symm
        simp only [List.find?_cons, hb]
        cases PT.structName == SN
        · exact find_decPT hwf hS hl
        · simp [ht]

theorem findTable_spec (hs : KOK P env fe s₀) {S : H} {SN : Name} (hS : s₀.store.decodeN S = some SN) :
    (fe.findTableV s₀.store S).bind s₀.store.decPT = env.findTable? SN := by
  have hd := hs.view.decode
  simp only [EnvV.decode, EnvT.decode, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hd
  obtain ⟨benv, ⟨cs, hcs, ts, hts, rfl⟩, os, hos, rfl⟩ := hd
  unfold EnvV.findTableV Env.findTable?
  rw [findV_isSome_iff hs.view hS]
  split
  · exact find_decPT hs.wf hS (mapM_reverse_some hts)
  · rfl

theorem mapM_getElem {st : Store} : ∀ {l : List H} {L : List Expr} {i : Nat} {b : H},
    l.mapM st.decodeE = some L → l[i]? = some b → ∃ B, st.decodeE b = some B ∧ L[i]? = some B
  | [], L, i, b, _, hb => by simp at hb
  | a :: l, L, i, b, h, hb => by
    rw [List.mapM_cons] at h
    cases ha : st.decodeE a with
    | none => simp [ha] at h
    | some A =>
      cases hl : l.mapM st.decodeE with
      | none => simp [ha, hl] at h
      | some L' =>
        simp [ha, hl] at h; subst h
        cases i with
        | zero => simp at hb; subst hb; exact ⟨A, ha, rfl⟩
        | succ i => simpa using mapM_getElem hl (by simpa using hb)

theorem findTable_some (hs : KOK P env fe s₀) {S : H} {SN : Name} (hS : s₀.store.decodeN S = some SN)
    {tbl : ProjTableH} (hf : fe.findTableV s₀.store S = some tbl) :
    ∃ PT, s₀.store.decPT tbl = some PT ∧ env.findTable? SN = some PT := by
  have h1 := findTable_spec hs hS
  rw [hf, Option.bind_some] at h1
  have hd := hs.view.decode
  simp only [EnvV.decode, EnvT.decode, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hd
  obtain ⟨benv, ⟨cs, hcs, ts, hts, rfl⟩, os, hos, rfl⟩ := hd
  unfold EnvV.findTableV at hf
  split at hf
  · have hmem := List.mem_of_find?_eq_some hf
    have hmem' : tbl ∈ fe.base.tables.toList := List.mem_reverse.mp hmem
    obtain ⟨PT, hPT⟩ := Option.isSome_iff_exists.mp (mapM_isSome_of_mem hts hmem')
    exact ⟨PT, hPT, by rw [← h1, hPT]⟩
  · cases hf

theorem proofPW_other {find? : Name → Option ConstantInfo} {findTable? : Name → Option ProjTable}
    {X : Expr} (h1 : ∀ T B, X ≠ .lam T B) (h2 : ∀ T V B, X ≠ .letE T V B) (h3 : ∀ F A, X ≠ .app F A) :
    proofPW find? findTable? X = headProofPW find? findTable? X := by
  cases X <;> first | rfl | exact absurd rfl (h1 _ _) | exact absurd rfl (h2 _ _ _) |
    exact absurd rfl (h3 _ _)

theorem headProofPWLH_spec {hd : H} {HD : Expr} {s₀ : RState} (hs : KOKL P env fe s₀)
    (hh : s₀.store.decodeE hd = some HD) :
    Runs P env fe s₀ (headProofPWLH fe hd)
      (fun st x => DMP st x (headProofPW env.find? env.findTable? HD)) := by
  obtain ⟨v, hv⟩ := view_some hh
  unfold headProofPWLH
  refine bind_det (viewE_ok.mpr ⟨hv, rfl⟩) ?_
  split
  · rename_i c us
    obtain ⟨C, US, rfl, hC, hUS⟩ := view_const hs.wf hv hh
    refine bind_det (findC_ok.mpr ⟨rfl, rfl⟩) ?_
    split
    · rename_i ci hfind
      obtain ⟨CI, hCI, hfC⟩ := find_some hs.toKOK hC hfind
      obtain ⟨-, hlps, hty⟩ := decCV_parts (decCI_cv hCI)
      refine bind_det (lsLen_run hUS) ?_
      rw [decNs_length hlps]
      split
      · rename_i hlen
        refine Runs.bind (typeSortPWLH_spec hs hty) fun r s₁ _ hs₁ hx₁ hr' => ?_
        cases r with
        | none =>
          refine Runs.pure' hs₁ ?_
          have hr'' : typeSortPW env.find? CI.toConstantVal.type = none := hr'
          show headProofPW env.find? env.findTable? (.const C US) = none
          simp only [headProofPW, hfC, hlen, ↓reduceIte, hr'', Option.map_none]
        | some dt =>
          obtain ⟨pw, hdm, hpw⟩ := hr'
          obtain ⟨l, hvl, hdl⟩ := viewLs_of_decodeLs (decodeLs_ext hx₁ hUS)
          refine bind_det (readS_run (f := (·.viewLs? us)) hvl) ?_
          refine Runs.pure' hs₁ ⟨_, DM.addSub (decNs_ext' hx₁ hlps) hdl hdm, ?_⟩
          simp only [headProofPW, hfC, hlen, ↓reduceIte, hpw, Option.map_some]
      · rename_i hlen
        refine Runs.pure' hs ?_
        show headProofPW env.find? env.findTable? (.const C US) = none
        simp only [headProofPW, hfC, hlen, ↓reduceIte]
    · rename_i hfind
      refine Runs.pure' hs ?_
      show headProofPW env.find? env.findTable? (.const C US) = none
      simp only [headProofPW, find_none hs.toKOK hC hfind]
  · rename_i i ty
    obtain ⟨T, rfl, hT⟩ := view_fvar hs.wf hv hh
    refine Runs.bind (typeSortPWLH_spec hs hT) fun r s₁ _ hs₁ hx₁ hr' => ?_
    cases r with
    | none => exact Runs.pure' hs₁ hr'
    | some dt => exact Runs.pure' hs₁ hr'
  · rename_i u
    obtain ⟨U, rfl, -⟩ := view_sort hs.wf hv hh
    exact Runs.pure' hs ⟨.never, rfl, rfl⟩
  · rename_i t b
    obtain ⟨T, B, rfl, -⟩ := view_forallE hs.wf hv hh
    exact Runs.pure' hs ⟨.never, rfl, rfl⟩
  · rename_i n
    obtain rfl := view_natLit hs.wf hv hh
    exact Runs.pure' hs ⟨.never, rfl, rfl⟩
  · rename_i x
    obtain ⟨_, rfl, -⟩ := view_strLit hs.wf hv hh
    exact Runs.pure' hs ⟨.never, rfl, rfl⟩
  · rename_i S i x
    obtain ⟨SN, X, rfl, hS, -⟩ := view_proj hs.wf hv hh
    refine bind_det (findTableC_ok.mpr ⟨rfl, rfl⟩) ?_
    split
    · rename_i tbl htbl
      obtain ⟨PT, hPT, hfT⟩ := findTable_some hs.toKOK hS htbl
      obtain ⟨-, hnf, bs, hbs, hbodies⟩ := decPT_parts hPT
      split
      · rename_i hi
        split
        · rename_i body hbody
          have hbody' : tbl.bodies.toList[i]? = some body := by simpa using hbody
          obtain ⟨B, hB, hbsi⟩ := mapM_getElem hbs hbody'
          have hent : (PT.entry i).body = B := by
            simp only [ProjTable.entry, hbodies]
            rw [List.getElem?_eq_some_iff] at hbsi
            obtain ⟨hlt, heq⟩ := hbsi
            simp [Array.getD, hlt, heq]
          refine Runs.bind (typeSortPWLH_spec hs hB) fun r s₁ _ hs₁ hx₁ hr' => ?_
          cases r with
          | none =>
            refine Runs.pure' hs₁ ?_
            have hr'' : typeSortPW env.find? B = none := hr'
            show headProofPW env.find? env.findTable? (.proj SN i X) = none
            simp only [headProofPW, hfT, hnf, hi, ↓reduceIte, hent, hr'']
          | some dt =>
            obtain ⟨pw, hdm, hpw⟩ := hr'
            refine Runs.pure' hs₁ ⟨pw, hdm, ?_⟩
            simp only [headProofPW, hfT, hnf, hi, ↓reduceIte, hent, hpw]
        · exact Runs.throw'
      · rename_i hi
        refine Runs.pure' hs ?_
        show headProofPW env.find? env.findTable? (.proj SN i X) = none
        simp only [headProofPW, hfT, hnf, hi, ↓reduceIte]
    · rename_i htbl
      refine Runs.pure' hs ?_
      have h1 := findTable_spec hs.toKOK hS
      rw [htbl, Option.bind_none] at h1
      show headProofPW env.find? env.findTable? (.proj SN i X) = none
      simp only [headProofPW, ← h1]
  · rename_i hn1 hn2 hn3 hn4 hn5 hn6 hn7
    refine Runs.pure' hs ?_
    show headProofPW env.find? env.findTable? HD = none
    cases HD with
    | lit l =>
      cases l
      · exact absurd rfl (not_natLit_of hv hh hn5 _)
      · exact absurd rfl (not_strLit_of hv hh hn6 _)
      · exact absurd rfl (not_byteLit_of hv hh hn6 _)
    | _ => first | rfl | exact absurd rfl (not_const_of hv hh hn1 _ _) |
      exact absurd rfl (not_fvar_of hv hh hn2 _ _) | exact absurd rfl (not_sort_of hv hh hn3 _) |
      exact absurd rfl (not_forallE_of hv hh hn4 _ _) | exact absurd rfl (not_proj_of hv hh hn7 _ _ _)

theorem proofPWGoLH_spec (h : H) : ∀ {s₀ : RState} {X : Expr}, KOKL P env fe s₀ →
    s₀.store.decodeE h = some X →
    Runs P env fe s₀ (proofPWGoLH fe h) (fun st x => DMP st x (proofPW env.find? env.findTable? X)) := by
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro s₀ X hs hd
  obtain ⟨v, hv⟩ := view_some hd
  rw [proofPWGoLH]
  refine bind_det (viewE_ok.mpr ⟨hv, rfl⟩) ?_
  split
  · rename_i t b
    obtain ⟨T, B, rfl, -, hB⟩ := view_lam hs.wf hv hd
    split
    · rename_i hb
      exact (ih b hb (X := B) hs hB).mono fun _ _ _ h => h
    · exact Runs.throw'
  · rename_i t x b
    obtain ⟨T, V, B, rfl, -, -, hB⟩ := view_letE hs.wf hv hd
    split
    · rename_i hb
      exact (ih b hb (X := B) hs hB).mono fun _ _ _ h => h
    · exact Runs.throw'
  · rename_i f a
    obtain ⟨F, A, rfl, hF, -⟩ := view_app hs.wf hv hd
    split
    · rename_i hf
      exact (ih f hf (X := F) hs hF).mono fun _ _ _ h => h
    · exact Runs.throw'
  · rename_i hn1 hn2 hn3
    refine (headProofPWLH_spec hs hd).mono fun _ _ _ h' => ?_
    rw [proofPW_other (not_lam_of hv hd hn1) (not_letE_of hv hd hn2) (not_app_of hv hd hn3)]
    exact h'

/-! ## The class step: the substitutions by `lvl_subst` -/

theorem substAllLH_spec {st : Store} {subs : List (List H × List H)} {SUBS : List (List Name × List Level)}
    (hD : SubsD st subs SUBS) : ∀ {s₀ : RState} {u : H} {U : Level}, KOKL P env fe s₀ →
      st.Ext s₀.store → s₀.store.decodeL u = some U →
      Runs P env fe s₀ (substAllLH subs u) (fun st' r => st'.decodeL r = some (lvSubs SUBS U)) := by
  induction hD with
  | nil => intro s₀ u U hs _ hu; exact Runs.pure' hs hu
  | cons h1 h2 _ ih =>
    intro s₀ u U hs hx hu
    rw [substAllLH]
    have hsub : Runs P env fe s₀ (Red.substLH _ _ u) (fun st h => st.decodeL h = some (Level.subst _ _ U)) :=
      fun r s' h => Red.substLH_runsA hs (decNs_ext' hx h1) (decLs_ext' hx h2) hu r s' h
    exact Runs.bind hsub fun r s₁ _ hs₁ hx₁ hr => ih hs₁ (hx.trans hx₁) hr

theorem pwOfDatumH_spec {dt : PWDatum} {pw : PropWhen} (hs : KOKL P env fe s₀) (hd : DM s₀.store dt pw) :
    Runs P env fe s₀ (pwOfDatumH dt) (fun _ x => x = pw) := by
  cases dt with
  | never =>
    have h' : pw = .never := hd
    subst h'
    exact Runs.pure' hs rfl
  | lvl u subs =>
    obtain ⟨U, SUBS, hU, hD, rfl⟩ := hd
    rw [pwOfDatumH]
    refine bind_det (decLH_run hU) ?_
    by_cases h2 : PropWhen.isClass2 (Level.zeronessOf U) = true
    · simp only [h2, ↓reduceIte]
      refine Runs.bind (substAllLH_spec hD hs (Store.Ext.refl _) hU) fun r s₁ _ hs₁ hx₁ hr => ?_
      refine bind_det (decLH_run hr) ?_
      exact Runs.pure' hs₁ (zeronessOf_lvSubs SUBS U)
    · have h2' : PropWhen.isClass2 (Level.zeronessOf U) = false := by simpa using h2
      simp only [h2', Bool.false_eq_true, ↓reduceIte]
      exact Runs.pure' hs (pwSubs_fix SUBS h2').symm

end PropRdL

open PropRdL

theorem proofPWLH_spec {a : H} {A : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A) :
    Runs P env fe s₀ (proofPWLH fe a) (fun _ r => r = proofPW env.find? env.findTable? A) := by
  unfold proofPWLH
  refine Runs.bind (proofPWGoLH_spec a hs ha) fun o s₁ _ hs₁ hx₁ ho => ?_
  rcases o with _ | ⟨dt, proj⟩
  · exact Runs.pure' hs₁ ho.symm
  · cases proj with
    | false =>
      obtain ⟨pw, hdm, hR⟩ := ho
      refine Runs.bind (pwOfDatumH_spec hs₁ hdm) fun x s₂ _ hs₂ _ hx => ?_
      subst hx
      exact Runs.pure' hs₂ (by simp only [Bool.false_eq_true, ↓reduceIte, hR])
    | true =>
      obtain ⟨pw, hdm, hR⟩ := ho
      refine Runs.bind (pwOfDatumH_spec hs₁ hdm) fun x s₂ _ hs₂ _ hx => ?_
      subst hx
      exact Runs.pure' hs₂ (by simp only [↓reduceIte, hR])

/-- `notPWO` and `isPWO` on `proofPWLH`'s answer are con-leche's `notProofFast` and `isProofFast`. -/
theorem notPWO_proofPW {find? : Name → Option ConstantInfo} {findTable? : Name → Option ProjTable}
    {A : Expr} : notPWO (proofPW find? findTable? A) = notProofFast find? findTable? A := by
  unfold notProofFast; cases proofPW find? findTable? A <;> rfl

theorem isPWO_proofPW {find? : Name → Option ConstantInfo} {findTable? : Name → Option ProjTable}
    {A : Expr} : isPWO (proofPW find? findTable? A) = isProofFast find? findTable? A := by
  unfold isProofFast; cases proofPW find? findTable? A <;> rfl

end ConLecheX86.Link.M3c
