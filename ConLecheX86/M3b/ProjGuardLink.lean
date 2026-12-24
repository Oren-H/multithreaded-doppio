module

public import ConLecheX86.M3b.ProjGuard
public import ConLecheX86.M3b.Runs
public import ConLecheX86.M3b.ProjLemmas
public import ConLecheX86.M3b.GuardShift
public import ConLecheX86.M3k.OpenKeep
public import ConLecheX86.M3a.RMLink
public import ConLecheX86.M3k.Grow
public import ConLecheX86.M3k.Levels
public import ConLecheX86.M3a.Inst1Link
public import ConLecheX86.M3a.InstListLink
public import ConLecheX86.M1.LinkIntern
public import ConLeche.Verify.Cached.DiscC4
public import ConLeche.Verify.Cached.IndWalksC
public import ConLeche.Verify.LooseBVar

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

/-! ## Run equations of M3a's store wrappers -/

theorem pg_readS_ok {α : Type} {f : Store → Option α} {s s' : RState} {a : α} :
    Red.readS f s = .ok (a, s') ↔ f s.store = some a ∧ s' = s := by
  unfold Red.readS
  cases hv : f s.store <;> rm_simp [hv, eq_comm]

theorem pg_runW_ok {α : Type} {f : Store → Option (α × Store)} {s s' : RState} {r : α} :
    Red.runW f s = .ok (r, s') ↔ ∃ st', f s.store = some (r, st') ∧ s' = { s with store := st' } := by
  unfold Red.runW
  cases hf : f s.store with
  | none => rm_simp [hf]
  | some p =>
    obtain ⟨a, st'⟩ := p; rm_simp [hf, eq_comm]
    exact ⟨fun ⟨h1, h2⟩ => ⟨st', ⟨h1, rfl⟩, h2⟩, fun ⟨_, ⟨h1, h3⟩, h2⟩ => ⟨h1, h3 ▸ h2⟩⟩

theorem pg_get_run (s : RState) : (get : RM RState) s = .ok (s, s) := rfl

/-! ## Decodes -/

/-- A `∀` node decodes to a `∀`. -/
theorem pg_view_forallE {st : Store} (hwf : st.WF) {h ty b : H} {E : Expr}
    (hv : st.viewE? h = some (.forallE ty b)) (hd : st.decodeE h = some E) :
    ∃ T B, E = .forallE T B ∧ st.decodeE ty = some T ∧ st.decodeE b = some B := by
  have h1 := decodeE_of_view hwf hv
  simp only at h1
  rw [hd] at h1
  cases hT : st.decodeE ty with
  | none => simp [hT, opt2] at h1
  | some T =>
    cases hB : st.decodeE b with
    | none => simp [hT, hB, opt2] at h1
    | some B =>
      simp only [hT, hB, opt2, Option.some.injEq] at h1
      exact ⟨T, B, h1, rfl, rfl⟩

/-- A node that is not a `∀` decodes to no `∀`. -/
theorem pg_not_forallE {st : Store} {h : H} {v : NodeE} {E : Expr} (hv : st.viewE? h = some v)
    (hd : st.decodeE h = some E) (hne : ∀ ty b, v = .forallE ty b → False) :
    ∀ T B, E ≠ .forallE T B := by
  rintro T B rfl
  obtain ⟨ty, b, hv', -⟩ := decodeE_forallE_inv hd
  rw [hv] at hv'
  cases hv'
  exact hne ty b rfl

theorem pg_decodeList_cons {st : Store} {a : H} {l : List H} {A : Expr} {L : List Expr}
    (ha : st.decodeE a = some A) (hl : st.decodeList l = some L) :
    st.decodeList (a :: l) = some (A :: L) := by
  simp only [Store.decodeList] at hl ⊢
  simp [List.mapM_cons, ha, hl]

theorem pg_argsDec {st : Store} {vs : List H} {ES : List Expr} (h : st.decodeList vs = some ES) :
    ArgsDec st vs.toArray ES.toArray := by
  have hl := ProjH.mapM_length h
  refine ⟨by simp [hl], fun i hi hi' => ?_⟩
  have := ProjH.mapM_getElem? h i
  simp only [List.size_toArray] at hi hi'
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at this
  simpa using this

/-! ## The loose-bvar walks are con-leche's -/

theorem pg_bvarBound_cut {st : Store} (hwf : st.WF) {h : H} {E : Expr} {c : Nat}
    (hd : st.decodeE h = some E) (hc : lbrCut st h c = true) : E.bvarBound ≤ c := by
  rw [← Expr.bvarB_eq]; exact lbrCut_bvarB hwf hd hc

/-- `looseBVarBS` is `Expr.hasLooseBVar` on the decode. -/
theorem pg_looseBVarBS_spec {st : Store} (hwf : st.WF) :
    ∀ {E : Expr} {h : H} {i : Nat}, st.decodeE h = some E →
      looseBVarBS st h i = some (Expr.hasLooseBVar i E) := by
  intro E
  induction E with
  | bvar j =>
    intro h i hd
    rw [looseBVarBS]
    split
    · next hc => rw [Expr.hasLooseBVar_eq_false_of_bound _ _ (pg_bvarBound_cut hwf hd hc)]
    · rw [decodeE_bvar_inv hd]; rfl
  | fvar idx T _ =>
    intro h i hd
    rw [looseBVarBS]
    split
    · next hc => rw [Expr.hasLooseBVar_eq_false_of_bound _ _ (pg_bvarBound_cut hwf hd hc)]
    · obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hd; rw [hv]; rfl
  | sort u =>
    intro h i hd
    rw [looseBVarBS]
    split
    · next hc => rw [Expr.hasLooseBVar_eq_false_of_bound _ _ (pg_bvarBound_cut hwf hd hc)]
    · obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd; rw [hv]; rfl
  | const n us =>
    intro h i hd
    rw [looseBVarBS]
    split
    · next hc => rw [Expr.hasLooseBVar_eq_false_of_bound _ _ (pg_bvarBound_cut hwf hd hc)]
    · obtain ⟨nh, ush, hv, -⟩ := decodeE_const_inv hd; rw [hv]; rfl
  | lit l =>
    intro h i hd
    rw [looseBVarBS]
    split
    · next hc => rw [Expr.hasLooseBVar_eq_false_of_bound _ _ (pg_bvarBound_cut hwf hd hc)]
    · cases l with
      | natVal v => rw [decodeE_natLit_inv hd]; rfl
      | strVal x => obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd; rw [hv]; rfl
      | byteArrayVal x => obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hd; rw [hv]; rfl
  | app F A ihf iha =>
    intro h i hd
    rw [looseBVarBS]
    split
    · next hc => rw [Expr.hasLooseBVar_eq_false_of_bound _ _ (pg_bvarBound_cut hwf hd hc)]
    · obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := decodeE_app_inv hd
      simp only [hv, hf, ha, ↓reduceIte, ihf hdf, iha hda]
      cases hF : Expr.hasLooseBVar i F <;> simp [Expr.hasLooseBVar, hF]
  | lam T B iht ihb =>
    intro h i hd
    rw [looseBVarBS]
    split
    · next hc => rw [Expr.hasLooseBVar_eq_false_of_bound _ _ (pg_bvarBound_cut hwf hd hc)]
    · obtain ⟨ty, b, hv, hty, hb, hdt, hdb⟩ := decodeE_lam_inv hd
      simp only [hv, hty, hb, ↓reduceIte, iht hdt, ihb hdb]
      cases hT : Expr.hasLooseBVar i T <;> simp [Expr.hasLooseBVar, hT]
  | forallE T B iht ihb =>
    intro h i hd
    rw [looseBVarBS]
    split
    · next hc => rw [Expr.hasLooseBVar_eq_false_of_bound _ _ (pg_bvarBound_cut hwf hd hc)]
    · obtain ⟨ty, b, hv, hty, hb, hdt, hdb⟩ := decodeE_forallE_inv hd
      simp only [hv, hty, hb, ↓reduceIte, iht hdt, ihb hdb]
      cases hT : Expr.hasLooseBVar i T <;> simp [Expr.hasLooseBVar, hT]
  | letE T V B iht ihv ihb =>
    intro h i hd
    rw [looseBVarBS]
    split
    · next hc => rw [Expr.hasLooseBVar_eq_false_of_bound _ _ (pg_bvarBound_cut hwf hd hc)]
    · obtain ⟨ty, v, b, hv, hty, hvl, hb, hdt, hdv, hdb⟩ := decodeE_letE_inv hd
      simp only [hv, hty, hvl, hb, ↓reduceIte, iht hdt, ihv hdv, ihb hdb]
      cases hT : Expr.hasLooseBVar i T <;> cases hV : Expr.hasLooseBVar i V <;>
        simp [Expr.hasLooseBVar, hT, hV]
  | proj n ix S ih =>
    intro h i hd
    rw [looseBVarBS]
    split
    · next hc => rw [Expr.hasLooseBVar_eq_false_of_bound _ _ (pg_bvarBound_cut hwf hd hc)]
    · obtain ⟨nh, eh, hv, -, he, -, hde⟩ := decodeE_proj_inv hd
      simp only [hv, he, ↓reduceIte, ih hde]
      rfl

/-! ### The window test's reference without its cutoff -/

theorem pg_inP_bvar {w d j : Nat} :
    Expr.hasLooseBVarInP w (.bvar j) d = (decide (d ≤ j) && decide (j < d + w)) := by
  conv => lhs; rw [Expr.hasLooseBVarInP.eq_def]
  split
  · next hc =>
    rw [Expr.bvarB_eq] at hc
    simp only [Expr.bvarBound] at hc
    have : ¬ d ≤ j := by omega
    simp [this]
  · rfl

theorem pg_inP_app {w d : Nat} {F A : Expr} :
    Expr.hasLooseBVarInP w (.app F A) d =
      (Expr.hasLooseBVarInP w F d || Expr.hasLooseBVarInP w A d) := by
  conv => lhs; rw [Expr.hasLooseBVarInP.eq_def]
  split
  · next hc =>
    rw [Expr.bvarB_eq] at hc
    simp only [Expr.bvarBound] at hc
    have h1 := Nat.max_le.mp hc
    rw [Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq]; exact h1.1),
      Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq]; exact h1.2)]
    rfl
  · rfl

theorem pg_inP_lam {w d : Nat} {T B : Expr} :
    Expr.hasLooseBVarInP w (.lam T B) d =
      (Expr.hasLooseBVarInP w T d || Expr.hasLooseBVarInP w B (d + 1)) := by
  conv => lhs; rw [Expr.hasLooseBVarInP.eq_def]
  split
  · next hc =>
    rw [Expr.bvarB_eq] at hc
    simp only [Expr.bvarBound] at hc
    have h1 := Nat.max_le.mp hc
    rw [Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq]; exact h1.1),
      Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq]; omega)]
    rfl
  · rfl

theorem pg_inP_forallE {w d : Nat} {T B : Expr} :
    Expr.hasLooseBVarInP w (.forallE T B) d =
      (Expr.hasLooseBVarInP w T d || Expr.hasLooseBVarInP w B (d + 1)) := by
  conv => lhs; rw [Expr.hasLooseBVarInP.eq_def]
  split
  · next hc =>
    rw [Expr.bvarB_eq] at hc
    simp only [Expr.bvarBound] at hc
    have h1 := Nat.max_le.mp hc
    rw [Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq]; exact h1.1),
      Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq]; omega)]
    rfl
  · rfl

theorem pg_inP_letE {w d : Nat} {T V B : Expr} :
    Expr.hasLooseBVarInP w (.letE T V B) d =
      (Expr.hasLooseBVarInP w T d || Expr.hasLooseBVarInP w V d ||
        Expr.hasLooseBVarInP w B (d + 1)) := by
  conv => lhs; rw [Expr.hasLooseBVarInP.eq_def]
  split
  · next hc =>
    rw [Expr.bvarB_eq] at hc
    simp only [Expr.bvarBound] at hc
    have h1 := Nat.max_le.mp hc
    have h2 := Nat.max_le.mp h1.1
    rw [Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq]; exact h2.1),
      Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq]; exact h2.2),
      Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq]; omega)]
    rfl
  · rfl

theorem pg_inP_proj {w d : Nat} {n : Name} {i : Nat} {S : Expr} :
    Expr.hasLooseBVarInP w (.proj n i S) d = Expr.hasLooseBVarInP w S d := by
  conv => lhs; rw [Expr.hasLooseBVarInP.eq_def]
  split
  · next hc =>
    rw [Expr.bvarB_eq] at hc
    simp only [Expr.bvarBound] at hc
    rw [Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq]; exact hc)]
  · rfl

/-- `looseBVarInS` is con-leche's window reference `Expr.hasLooseBVarInP` on the decode. -/
theorem pg_looseBVarInS_spec {st : Store} (hwf : st.WF) {w : Nat} :
    ∀ {E : Expr} {h : H} {d : Nat}, st.decodeE h = some E →
      looseBVarInS st w h d = some (Expr.hasLooseBVarInP w E d) := by
  intro E
  induction E with
  | bvar j =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => rw [Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq]; exact pg_bvarBound_cut hwf hd hc)]
    · rw [decodeE_bvar_inv hd, pg_inP_bvar]
  | fvar idx T _ =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => rw [Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq]; exact pg_bvarBound_cut hwf hd hc)]
    · obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hd
      rw [hv, Expr.hasLooseBVarInP.eq_def]; simp
  | sort u =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => rw [Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq]; exact pg_bvarBound_cut hwf hd hc)]
    · obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
      rw [hv, Expr.hasLooseBVarInP.eq_def]; simp
  | const n us =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => rw [Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq]; exact pg_bvarBound_cut hwf hd hc)]
    · obtain ⟨nh, ush, hv, -⟩ := decodeE_const_inv hd
      rw [hv, Expr.hasLooseBVarInP.eq_def]; simp
  | lit l =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => rw [Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq]; exact pg_bvarBound_cut hwf hd hc)]
    · cases l with
      | natVal v => rw [decodeE_natLit_inv hd, Expr.hasLooseBVarInP.eq_def]; simp
      | strVal x =>
        obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
        rw [hv, Expr.hasLooseBVarInP.eq_def]; simp
      | byteArrayVal x =>
        obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hd
        rw [hv, Expr.hasLooseBVarInP.eq_def]; simp
  | app F A ihf iha =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => rw [Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq]; exact pg_bvarBound_cut hwf hd hc)]
    · obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := decodeE_app_inv hd
      simp only [hv, hf, ha, ↓reduceIte, ihf hdf, iha hda, pg_inP_app]
      cases Expr.hasLooseBVarInP w F d <;> simp
  | lam T B iht ihb =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => rw [Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq]; exact pg_bvarBound_cut hwf hd hc)]
    · obtain ⟨ty, b, hv, hty, hb, hdt, hdb⟩ := decodeE_lam_inv hd
      simp only [hv, hty, hb, ↓reduceIte, iht hdt, ihb hdb, pg_inP_lam]
      cases Expr.hasLooseBVarInP w T d <;> simp
  | forallE T B iht ihb =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => rw [Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq]; exact pg_bvarBound_cut hwf hd hc)]
    · obtain ⟨ty, b, hv, hty, hb, hdt, hdb⟩ := decodeE_forallE_inv hd
      simp only [hv, hty, hb, ↓reduceIte, iht hdt, ihb hdb, pg_inP_forallE]
      cases Expr.hasLooseBVarInP w T d <;> simp
  | letE T V B iht ihv ihb =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => rw [Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq]; exact pg_bvarBound_cut hwf hd hc)]
    · obtain ⟨ty, v, b, hv, hty, hvl, hb, hdt, hdv, hdb⟩ := decodeE_letE_inv hd
      simp only [hv, hty, hvl, hb, ↓reduceIte, iht hdt, ihv hdv, ihb hdb, pg_inP_letE]
      cases Expr.hasLooseBVarInP w T d <;> cases Expr.hasLooseBVarInP w V d <;> simp
  | proj n ix S ih =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => rw [Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq]; exact pg_bvarBound_cut hwf hd hc)]
    · obtain ⟨nh, eh, hv, -, he, -, hde⟩ := decodeE_proj_inv hd
      simp only [hv, he, ↓reduceIte, ih hde, pg_inP_proj]

/-! ### The RM forms: the state is left, the answer is CoreC's -/

theorem pg_hasLooseBVarBH_ok {s s' : RState} {i : Nat} {e : H} {E : Expr} {b : Bool}
    (hwf : s.store.WF) (he : s.store.decodeE e = some E) (h : hasLooseBVarBH i e s = .ok (b, s')) :
    s' = s ∧ b = Expr.hasLooseBVarBC i E := by
  unfold hasLooseBVarBH at h
  obtain ⟨h1, h2⟩ := pg_readS_ok.mp h
  rw [pg_looseBVarBS_spec hwf he] at h1
  cases h1
  exact ⟨h2, by rw [Cached.hasLooseBVarBC_spec, Expr.hasLooseBVarB_eq]⟩

theorem pg_hasLooseBVarInH_ok {s s' : RState} {d w : Nat} {e : H} {E : Expr} {b : Bool}
    (hwf : s.store.WF) (he : s.store.decodeE e = some E) (h : hasLooseBVarInH d w e s = .ok (b, s')) :
    s' = s ∧ b = Expr.hasLooseBVarInC d w E := by
  unfold hasLooseBVarInH at h
  split at h
  · next hw =>
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp h
    subst hw
    exact ⟨rfl, by simp [Expr.hasLooseBVarInC]⟩
  · obtain ⟨h1, h2⟩ := pg_readS_ok.mp h
    rw [pg_looseBVarInS_spec hwf he] at h1
    cases h1
    exact ⟨h2, Cached.Expr.hasLooseBVarInC_spec.symm⟩

/-! ## CoreC's functions off a `∀` -/

theorem pg_openPisRawGoC_nf {ACC : List Expr} {n i : Nat} {E : Expr} (hE : ∀ T B, E ≠ .forallE T B) :
    openPisRawGoC ACC (n + 1) E i = none := by
  cases E <;> first | rfl | exact absurd rfl (hE _ _)

theorem pg_projGuardFastC_nf {k j : Nat} {E : Expr} (hE : ∀ T B, E ≠ .forallE T B) :
    projGuardFastC k j E = none := by
  cases k <;> cases E <;> first | rfl | exact absurd rfl (hE _ _)

theorem pg_projGuardRowsGoC_nf {k d : Nat} {E : Expr} (hE : ∀ T B, E ≠ .forallE T B) :
    projGuardRowsGoC k d E = none := by
  cases k <;> cases E <;> first | rfl | exact absurd rfl (hE _ _)

variable {P env : Env} {fe : EnvV}

/-- A run under an opened binder (`withOpen_runs`), for an answer that names no term. -/
theorem pg_open_runs (henv : EnvWF env) {α : Type} {s₀ : RState} {d : Nat} {T : H} {DOM : Expr} {body : H → RM α} {Q : Prop} (hs : KOKL P env fe s₀)
    (hT : s₀.store.decodeE T = some DOM) (hw : Expr.WScoped d DOM)
    (hb : ∀ v s₁, OpenOK P env fe s₀ s₁ d v DOM → Runs P env fe s₁ (body v) fun _ _ => Q) :
    Runs P env fe s₀ (withOpen d T body) fun _ _ => Q :=
  withOpen_runs (Q := fun _ _ => Q) (Q' := fun _ _ => Q) henv hs hT hw hb fun _ _ _ h _ => h

/-- `inst1H b v d` (M3a's `inst1W`): `Expr.instantiate1` of the decodes. -/
theorem pg_inst1H_runs {s₀ : RState} {b v : H} {B V : Expr} {d : Nat} (hs : KOKL P env fe s₀)
    (hb : s₀.store.decodeE b = some B) (hv : s₀.store.decodeE v = some V) :
    Runs P env fe s₀ (inst1H b v d) (fun st r => st.decodeE r = some (B.instantiate1 V d)) := by
  intro r s' h
  unfold inst1H Red.inst1 at h
  obtain ⟨st', hi, rfl⟩ := pg_runW_ok.mp h
  obtain ⟨hwf, hg, hr⟩ := inst1W_spec hs.wf hb hv hi
  exact ⟨hs.grow hwf hg, hg.ext, hr⟩

/-- A put of a backed `inst` entry. -/
theorem pg_putInst_runs {s₀ : RState} {k : H} {vs : List H} {d : Nat} {r : H} {E : Expr}
    {ES : List Expr} (hs : KOKL P env fe s₀) (hk : s₀.store.decodeE k = some E)
    (hvs : s₀.store.decodeList vs = some ES)
    (hr : s₀.store.decodeE r = some (Expr.instantiateList E ES d)) :
    Runs P env fe s₀ (putInst (k, vs, d) r) (fun _ _ => True) := by
  intro u s' h
  rw [putInst_run] at h
  cases h
  exact ⟨hs.putInst hk hvs hr, Store.Ext.refl _, trivial⟩

/-- `instListH e vs d` (M3a: the cutoff, the knot's `inst` memo, the walk `instListW`, the put):
con-leche's `instantiateListC` of the decodes. -/
theorem pg_instListH_runs {s₀ : RState} {e : H} {vs : List H} {E : Expr} {ES : List Expr} {d : Nat}
    (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E)
    (hvs : s₀.store.decodeList vs = some ES) :
    Runs P env fe s₀ (instListH e vs d)
      (fun st r => st.decodeE r = some (Expr.instantiateListC E ES d)) :=
  instListH_runs' hs he hvs

/-- **`openPisH` goes on with what CoreC's `openPisRawGoC` gives**: what holds behind `cont` for every such start holds behind the openings. -/
theorem pg_openPisH_runs (henv : EnvWF env) {Q : Prop} {cont : List H → H → RM Unit} : ∀ (n : Nat) {s₀ : RState} {acc : List H} {ACC : List Expr} {e : H}
    {E : Expr} {d : Nat}, KOKL P env fe s₀ → s₀.store.decodeList acc = some ACC → (∀ x ∈ ACC, Expr.WScoped d x) →
    s₀.store.decodeE e = some E → Expr.WScoped d E →
    (∀ (s : RState) acc' ACC' r R FVS, KOKL P env fe s → s.store.decodeList acc' = some ACC' → (∀ x ∈ ACC', Expr.WScoped (d + n) x) →
      s.store.decodeE r = some R → Expr.WScoped (d + n) R → openPisRawGoC ACC n E d = some (FVS, ACC', R) →
      Runs P env fe s (cont acc' r) fun _ _ => Q) →
    Runs P env fe s₀ (openPisH cont acc n e d) fun _ _ => Q
  | 0, s₀, acc, ACC, e, E, d, hs, hacc, hA, he, hE, hc => by
    rw [openPisH]
    exact hc s₀ acc ACC e E [] hs hacc hA he hE rfl
  | n + 1, s₀, acc, ACC, e, E, d, hs, hacc, hA, he, hE, hc => by
    rw [openPisH]
    refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
    intro v hv
    have hv := (viewE_ok.mp hv).1
    split
    · next dom body _ =>
      obtain ⟨DOM, BODY, rfl, hdom, hbody⟩ := pg_view_forallE hs.wf hv he
      simp only [Expr.WScoped] at hE
      refine Runs.bind (pg_instListH_runs (d := 0) hs hdom hacc) ?_
      intro t s₁ _ hs₁ hx₁ ht
      have hwt : Expr.WScoped d (Expr.instantiateListC DOM ACC 0) := by
        rw [Expr.instantiateListC_spec]; exact Expr.WScoped.instantiateList hA 0 hE.1
      refine pg_open_runs henv hs₁ ht hwt fun fv s₂ hO => ?_
      have hacc₁ := decodeList_ext hx₁ hacc
      have hacc₂ := pg_decodeList_cons hO.var (hO.keepList hs₁.wf hacc₁ hA)
      refine pg_openPisH_runs henv n hO.ok hacc₂ (fun x hx => ?_) (hO.keep hs₁.wf (decodeE_ext hx₁ hbody) hE.2) (hE.2.mono (Nat.le_succ d))
        (fun s acc' ACC' r R FVS h1 h2 h3 h4 h5 h6 => ?_)
      · rcases List.mem_cons.1 hx with rfl | hx
        · simp only [Expr.WScoped]; exact ⟨Nat.lt_succ_self d, hwt⟩
        · exact (hA x hx).mono (Nat.le_succ d)
      · rw [show d + 1 + n = d + (n + 1) by omega] at h3 h5
        refine hc s acc' ACC' r R (.fvar d (Expr.instantiateListC DOM ACC 0) :: FVS) h1 h2 h3 h4 h5 ?_
        simp only [openPisRawGoC, h6]
    · exact Runs.failE'

/-! ## The fast case -/

/-- **`projGuardFastH` is CoreC's `projGuardFastC`** on the decodes (read only). -/
theorem pg_projGuardFastH_runs : ∀ (k : Nat) {s₀ : RState} {j : Nat} {e : H} {E : Expr},
    KOKL P env fe s₀ → s₀.store.decodeE e = some E →
    Runs P env fe s₀ (projGuardFastH k j e)
      (fun st o => o.map st.decodeE = (projGuardFastC k j E).map some)
  | 0, s₀, j, e, E, hs, he => by
    rw [projGuardFastH]
    refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
    intro v hv
    have hv := (viewE_ok.mp hv).1
    split
    · next dom body =>
      obtain ⟨DOM, BODY, rfl, hdom, -⟩ := pg_view_forallE hs.wf hv he
      refine Runs.bind_read (fun _ _ h => (pg_hasLooseBVarInH_ok hs.wf he h).1) ?_
      intro b hb
      have hb := (pg_hasLooseBVarInH_ok hs.wf he hb).2
      subst hb
      split
      · next hc => exact Runs.pure' hs (by simp [projGuardFastC, hc])
      · next hc => exact Runs.pure' hs (by simp [projGuardFastC, hc, hdom])
    · next hne =>
      exact Runs.pure' hs (by rw [pg_projGuardFastC_nf (pg_not_forallE hv he hne)]; rfl)
  | k + 1, s₀, j, e, E, hs, he => by
    rw [projGuardFastH]
    refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
    intro v hv
    have hv := (viewE_ok.mp hv).1
    split
    · next dom body =>
      obtain ⟨DOM, BODY, rfl, hdom, hbody⟩ := pg_view_forallE hs.wf hv he
      refine Runs.bind_read (fun _ _ h => (pg_hasLooseBVarInH_ok hs.wf hdom h).1) ?_
      intro b hb
      have hb := (pg_hasLooseBVarInH_ok hs.wf hdom hb).2
      subst hb
      split
      · next hc => exact Runs.pure' hs (by simp [projGuardFastC, hc])
      · next hc =>
        refine (pg_projGuardFastH_runs k hs hbody).mono ?_
        intro st o _ ho
        simpa [projGuardFastC, hc] using ho
    · next hne =>
      exact Runs.pure' hs (by rw [pg_projGuardFastC_nf (pg_not_forallE hv he hne)]; rfl)

/-! ## The field loop -/

/-- **`guardRowsH` goes on with CoreC's rows** (`projGuardRowsGoC`), behind those found before. -/
theorem pg_guardRowsH_runs (henv : EnvWF env) {Q : Prop} {cont : List H → RM Unit} : ∀ (k : Nat) {s₀ : RState} {rows : List H} {ROWS : List Expr} {e : H}
    {E : Expr} {d : Nat}, KOKL P env fe s₀ → rows.map s₀.store.decodeE = ROWS.map some → (∀ x ∈ ROWS, Expr.WScoped d x) →
    s₀.store.decodeE e = some E → Expr.WScoped d E →
    (∀ (s : RState) l L, KOKL P env fe s → l.map s.store.decodeE = L.map some → (∀ x ∈ L, Expr.WScoped (d + k) x) →
      (∃ G, projGuardRowsGoC k d E = some G ∧ L = ROWS.reverse ++ G.map (·.2)) → Runs P env fe s (cont l) fun _ _ => Q) →
    Runs P env fe s₀ (guardRowsH cont rows k d e) fun _ _ => Q
  | 0, s₀, rows, ROWS, e, E, d, hs, hr, hR, he, hE, hc => by
    rw [guardRowsH]
    refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
    intro v hv
    have hv := (viewE_ok.mp hv).1
    split
    · next dom body _ =>
      obtain ⟨DOM, BODY, rfl, hdom, -⟩ := pg_view_forallE hs.wf hv he
      simp only [Expr.WScoped] at hE
      refine hc s₀ (dom :: rows).reverse (DOM :: ROWS).reverse hs ?_ (fun x hx => ?_) ⟨[(d, DOM)], rfl, by simp⟩
      · rw [List.map_reverse, List.map_reverse, List.map_cons, List.map_cons, hdom, hr]
      · rcases List.mem_cons.1 (List.mem_reverse.1 hx) with rfl | hx
        · exact hE.1
        · exact hR x hx
    · exact Runs.failE'
  | k + 1, s₀, rows, ROWS, e, E, d, hs, hr, hR, he, hE, hc => by
    rw [guardRowsH]
    refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
    intro v hv
    have hv := (viewE_ok.mp hv).1
    split
    · next dom body _ =>
      obtain ⟨DOM, BODY, rfl, hdom, hbody⟩ := pg_view_forallE hs.wf hv he
      simp only [Expr.WScoped] at hE
      refine Runs.bind_read (fun _ _ h => (pg_hasLooseBVarBH_ok hs.wf hbody h).1) ?_
      intro b hb
      have hb := (pg_hasLooseBVarBH_ok hs.wf hbody hb).2
      subst hb
      split
      · next hu =>
        refine pg_open_runs henv hs hdom hE.1 fun fv s₁ hO => ?_
        refine Runs.bind (pg_inst1H_runs (d := 0) hO.ok (hO.keep hs.wf hbody hE.2) hO.var) ?_
        intro b' s₂ _ hs₂ hx₂ hb'
        have hR' : ∀ x ∈ DOM :: ROWS, Expr.WScoped d x := fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hE.1
          · exact hR x hx
        have hr' : (dom :: rows).map s₀.store.decodeE = (DOM :: ROWS).map some := by rw [List.map_cons, List.map_cons, hdom, hr]
        refine pg_guardRowsH_runs henv k hs₂ (ProjH.mapDecE_ext hx₂ (hO.keepMap hs.wf hr' hR')) (fun x hx => (hR' x hx).mono (Nat.le_succ d)) hb'
          (Expr.WScoped.instantiate1 hE.1 0 hE.2) (fun s l L h1 h2 h3 h4 => ?_)
        obtain ⟨G, h5, h6⟩ := h4
        rw [show d + 1 + k = d + (k + 1) by omega] at h3
        refine hc s l L h1 h2 h3 ⟨(d, DOM) :: G, ?_, ?_⟩
        · simp only [projGuardRowsGoC, hu, ite_true, Expr.instantiate1C_spec, h5]
        · rw [h6, List.reverse_cons, List.append_assoc, List.map_cons]; rfl
      · next hu =>
        refine pg_guardRowsH_runs henv k hs hr (fun x hx => (hR x hx).mono (Nat.le_succ d)) hbody (hE.2.mono (Nat.le_succ d)) (fun s l L h1 h2 h3 h4 => ?_)
        obtain ⟨G, h5, h6⟩ := h4
        rw [show d + 1 + k = d + (k + 1) by omega] at h3
        refine hc s l L h1 h2 h3 ⟨G, ?_, h6⟩
        simp only [projGuardRowsGoC, hu, h5]
        rfl
    · exact Runs.failE'

/-! ## The rows that the two ways give -/

/-- The parameters opened by CoreC's raw loop from the depth `D`: the pure opening. -/
theorem openPisRawGoC_pure {D nP : Nat} {cty R : Expr} {FVS ACC : List Expr} (h : openPisRawGoC [] nP cty D = some (FVS, ACC, R)) :
    openPisAtFvars nP cty D = some (FVS, R.instantiateList ACC) ∧ ∀ a ∈ ACC, ∃ k t, a = Expr.fvar k t := by
  have ho := Cached.openPisAtFvarsC_eq nP cty D
  simp only [openPisAtFvarsC, openPisAtFvarsGoC, h, Expr.instantiateListC_spec] at ho
  exact ⟨ho.symm, Cached.openPisRawGoC_fvars [] nP cty D (by simp) h⟩

/-- The fast case's one row is the only one. -/
theorem guardRowsFrom_fast {D nP idx : Nat} {cty R DOM : Expr} {FVS ACC : List Expr} (h : openPisRawGoC [] nP cty D = some (FVS, ACC, R))
    (hf : projGuardFastC idx 0 R = some DOM) : guardRowsFrom D nP idx cty = some [(D + nP + idx, DOM.instantiateList ACC idx)] := by
  obtain ⟨h1, h2⟩ := openPisRawGoC_pure h
  unfold guardRowsFrom
  rw [h1]
  have := Cached.projGuardFastC_rows h2 idx 0 (D + nP) R hf
  rw [Nat.zero_add] at this
  exact this

theorem guardRowsFrom_slow {D nP idx : Nat} {cty R : Expr} {FVS ACC : List Expr} (h : openPisRawGoC [] nP cty D = some (FVS, ACC, R)) :
    guardRowsFrom D nP idx cty = projGuardRowsGoC idx (D + nP) (R.instantiateList ACC) := by
  obtain ⟨h1, -⟩ := openPisRawGoC_pure h
  unfold guardRowsFrom
  rw [h1, Cached.projGuardRowsGoC_eq]

theorem guardRowsFrom_zero (nP idx : Nat) (cty : Expr) : guardRowsFrom 0 nP idx cty = ProjH.projGuardRowsAt nP idx cty := by
  unfold guardRowsFrom ProjH.projGuardRowsAt
  rw [Nat.zero_add]
  cases openPisAtFvars nP cty 0 <;> rfl

/-- **The guard on handles goes on with con-leche's rows, `D` higher**: `chk` gets them, each well scoped at the depth above all. -/
theorem projGuardK_runs (henv : EnvWF env) {Q : Prop} {chk : List H → RM Unit} {s₀ : RState} {D nP idx : Nat} {cty : H} {CTY : Expr} (hs : KOKL P env fe s₀)
    (hc : s₀.store.decodeE cty = some CTY) (hcl : CTY.hasFvar = false)
    (hq : ∀ (s : RState) l rows, KOKL P env fe s → ProjH.projGuardRowsAt nP idx CTY = some rows →
      l.map s.store.decodeE = (rows.map fun p => Names.ren (up D) p.2).map some → Runs P env fe s (chk l) fun _ _ => Q) :
    Runs P env fe s₀ (openPisH (fun acc r => do
      match ← projGuardFastH idx 0 r with
      | some dom => let t ← instListH dom acc idx; chk [t]
      | none => let r' ← instListH r acc; guardRowsH chk [] idx (D + nP) r') [] nP cty D) fun _ _ => Q := by
  have hq' : ∀ (s : RState) l G, KOKL P env fe s → guardRowsFrom D nP idx CTY = some G → l.map s.store.decodeE = (G.map (·.2)).map some →
      Runs P env fe s (chk l) fun _ _ => Q := by
    intro s l G h1 h2 h3
    rw [guardRowsFrom_eq D nP idx hcl, guardRowsFrom_zero] at h2
    obtain ⟨rows, h4, rfl⟩ := Option.map_eq_some_iff.1 h2
    refine hq s l rows h1 h4 ?_
    rw [h3, List.map_map, List.map_map, List.map_map]; rfl
  refine pg_openPisH_runs henv nP hs rfl (fun x hx => nomatch hx) hc (Expr.WScoped.of_not_hasFvar hcl) ?_
  intro s acc ACC r R FVS hs₁ hacc hA hr hR ho
  refine Runs.bind (pg_projGuardFastH_runs idx (j := 0) hs₁ hr) ?_
  intro of s₂ _ hs₂ hx₂ hof
  revert hof
  rcases of with _ | dom <;> rcases hf : projGuardFastC idx 0 R with _ | DOM <;> intro hof <;> dsimp only
  · refine Runs.bind (pg_instListH_runs (d := 0) hs₂ (decodeE_ext hx₂ hr) (decodeList_ext hx₂ hacc)) ?_
    intro r' s₃ _ hs₃ hx₃ hr'
    rw [Expr.instantiateListC_spec] at hr'
    refine pg_guardRowsH_runs henv idx (ROWS := []) hs₃ rfl (fun x hx => nomatch hx) hr' (Expr.WScoped.instantiateList hA 0 hR) ?_
    rintro s' l L h1 h2 - ⟨G, h3, h4⟩
    refine hq' s' l G h1 (by rw [guardRowsFrom_slow ho, h3]) ?_
    rw [h2, h4]; rfl
  · simp at hof
  · simp at hof
  · simp only [Option.map_some, Option.some.injEq] at hof
    refine Runs.bind (pg_instListH_runs (d := idx) hs₂ hof (decodeList_ext hx₂ hacc)) ?_
    intro t s₃ _ hs₃ hx₃ ht
    rw [Expr.instantiateListC_spec] at ht
    exact hq' s₃ [t] _ hs₃ (guardRowsFrom_fast ho hf) (by simp [ht])

end ConLecheX86.Link
