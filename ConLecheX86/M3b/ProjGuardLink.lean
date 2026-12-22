module

public import ConLecheX86.M3b.ProjGuard
public import ConLecheX86.M3b.Runs
public import ConLecheX86.M3b.ProjLemmas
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
    · obtain ⟨ty, hv, -, -⟩ := decodeE_fvar_inv hd; rw [hv]; rfl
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
    · obtain ⟨ty, hv, -, -⟩ := decodeE_fvar_inv hd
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

/-- `mkE (.fvar i t)` (M1's intern): the free variable of the decoded type. -/
theorem pg_mkE_fvar_runs {s₀ : RState} {i : Nat} {t : H} {T : Expr} (hs : KOKL P env fe s₀)
    (ht : s₀.store.decodeE t = some T) :
    Runs P env fe s₀ (mkE (.fvar i t)) (fun st r => st.decodeE r = some (.fvar i T)) := by
  intro r s' h
  obtain ⟨st', hi, rfl⟩ := liftW_ok.mp h
  have hi' : s₀.store.intern (.e (.fvar i t)) = some (r, st') := hi
  have h3 := mkFVar_spec (idx := i) hs.wf ht hi'
  have hg := Kept.intern_grows (v := .e (.fvar i t)) hs.wf (by simp [Store.KidsOK, ht]) hi'
  exact ⟨hs.grow h3.1 hg, h3.2.1, h3.2.2⟩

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

/-- The answer relation of the opening: the substitution and the residual decode to CoreC's (the free
variables are not read by the guard). -/
def pg_OpenRel (st : Store) :
    Option (List H × List H × H) → Option (List Expr × List Expr × Expr) → Prop
  | some (_, acc', r), some (_, ACC', R) => st.decodeList acc' = some ACC' ∧ st.decodeE r = some R
  | none, none => True
  | _, _ => False

/-- **`openPisRawGoH` is CoreC's `openPisRawGoC`** on the decodes. -/
theorem pg_openPisRawGoH_runs : ∀ (n : Nat) {s₀ : RState} {acc : List H} {ACC : List Expr} {e : H}
    {E : Expr} {i : Nat}, KOKL P env fe s₀ → s₀.store.decodeList acc = some ACC →
    s₀.store.decodeE e = some E →
    Runs P env fe s₀ (openPisRawGoH acc n e i)
      (fun st o => pg_OpenRel st o (openPisRawGoC ACC n E i))
  | 0, s₀, acc, ACC, e, E, i, hs, hacc, he => by
    rw [openPisRawGoH]
    exact Runs.pure' hs ⟨hacc, he⟩
  | n + 1, s₀, acc, ACC, e, E, i, hs, hacc, he => by
    rw [openPisRawGoH]
    refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
    intro v hv
    have hv := (viewE_ok.mp hv).1
    split
    · next dom body =>
      obtain ⟨DOM, BODY, rfl, hdom, hbody⟩ := pg_view_forallE hs.wf hv he
      refine Runs.bind (pg_instListH_runs (d := 0) hs hdom hacc) ?_
      intro t s₁ _ hs₁ hx₁ ht
      refine Runs.bind (pg_mkE_fvar_runs (i := i) hs₁ ht) ?_
      intro fv s₂ _ hs₂ hx₂ hfv
      have hacc₂ := pg_decodeList_cons hfv (decodeList_ext (hx₁.trans hx₂) hacc)
      refine Runs.bind (pg_openPisRawGoH_runs n hs₂ hacc₂ (decodeE_ext (hx₁.trans hx₂) hbody)) ?_
      intro o s₃ _ hs₃ _ ho
      have hC : openPisRawGoC ACC (n + 1) (.forallE DOM BODY) i =
          match openPisRawGoC (.fvar i (Expr.instantiateListC DOM ACC 0) :: ACC) n BODY (i + 1) with
          | some (fvs, acc', e) => some (.fvar i (Expr.instantiateListC DOM ACC 0) :: fvs, acc', e)
          | none => none := rfl
      rw [hC]
      revert ho
      rcases o with _ | ⟨fvs, acc', r⟩ <;>
        rcases openPisRawGoC (.fvar i (Expr.instantiateListC DOM ACC 0) :: ACC) n BODY (i + 1) with
          _ | ⟨FVS, ACC', R⟩ <;> intro ho <;> simp only [pg_OpenRel] at ho
      · exact Runs.pure' hs₃ trivial
      · exact Runs.pure' hs₃ ho
    · next hne =>
      exact Runs.pure' hs (by rw [pg_openPisRawGoC_nf (pg_not_forallE hv he hne)]; trivial)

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

/-- **`projGuardRowsGoH` is CoreC's `projGuardRowsGoC`** on the decodes. -/
theorem pg_projGuardRowsGoH_runs : ∀ (k : Nat) {s₀ : RState} {d : Nat} {e : H} {E : Expr},
    KOKL P env fe s₀ → s₀.store.decodeE e = some E →
    Runs P env fe s₀ (projGuardRowsGoH k d e) (fun st o =>
      o.map (List.map fun p => (p.1, st.decodeE p.2)) =
        (projGuardRowsGoC k d E).map (List.map fun p => (p.1, some p.2)))
  | 0, s₀, d, e, E, hs, he => by
    rw [projGuardRowsGoH]
    refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
    intro v hv
    have hv := (viewE_ok.mp hv).1
    split
    · next dom body =>
      obtain ⟨DOM, BODY, rfl, hdom, -⟩ := pg_view_forallE hs.wf hv he
      exact Runs.pure' hs (by simp [projGuardRowsGoC, hdom])
    · next hne =>
      exact Runs.pure' hs (by rw [pg_projGuardRowsGoC_nf (pg_not_forallE hv he hne)]; rfl)
  | k + 1, s₀, d, e, E, hs, he => by
    rw [projGuardRowsGoH]
    refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
    intro v hv
    have hv := (viewE_ok.mp hv).1
    split
    · next dom body =>
      obtain ⟨DOM, BODY, rfl, hdom, hbody⟩ := pg_view_forallE hs.wf hv he
      refine Runs.bind_read (fun _ _ h => (pg_hasLooseBVarBH_ok hs.wf hbody h).1) ?_
      intro b hb
      have hb := (pg_hasLooseBVarBH_ok hs.wf hbody hb).2
      subst hb
      split
      · next hc =>
        refine Runs.bind (pg_mkE_fvar_runs (i := d) hs hdom) ?_
        intro fv s₁ _ hs₁ hx₁ hfv
        refine Runs.bind (pg_inst1H_runs (d := 0) hs₁ (decodeE_ext hx₁ hbody) hfv) ?_
        intro b' s₂ _ hs₂ hx₂ hb'
        refine Runs.bind (pg_projGuardRowsGoH_runs k (d := d + 1) hs₂ hb') ?_
        intro o s₃ _ hs₃ hx₃ ho
        have hdom₃ := decodeE_ext (hx₁.trans (hx₂.trans hx₃)) hdom
        have hC : projGuardRowsGoC (k + 1) d (.forallE DOM BODY) =
            match projGuardRowsGoC k (d + 1) (BODY.instantiate1 (.fvar d DOM) 0) with
            | some rows => some ((d, DOM) :: rows)
            | none => none := by
          simp only [projGuardRowsGoC, hc, ↓reduceIte, Expr.instantiate1C_spec]; rfl
        rw [hC]
        revert ho
        rcases o with _ | rows <;>
          rcases projGuardRowsGoC k (d + 1) (BODY.instantiate1 (.fvar d DOM) 0) with _ | ROWS <;>
          intro ho
        · exact Runs.pure' hs₃ rfl
        · simp at ho
        · simp at ho
        · refine Runs.pure' hs₃ ?_
          simp only [Option.map_some, Option.some.injEq] at ho ⊢
          simp only [List.map_cons, hdom₃, ho]
      · next hc =>
        refine (pg_projGuardRowsGoH_runs k hs hbody).mono ?_
        intro st o _ ho
        simpa [projGuardRowsGoC, hc] using ho
    · next hne =>
      exact Runs.pure' hs (by rw [pg_projGuardRowsGoC_nf (pg_not_forallE hv he hne)]; rfl)

/-! ## The guard's rows -/

/-- `projGuardRowsH` is CoreC's `projGuardRowsC` on the decodes. -/
theorem pg_projGuardRowsH_C {s₀ : RState} {nP idx : Nat} {cty : H} {CTY : Expr}
    (hs : KOKL P env fe s₀) (hc : s₀.store.decodeE cty = some CTY) :
    Runs P env fe s₀ (projGuardRowsH nP idx cty) (fun st o =>
      o.map (List.map fun p => (p.1, st.decodeE p.2)) =
        (projGuardRowsC nP idx CTY).map (List.map fun p => (p.1, some p.2))) := by
  unfold projGuardRowsH
  refine Runs.bind (pg_openPisRawGoH_runs nP (acc := []) (ACC := []) (i := 0) hs rfl hc) ?_
  intro o s₁ _ hs₁ hx₁ ho
  unfold projGuardRowsC
  revert ho
  rcases o with _ | ⟨fvs, acc, r⟩ <;> rcases openPisRawGoC [] nP CTY 0 with _ | ⟨FVS, ACC, R⟩ <;>
    intro ho <;> simp only [pg_OpenRel] at ho
  · exact Runs.pure' hs₁ rfl
  · obtain ⟨hacc, hr⟩ := ho
    dsimp only
    refine Runs.bind (pg_projGuardFastH_runs idx (j := 0) hs₁ hr) ?_
    intro of s₂ _ hs₂ hx₂ hof
    revert hof
    rcases of with _ | dom <;> rcases projGuardFastC idx 0 R with _ | DOM <;> intro hof <;>
      dsimp only
    · refine Runs.bind (pg_instListH_runs (d := 0) hs₂ (decodeE_ext hx₂ hr)
        (decodeList_ext hx₂ hacc)) ?_
      intro r' s₃ _ hs₃ hx₃ hr'
      exact pg_projGuardRowsGoH_runs idx (d := nP) hs₃ hr'
    · simp at hof
    · simp at hof
    · simp only [Option.map_some, Option.some.injEq] at hof
      refine Runs.bind (pg_instListH_runs (d := idx) hs₂ hof (decodeList_ext hx₂ hacc)) ?_
      intro t s₃ _ hs₃ hx₃ ht
      exact Runs.pure' hs₃ (by simp [ht])

/-- **The guard rows on handles are con-leche's**: a successful run keeps `KOKL`, grows the store, and returns the rows of con-leche's
pure `projGuardRows` after its lookup (`ProjH.projGuardRowsAt`), each row's handle decoding to its term. -/
theorem projGuardRowsH_runs : ∀ {s₀ : RState} {nP idx : Nat} {cty : H} {CTY : Expr},
    KOKL P env fe s₀ → s₀.store.decodeE cty = some CTY →
    Runs P env fe s₀ (projGuardRowsH nP idx cty)
      (fun st o => o.map (List.map fun p => (p.1, st.decodeE p.2)) =
        (ProjH.projGuardRowsAt nP idx CTY).map (List.map fun p => (p.1, some p.2))) := by
  intro s₀ nP idx cty CTY hs hc
  have heq : projGuardRowsC nP idx CTY = ProjH.projGuardRowsAt nP idx CTY := by
    unfold ProjH.projGuardRowsAt
    cases ho : openPisAtFvars nP CTY 0 with
    | none => exact Cached.projGuardRowsC_none ho
    | some p =>
      obtain ⟨fvs, r⟩ := p
      exact Cached.projGuardRowsC_some ho
  rw [← heq]
  exact pg_projGuardRowsH_C hs hc

end ConLecheX86.Link
