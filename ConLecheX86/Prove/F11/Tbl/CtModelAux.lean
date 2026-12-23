import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.M4b.Proof.StructInstall
import ConLecheX86.M3b.ProjGuardLink

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLeche

namespace ConLecheX86.Prove.F11.Tbl.CtModelAux

/-! ## Pure facts about the bvar indices of a term -/

/-- Every bvar index of the term is below `N` (an `fvar`'s annotation is not entered: neither `bvarBound` nor
`hasLooseBVarInP` reads it). -/
def BvarsLt (N : Nat) : Expr → Prop
  | .bvar j => j < N
  | .app f a => BvarsLt N f ∧ BvarsLt N a
  | .lam t b => BvarsLt N t ∧ BvarsLt N b
  | .forallE t b => BvarsLt N t ∧ BvarsLt N b
  | .letE t v b => BvarsLt N t ∧ BvarsLt N v ∧ BvarsLt N b
  | .proj _ _ x => BvarsLt N x
  | .fvar _ _ | .sort _ | .const _ _ | .lit _ => True

theorem bvarBound_le {N : Nat} : ∀ (E : Expr), BvarsLt N E → E.bvarBound ≤ N := by
  intro E
  induction E with
  | bvar j => intro h; simp only [BvarsLt] at h; simp only [Expr.bvarBound]; omega
  | fvar _ _ _ => intro _; simp only [Expr.bvarBound]; omega
  | sort _ => intro _; simp only [Expr.bvarBound]; omega
  | const _ _ => intro _; simp only [Expr.bvarBound]; omega
  | lit _ => intro _; simp only [Expr.bvarBound]; omega
  | app f a ihf iha =>
    intro h; simp only [BvarsLt] at h
    have h1 := ihf h.1; have h2 := iha h.2
    simp only [Expr.bvarBound]; omega
  | lam t b iht ihb =>
    intro h; simp only [BvarsLt] at h
    have h1 := iht h.1; have h2 := ihb h.2
    simp only [Expr.bvarBound]; omega
  | forallE t b iht ihb =>
    intro h; simp only [BvarsLt] at h
    have h1 := iht h.1; have h2 := ihb h.2
    simp only [Expr.bvarBound]; omega
  | letE t v b iht ihv ihb =>
    intro h; simp only [BvarsLt] at h
    have h1 := iht h.1; have h2 := ihv h.2.1; have h3 := ihb h.2.2
    simp only [Expr.bvarBound]; omega
  | proj _ _ x ih =>
    intro h; simp only [BvarsLt] at h
    simp only [Expr.bvarBound]; exact ih h

/-- A window at least as wide as every bvar index: the window test is the negation of the bound test. -/
theorem inP_eq {N w : Nat} (hw : N ≤ w) :
    ∀ (E : Expr), BvarsLt N E → ∀ d, Expr.hasLooseBVarInP w E d = !decide (E.bvarBound ≤ d) := by
  have leaf : ∀ (E : Expr) (d : Nat), E.bvarBound = 0 → Expr.hasLooseBVarInP w E d = !decide (E.bvarBound ≤ d) :=
    fun E d h0 => by
      rw [Expr.hasLooseBVarInP_cut (by rw [Expr.bvarB_eq, h0]; exact Nat.zero_le _), h0]
      simp
  intro E
  induction E with
  | bvar j =>
    intro h d; simp only [BvarsLt] at h
    rw [ConLecheX86.Link.pg_inP_bvar]; simp only [Expr.bvarBound]
    by_cases h1 : d ≤ j
    · have h2 : j < d + w := by omega
      have h3 : ¬ j + 1 ≤ d := by omega
      simp [h1, h2, h3]
    · have h3 : j + 1 ≤ d := by omega
      simp [h1, h3]
  | fvar _ _ _ => intro _ d; exact leaf _ d rfl
  | sort _ => intro _ d; exact leaf _ d rfl
  | const _ _ => intro _ d; exact leaf _ d rfl
  | lit _ => intro _ d; exact leaf _ d rfl
  | app f a ihf iha =>
    intro h d; simp only [BvarsLt] at h
    rw [ConLecheX86.Link.pg_inP_app, ihf h.1 d, iha h.2 d]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le]
    simp only [Expr.bvarBound]; omega
  | lam t b iht ihb =>
    intro h d; simp only [BvarsLt] at h
    rw [ConLecheX86.Link.pg_inP_lam, iht h.1 d, ihb h.2 (d + 1)]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le]
    simp only [Expr.bvarBound]; omega
  | forallE t b iht ihb =>
    intro h d; simp only [BvarsLt] at h
    rw [ConLecheX86.Link.pg_inP_forallE, iht h.1 d, ihb h.2 (d + 1)]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le]
    simp only [Expr.bvarBound]; omega
  | letE t v b iht ihv ihb =>
    intro h d; simp only [BvarsLt] at h
    rw [ConLecheX86.Link.pg_inP_letE, iht h.1 d, ihv h.2.1 d, ihb h.2.2 (d + 1)]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le]
    simp only [Expr.bvarBound]; omega
  | proj _ _ x ih =>
    intro h d; simp only [BvarsLt] at h
    rw [ConLecheX86.Link.pg_inP_proj, ih h d]; rfl

/-! ## The store: every stored bvar index is `< 2^16` -/

theorem bvarsLt_of_decode {st : Store} (hwf : st.WF) :
    ∀ {E : Expr} {h : Handle}, st.decodeE h = some E → BvarsLt (2 ^ 16) E := by
  intro E
  induction E with
  | bvar j =>
    intro h hd
    have hn := WalkPureAux.node_of_viewE (ConLecheX86.Link.decodeE_bvar_inv hd)
    unfold Store.node? at hn
    obtain ⟨ent, he, hent⟩ := Option.map_eq_some_iff.mp hn
    have hf := hwf.fits h ent he
    rw [hent] at hf
    simpa [Node.fits, BvarsLt] using hf
  | fvar _ _ _ => intro _ _; trivial
  | sort _ => intro _ _; trivial
  | const _ _ => intro _ _; trivial
  | lit _ => intro _ _; trivial
  | app f a ihf iha =>
    intro h hd
    obtain ⟨_, _, -, -, -, hdf, hda⟩ := ConLecheX86.Link.decodeE_app_inv hd
    exact ⟨ihf hdf, iha hda⟩
  | lam t b iht ihb =>
    intro h hd
    obtain ⟨_, _, -, -, -, hdt, hdb⟩ := ConLecheX86.Link.decodeE_lam_inv hd
    exact ⟨iht hdt, ihb hdb⟩
  | forallE t b iht ihb =>
    intro h hd
    obtain ⟨_, _, -, -, -, hdt, hdb⟩ := ConLecheX86.Link.decodeE_forallE_inv hd
    exact ⟨iht hdt, ihb hdb⟩
  | letE t v b iht ihv ihb =>
    intro h hd
    obtain ⟨_, _, _, -, -, -, -, hdt, hdv, hdb⟩ := ConLecheX86.Link.decodeE_letE_inv hd
    exact ⟨iht hdt, ihv hdv, ihb hdb⟩
  | proj _ _ x ih =>
    intro h hd
    obtain ⟨_, _, -, -, -, -, hdx⟩ := ConLecheX86.Link.decodeE_proj_inv hd
    exact ih hdx

/-! ## The saturated branch's walk -/

variable {σ : Type} [IndCtx σ]

open WalkPureAux in
/-- `bvarBoundGoSh` runs to `E.bvarBound` (the decode's), the state unchanged, the memo invariant kept, for every
expression handle below `3 * fuel` of a well-formed store. -/
theorem walk_ok {s : σ} (hwf : (IndCtx.store s).WF) : ∀ (fuel : Nat) (memo : Std.HashMap Handle Nat)
    (h : Handle) (E : Expr), ConLecheX86.Link.Ind.MemoOK_si' Expr.bvarBound (IndCtx.store s) memo →
    (IndCtx.store s).decodeE h = some E → h < 3 * fuel →
    ∃ memo', ConLecheX86.Link.Ind.MemoOK_si' Expr.bvarBound (IndCtx.store s) memo' ∧
      (bvarBoundGoSh (σ := σ) memo fuel h).run s = .ok ((E.bvarBound, memo'), s)
  | 0, _, _, _, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, memo, h, E, hm, hd, hlt => by
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp (viewE_isSome_of_decodeE (by rw [hd]; rfl))
    have hk := kids hwf hv
    have hsh := ConLecheX86.Link.Ind.decodeE_view_si' hwf hv hd
    have fl := fun {c : Nat} (hc : c + 3 ≤ h) => fuel_lt hc hlt
    rw [bvarBoundGoSh.eq_2]
    cases hmh : memo[h]? with
    | some r =>
      have hr := ConLecheX86.Link.Ind.MemoOK_si'.hit hm hd hmh
      subst hr
      exact ⟨memo, hm, rfl⟩
    | none =>
      dsimp only
      rw [StateT.run_bind, view_run hv, ok_bind]
      cases w with
      | bvar i =>
        dsimp only at hsh ⊢; subst hsh
        exact ⟨_, ConLecheX86.Link.Ind.MemoOK_si'.insert hm hd rfl, rfl⟩
      | fvar _ _ =>
        obtain ⟨_, -, rfl⟩ := hsh
        exact ⟨_, ConLecheX86.Link.Ind.MemoOK_si'.insert hm hd rfl, rfl⟩
      | sort _ =>
        obtain ⟨_, -, rfl⟩ := hsh
        exact ⟨_, ConLecheX86.Link.Ind.MemoOK_si'.insert hm hd rfl, rfl⟩
      | const _ _ =>
        obtain ⟨_, _, -, -, rfl⟩ := hsh
        exact ⟨_, ConLecheX86.Link.Ind.MemoOK_si'.insert hm hd rfl, rfl⟩
      | natLit _ =>
        dsimp only at hsh ⊢; subst hsh
        exact ⟨_, ConLecheX86.Link.Ind.MemoOK_si'.insert hm hd rfl, rfl⟩
      | strLit _ =>
        obtain ⟨_, -, rfl⟩ := hsh
        exact ⟨_, ConLecheX86.Link.Ind.MemoOK_si'.insert hm hd rfl, rfl⟩
      | app f a =>
        obtain ⟨⟨-, hf3⟩, ⟨-, ha3⟩⟩ := hk
        obtain ⟨F, A, hdf, hda, rfl⟩ := hsh
        obtain ⟨m1, hm1, r1⟩ := walk_ok hwf fuel memo f F hm hdf (fl hf3)
        obtain ⟨m2, hm2, r2⟩ := walk_ok hwf fuel m1 a A hm1 hda (fl ha3)
        refine ⟨_, ConLecheX86.Link.Ind.MemoOK_si'.insert hm2 hd rfl, ?_⟩
        simp only [StateT.run_bind, r1, r2, ok_bind, StateT.run_pure, pure_ok, Expr.bvarBound]
      | lam t b =>
        obtain ⟨⟨-, ht3⟩, ⟨-, hb3⟩⟩ := hk
        obtain ⟨T, B, hdt, hdb, rfl⟩ := hsh
        obtain ⟨m1, hm1, r1⟩ := walk_ok hwf fuel memo t T hm hdt (fl ht3)
        obtain ⟨m2, hm2, r2⟩ := walk_ok hwf fuel m1 b B hm1 hdb (fl hb3)
        refine ⟨_, ConLecheX86.Link.Ind.MemoOK_si'.insert hm2 hd rfl, ?_⟩
        simp only [StateT.run_bind, r1, r2, ok_bind, StateT.run_pure, pure_ok, Expr.bvarBound]
      | forallE t b =>
        obtain ⟨⟨-, ht3⟩, ⟨-, hb3⟩⟩ := hk
        obtain ⟨T, B, hdt, hdb, rfl⟩ := hsh
        obtain ⟨m1, hm1, r1⟩ := walk_ok hwf fuel memo t T hm hdt (fl ht3)
        obtain ⟨m2, hm2, r2⟩ := walk_ok hwf fuel m1 b B hm1 hdb (fl hb3)
        refine ⟨_, ConLecheX86.Link.Ind.MemoOK_si'.insert hm2 hd rfl, ?_⟩
        simp only [StateT.run_bind, r1, r2, ok_bind, StateT.run_pure, pure_ok, Expr.bvarBound]
      | letE t v b =>
        obtain ⟨⟨-, ht3⟩, ⟨-, hv3⟩, ⟨-, hb3⟩⟩ := hk
        obtain ⟨T, V, B, hdt, hdv, hdb, rfl⟩ := hsh
        obtain ⟨m1, hm1, r1⟩ := walk_ok hwf fuel memo t T hm hdt (fl ht3)
        obtain ⟨m2, hm2, r2⟩ := walk_ok hwf fuel m1 v V hm1 hdv (fl hv3)
        obtain ⟨m3, hm3, r3⟩ := walk_ok hwf fuel m2 b B hm2 hdb (fl hb3)
        refine ⟨_, ConLecheX86.Link.Ind.MemoOK_si'.insert hm3 hd rfl, ?_⟩
        simp only [StateT.run_bind, r1, r2, r3, ok_bind, StateT.run_pure, pure_ok, Expr.bvarBound]
      | proj _ _ x =>
        obtain ⟨-, hx3⟩ := hk
        obtain ⟨_, X, -, hdx, rfl⟩ := hsh
        obtain ⟨m1, hm1, r1⟩ := walk_ok hwf fuel memo x X hm hdx (fl hx3)
        refine ⟨_, ConLecheX86.Link.Ind.MemoOK_si'.insert hm1 hd rfl, ?_⟩
        simp only [StateT.run_bind, r1, ok_bind, StateT.run_pure, pure_ok, Expr.bvarBound]

/-! ## `looseBVarsBoundedFast` at `coreWalkFuel`: the bound test on the decode -/

/-- On a live handle of a well-formed store, `looseBVarsBoundedFast coreWalkFuel k e` answers
`decide (E.bvarBound ≤ k)` for the decode `E`, the state unchanged (saturated or not). -/
theorem lbf_run {k : Nat} {s : σ} {e : Handle} {E : Expr} (hwf : (IndCtx.store s).WF)
    (hl : F7.LiveE (IndCtx.store s) e) (hd : (IndCtx.store s).decodeE e = some E) :
    (looseBVarsBoundedFast (σ := σ) coreWalkFuel k e).run s = .ok (decide (E.bvarBound ≤ k), s) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  by_cases hsat : (IndCtx.store s).lbr e = satLbr
  · obtain ⟨m', -, hw⟩ := walk_ok hwf coreWalkFuel ∅ e E (ConLecheX86.Link.Ind.MemoOK_si'.empty _ _) hd
      (WalkPureAux.lt_fuel (F7.LiveE.lt32 hwf hl))
    simp only [StateT.run] at hw
    simp [looseBVarsBoundedFast, bvarB, getStore, hv, hsat, hw, StateT.run, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]
  · have h1 := ConLecheX86.Link.lbr_spec hwf hd
    have heq := h1.2 (Nat.lt_of_le_of_ne h1.1 hsat)
    rw [← heq]
    simp [looseBVarsBoundedFast, bvarB, getStore, hv, hsat, StateT.run, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]

end ConLecheX86.Prove.F11.Tbl.CtModelAux
