module

public import ConLecheX86.Names.RenMain
public import ConLeche.Verify.ProjGuard
public import ConLeche.Verify.IndFrame
public import ConLeche.Verify.LooseBVar

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLeche.Expr ConLecheX86.Names

/-! ## Every variable `D` higher -/

/-- The variables `D` higher. -/
def up (D i : Nat) : Nat := D + i

theorem up_apart (D : Nat) (P : Nat → Prop) : Apart (up D) P := fun _ _ h => by unfold up at h; omega

theorem wscoped_up {D : Nat} : ∀ {e : Expr} {d : Nat}, WScoped d e → WScoped (D + d) (ren (up D) e) := by
  intro e
  induction e with
  | fvar idx ty ih =>
    intro d h
    simp only [WScoped, ren, up] at h ⊢
    exact ⟨by omega, ih h.2⟩
  | app f a ihf iha => intro d h; simp only [WScoped, ren] at h ⊢; exact ⟨ihf h.1, iha h.2⟩
  | lam f a ihf iha => intro d h; simp only [WScoped, ren] at h ⊢; exact ⟨ihf h.1, iha h.2⟩
  | forallE f a ihf iha => intro d h; simp only [WScoped, ren] at h ⊢; exact ⟨ihf h.1, iha h.2⟩
  | letE t v b iht ihv ihb => intro d h; simp only [WScoped, ren] at h ⊢; exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj s i e ih => intro d h; simp only [WScoped, ren] at h ⊢; exact ih h
  | bvar i => intro d h; simp only [WScoped, ren]
  | sort u => intro d h; simp only [WScoped, ren]
  | const n us => intro d h; simp only [WScoped, ren]
  | lit l => intro d h; simp only [WScoped, ren]

theorem ren_up_fvar (D i : Nat) (ty : Expr) : ren (up D) (.fvar i ty) = .fvar (D + i) (ren (up D) ty) := rfl

theorem hasLooseBVar_ren {ρ : Nat → Nat} : ∀ (e : Expr) (i : Nat), (ren ρ e).hasLooseBVar i = e.hasLooseBVar i := by
  intro e
  induction e with
  | _ => intro i; simp_all [ren, Expr.hasLooseBVar]

theorem hasLooseBVarB_ren {ρ : Nat → Nat} (e : Expr) (i : Nat) : (ren ρ e).hasLooseBVarB i = e.hasLooseBVarB i := by
  rw [Expr.hasLooseBVarB_eq, Expr.hasLooseBVarB_eq, hasLooseBVar_ren]

/-! ## The openings -/

theorem openPisAtFvars_up (D : Nat) : ∀ (n : Nat) (e : Expr) (i : Nat),
    openPisAtFvars n (ren (up D) e) (D + i) = (openPisAtFvars n e i).map fun p => (p.1.map (ren (up D)), ren (up D) p.2) := by
  intro n
  induction n with
  | zero => intro e i; rfl
  | succ n ih =>
    intro e i
    cases e with
    | forallE dom body =>
      simp only [openPisAtFvars, ren]
      rw [← ren_up_fvar, ← ren_instantiate1_gen, show D + i + 1 = D + (i + 1) from rfl, ih]
      cases openPisAtFvars n (body.instantiate1 (.fvar i dom)) (i + 1) <;> rfl
    | _ => rfl

/-- A row of con-leche's guard `D` higher. -/
def rowUp (D : Nat) (p : Nat × Expr) : Nat × Expr := (D + p.1, ren (up D) p.2)

theorem projGuardRowsGo_up (D : Nat) : ∀ (k d : Nat) (e : Expr),
    projGuardRowsGo k (D + d) (ren (up D) e) = (projGuardRowsGo k d e).map (List.map (rowUp D)) := by
  intro k
  induction k with
  | zero => intro d e; cases e <;> rfl
  | succ k ih =>
    intro d e
    cases e with
    | forallE dom body =>
      simp only [projGuardRowsGo, ren, hasLooseBVarB_ren]
      split
      · rw [← ren_up_fvar, ← ren_instantiate1_gen, show D + d + 1 = D + (d + 1) from rfl, ih]
        cases projGuardRowsGo k (d + 1) (body.instantiate1 (.fvar d dom)) <;> rfl
      · rw [show D + d + 1 = D + (d + 1) from rfl, ih]
    | _ => rfl

/-- The guard's rows with the constructor's telescope opened from the depth `D` on. -/
def guardRowsFrom (D nP idx : Nat) (cty : Expr) : Option (List (Nat × Expr)) :=
  match openPisAtFvars nP cty D with
  | some (_, r) => projGuardRowsGo idx (D + nP) r
  | none => none

/-- **They are con-leche's rows (`projGuardRows` behind its lookup: from the depth 0), `D` higher.** -/
theorem guardRowsFrom_eq (D nP idx : Nat) {cty : Expr} (hc : cty.hasFvar = false) :
    guardRowsFrom D nP idx cty = (guardRowsFrom 0 nP idx cty).map (List.map (rowUp D)) := by
  have h := openPisAtFvars_up D nP cty 0
  rw [ren_eq_self_of_not_hasFvar hc, Nat.add_zero] at h
  unfold guardRowsFrom
  rw [h]
  cases openPisAtFvars nP cty 0 with
  | none => rfl
  | some p => obtain ⟨fvs, r⟩ := p; rw [Nat.zero_add]; exact projGuardRowsGo_up D idx nP r

/-- A row's depth lies in the telescope. -/
theorem projGuardRowsGo_depth : ∀ (k d : Nat) {e : Expr} {rows : List (Nat × Expr)}, projGuardRowsGo k d e = some rows →
    ∀ p ∈ rows, p.1 ≤ d + k := by
  intro k
  induction k with
  | zero =>
    intro d e rows h
    cases e with
    | forallE dom body =>
      simp only [projGuardRowsGo, Option.some.injEq] at h
      subst h
      intro p hp
      rw [List.mem_singleton.1 hp]
      exact Nat.le_refl _
    | _ => simp [projGuardRowsGo] at h
  | succ k ih =>
    intro d e rows h
    cases e with
    | forallE dom body =>
      simp only [projGuardRowsGo] at h
      split at h
      · cases hr : projGuardRowsGo k (d + 1) (body.instantiate1 (.fvar d dom)) with
        | none => rw [hr] at h; exact nomatch h
        | some rs =>
          rw [hr] at h
          obtain rfl := Option.some.inj h
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact Nat.le_add_right _ _
          · have := ih (d + 1) hr p hp; omega
      · intro p hp; have := ih (d + 1) h p hp; omega
    | _ => simp [projGuardRowsGo] at h

theorem guardRowsFrom_depth {D nP idx : Nat} {cty : Expr} {rows : List (Nat × Expr)} (h : guardRowsFrom D nP idx cty = some rows) :
    ∀ p ∈ rows, p.1 ≤ D + nP + idx := by
  unfold guardRowsFrom at h
  split at h
  · exact projGuardRowsGo_depth idx (D + nP) h
  · exact nomatch h

/-! ## The questions -/

structure RenLaw (r : CoreFns) : Prop where
  whnf : ∀ {ρ : Nat → Nat} {d dr : Nat} {e : Expr}, Apart ρ (Occ e) → WScoped d e → WScoped dr (ren ρ e) →
    r.whnf dr (ren ρ e) = (r.whnf d e).map (ren ρ)
  inferIO : ∀ {ρ : Nat → Nat} {d dr : Nat} {e : Expr}, Apart ρ (Occ e) → WScoped d e → WScoped dr (ren ρ e) →
    r.inferIO dr (ren ρ e) = (r.inferIO d e).map (ren ρ)
  whnf_ws : ∀ {d : Nat} {e e' : Expr}, r.whnf d e = .ok e' → WScoped d e → WScoped d e'
  inferIO_ws : ∀ {d : Nat} {e e' : Expr}, r.inferIO d e = .ok e' → WScoped d e → WScoped d e'

theorem RenLaw.pure {mode : CheckMode} {eager : Bool} {env : Env} (henv : EnvWF env) : RenLaw (pureFns mode eager env) where
  whnf ha hw hr := whnf_ren henv ha hw hr
  inferIO ha hw hr := inferTypeIO_ren henv ha hw hr
  whnf_ws h hw := whnf_WScoped henv h hw
  inferIO_ws h hw := inferTypeIO_WScoped henv h hw

theorem RenLaw.ioView {r : CoreFns} (h : RenLaw r) : RenLaw r.ioView where
  whnf := h.whnf
  inferIO := h.inferIO
  whnf_ws := h.whnf_ws
  inferIO_ws := h.inferIO_ws

/-- **The walk to a family's sort from the depth `D` on finds con-leche's sort.** -/
theorem formerSortLoop_up {r : CoreFns} (hr : RenLaw r) {D : Nat} : ∀ (n : Nat) {d : Nat} {e : Expr}, WScoped d e →
    formerSortLoop r.whnf (D + d) n (ren (up D) e) = formerSortLoop r.whnf d n e := by
  intro n
  induction n with
  | zero =>
    intro d e hw
    simp only [formerSortLoop]
    rw [hr.whnf (up_apart D _) hw (wscoped_up hw)]
    cases r.whnf d e with
    | error err => rfl
    | ok w => cases w <;> rfl
  | succ n ih =>
    intro d e hw
    simp only [formerSortLoop]
    rw [hr.whnf (up_apart D _) hw (wscoped_up hw)]
    cases hh : r.whnf d e with
    | error err => rfl
    | ok w =>
      have hww := hr.whnf_ws hh hw
      cases w with
      | forallE dom b =>
        simp only [WScoped] at hww
        have h := ih (WScoped.instantiate1 hww.1 0 hww.2)
        rw [ren_instantiate1_gen] at h
        exact h
      | _ => rfl

/-- The same at the start: a term without variables. -/
theorem formerSortLoop_closed {r : CoreFns} (hr : RenLaw r) (D n : Nat) {e : Expr} (hc : e.hasFvar = false) :
    formerSortLoop r.whnf D n e = formerSortLoop r.whnf 0 n e := by
  have h := formerSortLoop_up hr (D := D) n (d := 0) (e := e) (WScoped.of_not_hasFvar hc)
  rwa [ren_eq_self_of_not_hasFvar hc] at h

/-- **All rows `D` higher at one depth above them answer as con-leche's at their own.** -/
theorem checkGuardRows_up {r : CoreFns} (hr : RenLaw r) (g : Level) {D top : Nat} : ∀ {rows : List (Nat × Expr)}, GuardRowsWS rows →
    (∀ p ∈ rows, D + p.1 ≤ top) → checkGuardRows r.inferIO r.whnf g (rows.map fun p => (top, ren (up D) p.2)) = .ok () →
    checkGuardRows r.inferIO r.whnf g rows = .ok () := by
  intro rows
  induction rows with
  | nil => intro _ _ _; rfl
  | cons p rest ih =>
    obtain ⟨d, dom⟩ := p
    intro hw ht h
    have hd := hw.head
    have htop : D + d ≤ top := ht (d, dom) List.mem_cons_self
    simp only [List.map_cons, checkGuardRows] at h ⊢
    rw [hr.inferIO (up_apart D _) hd ((wscoped_up hd).mono htop)] at h
    cases hi : r.inferIO d dom with
    | error err => rw [hi] at h; exact nomatch h
    | ok t =>
      have ht' := hr.inferIO_ws hi hd
      rw [hi] at h
      simp only [Except.map, bind, Except.bind] at h ⊢
      rw [hr.whnf (up_apart D _) ht' ((wscoped_up ht').mono htop)] at h
      cases hh : r.whnf d t with
      | error err => rw [hh] at h; exact nomatch h
      | ok w =>
        rw [hh] at h
        simp only [Except.map] at h ⊢
        cases w with
        | sort u =>
          simp only [ren] at h ⊢
          by_cases hz : Level.zeroWhereZero g u = true
          · simp only [hz] at h ⊢
            exact ih hw.tail (fun p hp => ht p (List.mem_cons_of_mem _ hp)) h
          · simp only [hz] at h
            exact nomatch h
        | _ => exact nomatch h

end ConLecheX86.Link
