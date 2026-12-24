module

public import ConLecheX86.M3k.OpenLink
public import ConLecheX86.M3a.CloseLink
public import ConLecheX86.M3k.Iface

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

variable {P env : Env} {fe : EnvV}

/-- A nest of one binder is closed as one binder is. -/
theorem abstractRange_one (e : Expr) (d c : Nat) : e.abstractRange d 1 c = e.abstract1 d c := by
  revert c
  induction e with
  | fvar idx ty ih =>
    intro c
    simp only [Expr.abstractRange, Expr.abstract1]
    by_cases h : idx = d
    · subst h; rw [ite_eq_left ⟨Nat.le_refl _, Nat.lt_succ_self _⟩]; simp
    · rw [ite_eq_right (by omega)]; simp [h]
  | _ => intro c; simp_all [Expr.abstractRange, Expr.abstract1]

/-- An instance of a term is scoped only if the term is: its variables stay. -/
theorem wscoped_of_instantiate1 {d : Nat} {v : Expr} : ∀ (e : Expr) (k : Nat), Expr.WScoped d (e.instantiate1 v k) → Expr.WScoped d e := by
  intro e
  induction e with
  | bvar i => intro k _; simp only [Expr.WScoped]
  | _ => intro k h; simp_all only [Expr.instantiate1, Expr.WScoped]; try (first | exact ⟨by grind, by grind⟩ | grind)

theorem wscoped_of_instantiateList {d : Nat} : ∀ (vs : List Expr) (e : Expr) (k : Nat), Expr.WScoped d (e.instantiateList vs k) → Expr.WScoped d e
  | [], e, k, h => by rwa [Expr.instantiateList_nil] at h
  | v :: vs, e, k, h => by
    rw [Expr.instantiateList_cons] at h
    exact wscoped_of_instantiateList vs e (k + 1) (wscoped_of_instantiate1 _ k h)

/-- Closing the `n` variables from `d` on leaves a term scoped at `d`. -/
theorem wscoped_abstractRange {d n : Nat} : ∀ {e : Expr} (c : Nat), Expr.WScoped (d + n) e → Expr.WScoped d (e.abstractRange d n c) := by
  intro e
  induction e with
  | fvar idx ty _ =>
    intro c h
    simp only [Expr.abstractRange]
    simp only [Expr.WScoped] at h
    split
    · simp only [Expr.WScoped]
    · simp only [Expr.WScoped]; exact ⟨by omega, h.2⟩
  | app f a ihf iha => intro c h; simp only [Expr.abstractRange, Expr.WScoped] at h ⊢; exact ⟨ihf c h.1, iha c h.2⟩
  | lam f a ihf iha => intro c h; simp only [Expr.abstractRange, Expr.WScoped] at h ⊢; exact ⟨ihf c h.1, iha _ h.2⟩
  | forallE f a ihf iha => intro c h; simp only [Expr.abstractRange, Expr.WScoped] at h ⊢; exact ⟨ihf c h.1, iha _ h.2⟩
  | letE t v b iht ihv ihb => intro c h; simp only [Expr.abstractRange, Expr.WScoped] at h ⊢; exact ⟨iht c h.1, ihv c h.2.1, ihb _ h.2.2⟩
  | proj s i e ih => intro c h; simp only [Expr.abstractRange, Expr.WScoped] at h ⊢; exact ih c h
  | bvar i => intro c h; simp only [Expr.abstractRange, Expr.WScoped]
  | sort u => intro c h; simp only [Expr.abstractRange, Expr.WScoped]
  | const n us => intro c h; simp only [Expr.abstractRange, Expr.WScoped]
  | lit l => intro c h; simp only [Expr.abstractRange, Expr.WScoped]

/-- A nest's first variables are a nest. -/
theorem Nest.take {st : Store} {vs : List Handle} {d : Nat} (h : Nest st vs d) (j : Nat) : Nest st (vs.take j) d := by
  have key : ∀ (i : Nat) (v : Handle), (vs.take j)[i]? = some v → vs[i]? = some v := fun i v hv => by
    rw [List.getElem?_take] at hv
    split at hv
    · exact hv
    · exact nomatch hv
  exact ⟨fun i v hv => h.near i v (key i v hv), fun i v hv => h.far i v (key i v hv)⟩

/-- The terms of a list that were well scoped at the depth are what they were. -/
theorem OpenOK.keepList {s₀ s₁ : RState} {d : Nat} {v : Handle} {DOM : Expr} (h : OpenOK P env fe s₀ s₁ d v DOM) (hwf : s₀.store.WF) :
    ∀ {l : List Handle} {L : List Expr}, s₀.store.decodeList l = some L → (∀ x ∈ L, Expr.WScoped d x) → s₁.store.decodeList l = some L := by
  intro l
  induction l with
  | nil => intro L hd _; exact hd
  | cons a l ih =>
    intro L hd hw
    unfold Store.decodeList at hd ⊢
    rw [List.mapM_cons] at hd ⊢
    cases ha : s₀.store.decodeE a with
    | none => rw [ha] at hd; exact nomatch hd
    | some A =>
      cases hl : l.mapM s₀.store.decodeE with
      | none => rw [ha, hl] at hd; exact nomatch hd
      | some L' =>
        rw [ha, hl] at hd
        obtain rfl : A :: L' = L := Option.some.inj hd
        rw [h.keep hwf ha (hw A List.mem_cons_self)]
        have h1 : l.mapM s₁.store.decodeE = some L' := ih hl fun x hx => hw x (List.mem_cons_of_mem _ hx)
        rw [h1]; rfl

/-- The same for the rows. -/
theorem OpenOK.keepMap {s₀ s₁ : RState} {d : Nat} {v : Handle} {DOM : Expr} (h : OpenOK P env fe s₀ s₁ d v DOM) (hwf : s₀.store.WF) :
    ∀ {l : List Handle} {L : List Expr}, l.map s₀.store.decodeE = L.map some → (∀ x ∈ L, Expr.WScoped d x) → l.map s₁.store.decodeE = L.map some := by
  intro l
  induction l with
  | nil => intro L hd _; cases L with | nil => rfl | cons _ _ => simp at hd
  | cons a l ih =>
    intro L hd hw
    cases L with
    | nil => simp at hd
    | cons A L =>
      simp only [List.map_cons, List.cons.injEq] at hd ⊢
      exact ⟨h.keep hwf hd.1 (hw A List.mem_cons_self), ih hd.2 fun x hx => hw x (List.mem_cons_of_mem _ hx)⟩

end ConLecheX86.Link
