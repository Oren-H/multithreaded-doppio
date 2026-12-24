-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLeche.Kernel.TypeChecker
public import ConLeche.Verify.Shift
public import ConLeche.Verify.PropRead
public import ConLeche.Verify.EnvWF
public import ConLeche.Verify.InstLevels
public import ConLeche.Verify.InferLeaves
public import ConLeche.Verify.Leaves
public import ConLeche.Verify.Knot
public import ConLeche.Verify.KnotInduct
public import ConLeche.Verify.InferLemmas
public import ConLeche.Verify.Abstract
public import ConLeche.Verify.InstSpine
public import ConLeche.Verify.IotaReduct
public import ConLeche.Verify.StrLitExpr
public import ConLeche.Verify.Deep

@[expose] public section

namespace ConLecheX86.Names

open ConLeche ConLeche.Expr

/-- Every free variable gets the number `ρ` says, also inside the types of variables. -/
def ren (ρ : Nat → Nat) : Expr → Expr
  | .bvar i => .bvar i
  | .fvar idx ty => .fvar (ρ idx) (ren ρ ty)
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app (ren ρ f) (ren ρ a)
  | .lam ty body => .lam (ren ρ ty) (ren ρ body)
  | .forallE ty body => .forallE (ren ρ ty) (ren ρ body)
  | .letE ty val body => .letE (ren ρ ty) (ren ρ val) (ren ρ body)
  | .lit l => .lit l
  | .proj s i e => .proj s i (ren ρ e)

theorem ren_fvar (ρ : Nat → Nat) (idx : Nat) (ty : Expr) :
    ren ρ (.fvar idx ty) = .fvar (ρ idx) (ren ρ ty) := rfl

theorem ren_app (ρ : Nat → Nat) (f a : Expr) :
    ren ρ (.app f a) = .app (ren ρ f) (ren ρ a) := rfl

/-- The renaming at a pair of depths. -/
structure Good (ρ : Nat → Nat) (d dr : Nat) : Prop where
  inj : ∀ {i j : Nat}, ρ i = ρ j → i = j
  low : ∀ {i : Nat}, i < d → ρ i < dr
  top : ∀ k : Nat, ρ (d + k) = dr + k

theorem Good.at {ρ : Nat → Nat} {d dr : Nat} (h : Good ρ d dr) : ρ d = dr := h.top 0

theorem Good.succ {ρ : Nat → Nat} {d dr : Nat} (h : Good ρ d dr) : Good ρ (d + 1) (dr + 1) where
  inj := h.inj
  low {i} hi := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact Nat.lt_succ_of_lt (h.low hi)
    · rw [h.at]; exact Nat.lt_succ_self dr
  top k := by
    have := h.top (k + 1)
    rw [show d + 1 + k = d + (k + 1) from by omega, this]; omega

/-! ## The renaming and the operations on terms -/

/-- The freshly opened variable of the one run goes to that of the other. -/
theorem ren_fvar_ge {ρ : Nat → Nat} {d dr : Nat} (h : Good ρ d dr) (ty : Expr) :
    ren ρ (.fvar d ty) = .fvar dr (ren ρ ty) := by rw [ren_fvar, h.at]

theorem ren_congr {ρ ρ' : Nat → Nat} :
    ∀ {e : Expr}, (∀ l ∈ e.fvarLeaves, ρ l.1 = ρ' l.1) → ren ρ e = ren ρ' e := by
  intro e
  induction e with
  | fvar idx ty ih =>
    intro h
    simp only [fvarLeaves, List.mem_cons] at h
    simp only [ren, Expr.fvar.injEq]
    exact ⟨h (idx, ty) (Or.inl rfl), ih fun l hl => h l (Or.inr hl)⟩
  | app f a ihf iha =>
    intro h
    simp only [fvarLeaves, List.mem_append] at h
    simp only [ren, ihf fun l hl => h l (Or.inl hl), iha fun l hl => h l (Or.inr hl)]
  | lam f a ihf iha | forallE f a ihf iha =>
    intro h
    simp only [fvarLeaves, List.mem_append] at h
    simp only [ren, ihf fun l hl => h l (Or.inl hl), iha fun l hl => h l (Or.inr hl)]
  | letE t v b iht ihv ihb =>
    intro h
    simp only [fvarLeaves, List.mem_append] at h
    simp only [ren, iht fun l hl => h l (Or.inl (Or.inl hl)),
      ihv fun l hl => h l (Or.inl (Or.inr hl)), ihb fun l hl => h l (Or.inr hl)]
  | proj s i e ih =>
    intro h
    simp only [fvarLeaves] at h
    simp only [ren, ih h]
  | _ => intro _; rfl

theorem hasFvar_ren {ρ : Nat → Nat} : ∀ {e : Expr}, (ren ρ e).hasFvar = e.hasFvar := by
  intro e
  induction e <;> simp_all [Expr.hasFvar, ren]

/-- A term without free variables is untouched. -/
theorem ren_eq_self_of_not_hasFvar {ρ : Nat → Nat} :
    ∀ {e : Expr}, e.hasFvar = false → ren ρ e = e := by
  intro e
  induction e <;> simp_all [hasFvar, ren]

theorem ren_instantiate1_gen {ρ : Nat → Nat} {v : Expr} :
    ∀ (e : Expr) (k : Nat),
      ren ρ (e.instantiate1 v k) = (ren ρ e).instantiate1 (ren ρ v) k := by
  intro e
  induction e with
  | bvar i =>
    intro k
    simp only [instantiate1, ren]
    split
    · rfl
    · split <;> simp [ren]
  | _ => intro k; simp_all [instantiate1, ren]

/-- Opening a binder at the two depths. -/
theorem ren_instantiate1 {ρ : Nat → Nat} {d dr : Nat} (h : Good ρ d dr) {ty : Expr}
    (e : Expr) (k : Nat) :
    ren ρ (e.instantiate1 (.fvar d ty) k) =
      (ren ρ e).instantiate1 (.fvar dr (ren ρ ty)) k := by
  rw [ren_instantiate1_gen, ren_fvar_ge h]

theorem ren_abstract1 {ρ : Nat → Nat} {d dr : Nat} (h : Good ρ d dr) :
    ∀ (e : Expr) (k : Nat), ren ρ (e.abstract1 d k) = (ren ρ e).abstract1 dr k := by
  intro e
  induction e with
  | fvar idx ty' ih =>
    intro k
    by_cases hi : idx = d
    · subst hi
      simp [abstract1, ren, h.at]
    · have hi1 : ¬ (ρ idx = dr) := fun hh => hi (h.inj (hh.trans h.at.symm))
      simp [abstract1, ren, hi, hi1]
  | _ => intro k; simp_all [abstract1, ren]

theorem ren_instantiateList {ρ : Nat → Nat} :
    ∀ (vs : List Expr) (e : Expr) (d : Nat),
      ren ρ (e.instantiateList vs d) = (ren ρ e).instantiateList (vs.map (ren ρ)) d
  | [], e, d => by simp [instantiateList_nil]
  | v :: vs, e, d => by
    rw [instantiateList_cons, ren_instantiate1_gen, ren_instantiateList vs,
      List.map_cons, instantiateList_cons]

theorem getAppFn_ren {ρ : Nat → Nat} :
    ∀ (e : Expr), (ren ρ e).getAppFn = ren ρ e.getAppFn := by
  intro e
  induction e <;> simp_all [ren, getAppFn]

theorem getAppArgs_ren {ρ : Nat → Nat} :
    ∀ (e : Expr), (ren ρ e).getAppArgs = e.getAppArgs.map (ren ρ) := by
  intro e
  induction e <;> simp_all [ren, getAppArgs]

theorem ren_mkAppN {ρ : Nat → Nat} :
    ∀ (as : List Expr) (f : Expr),
      ren ρ (Expr.mkAppN f as) = Expr.mkAppN (ren ρ f) (as.map (ren ρ)) := by
  intro as
  induction as with
  | nil => intro f; rfl
  | cons a as ih => intro f; simp [mkAppN, ih, ren]

theorem looseBVarsBounded_ren {ρ : Nat → Nat} :
    ∀ (e : Expr) (k : Nat), (ren ρ e).looseBVarsBounded k = e.looseBVarsBounded k := by
  intro e
  induction e <;> intro k <;> simp_all [ren, looseBVarsBounded]

/-! ### One to one on terms -/

theorem ren_injective {ρ : Nat → Nat} (hi : ∀ {i j : Nat}, ρ i = ρ j → i = j) :
    ∀ {a b : Expr}, ren ρ a = ren ρ b → a = b := by
  intro a
  induction a with
  | bvar i => intro b h; cases b <;> simp_all [ren]
  | sort u => intro b h; cases b <;> simp_all [ren]
  | const n us => intro b h; cases b <;> simp_all [ren]
  | lit l => intro b h; cases b <;> simp_all [ren]
  | fvar idx ty ih =>
    intro b h
    cases b <;> simp only [ren, reduceCtorEq, Expr.fvar.injEq] at h
    rw [hi h.1, ih h.2]
  | app f a ihf iha =>
    intro b h
    cases b <;> simp only [ren, reduceCtorEq, Expr.app.injEq] at h
    rw [ihf h.1, iha h.2]
  | lam f a ihf iha =>
    intro b h
    cases b <;> simp only [ren, reduceCtorEq, Expr.lam.injEq] at h
    rw [ihf h.1, iha h.2]
  | forallE f a ihf iha =>
    intro b h
    cases b <;> simp only [ren, reduceCtorEq, Expr.forallE.injEq] at h
    rw [ihf h.1, iha h.2]
  | letE t v b iht ihv ihb =>
    intro b h
    cases b <;> simp only [ren, reduceCtorEq, Expr.letE.injEq] at h
    rw [iht h.1, ihv h.2.1, ihb h.2.2]
  | proj s i e ih =>
    intro b h
    cases b <;> simp only [ren, reduceCtorEq, Expr.proj.injEq] at h
    rw [h.1, h.2.1, ih h.2.2]

theorem ren_beq {ρ : Nat → Nat} {d dr : Nat} (hg : Good ρ d dr) (a b : Expr) :
    (ren ρ a == ren ρ b) = (a == b) := by
  cases hab : a == b with
  | true =>
    have heq : a = b := eq_of_beq hab
    subst heq
    exact beq_self_eq_true _
  | false =>
    have hne : a ≠ b := by intro h; subst h; simp at hab
    have hne' : ren ρ a ≠ ren ρ b := fun h => hne (ren_injective hg.inj h)
    simp [hne']

theorem num_beq {ρ : Nat → Nat} {d dr : Nat} (hg : Good ρ d dr) (i j : Nat) :
    (ρ i == ρ j) = (i == j) := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [beq_iff_eq, beq_iff_eq]
  exact ⟨hg.inj, fun h => by rw [h]⟩

/-- What the renaming does to one recorded leaf. -/
def renLeaf (ρ : Nat → Nat) (l : Nat × Expr) : Nat × Expr := (ρ l.1, ren ρ l.2)

theorem fvarLeaves_ren {ρ : Nat → Nat} :
    ∀ (e : Expr), (ren ρ e).fvarLeaves = e.fvarLeaves.map (renLeaf ρ) := by
  intro e
  induction e <;> simp_all [ren, fvarLeaves, renLeaf]

theorem fvarLeaves_all_contains_ren {ρ : Nat → Nat} {d dr : Nat} (hg : Good ρ d dr)
    (a b : Expr) :
    ((ren ρ a).fvarLeaves.all (fun l => (ren ρ b).fvarLeaves.contains l)) =
      (a.fvarLeaves.all (fun l => b.fvarLeaves.contains l)) := by
  rw [fvarLeaves_ren, fvarLeaves_ren, List.all_map]
  congr 1
  funext l
  simp only [Function.comp_apply]
  induction b.fvarLeaves with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map, List.contains_cons, ih]
    congr 1
    cases hlx : l == x with
    | true => rw [eq_of_beq hlx]; exact beq_self_eq_true _
    | false =>
      have hne : ¬ renLeaf ρ l = renLeaf ρ x := fun h => by
        have h1 := hg.inj (congrArg Prod.fst h)
        have h2 := ren_injective hg.inj (congrArg Prod.snd h)
        have : l = x := Prod.ext h1 h2
        subst this
        simp at hlx
      simp [hne]

/-! ## Scoped on both sides -/

/-- `e` is well scoped at `d`, and `ren ρ e` at `dr`. -/
def Sc (ρ : Nat → Nat) (d dr : Nat) (e : Expr) : Prop := WScoped d e ∧ WScoped dr (ren ρ e)

section Sc
variable {ρ : Nat → Nat} {d dr : Nat}

theorem sc_app {f a : Expr} : Sc ρ d dr (.app f a) ↔ Sc ρ d dr f ∧ Sc ρ d dr a := by
  simp only [Sc, ren, WScoped]; exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
    fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

theorem sc_lam {f a : Expr} : Sc ρ d dr (.lam f a) ↔ Sc ρ d dr f ∧ Sc ρ d dr a := by
  simp only [Sc, ren, WScoped]; exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
    fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

theorem sc_forallE {f a : Expr} : Sc ρ d dr (.forallE f a) ↔ Sc ρ d dr f ∧ Sc ρ d dr a := by
  simp only [Sc, ren, WScoped]; exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
    fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

theorem sc_letE {t v b : Expr} :
    Sc ρ d dr (.letE t v b) ↔ Sc ρ d dr t ∧ Sc ρ d dr v ∧ Sc ρ d dr b := by
  simp only [Sc, ren, WScoped]
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2.1, h.2.2.1⟩, h.1.2.2, h.2.2.2⟩,
    fun h => ⟨⟨h.1.1, h.2.1.1, h.2.2.1⟩, h.1.2, h.2.1.2, h.2.2.2⟩⟩

theorem sc_proj {s : Name} {i : Nat} {e : Expr} : Sc ρ d dr (.proj s i e) ↔ Sc ρ d dr e := by
  simp only [Sc, ren, WScoped]

theorem sc_fvar {i : Nat} {ty : Expr} :
    Sc ρ d dr (.fvar i ty) ↔ (i < d ∧ ρ i < dr) ∧ Sc ρ i (ρ i) ty := by
  simp only [Sc, ren, WScoped]; exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
    fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

theorem Sc.of_not_hasFvar {e : Expr} (h : e.hasFvar = false) : Sc ρ d dr e :=
  ⟨WScoped.of_not_hasFvar h, by rw [ren_eq_self_of_not_hasFvar h]; exact WScoped.of_not_hasFvar h⟩

theorem Sc.succ {e : Expr} (h : Sc ρ d dr e) : Sc ρ (d + 1) (dr + 1) e :=
  ⟨h.1.mono (Nat.le_succ d), h.2.mono (Nat.le_succ dr)⟩

/-- The freshly opened variable is in scope one level further in. -/
theorem Sc.fresh (hg : Good ρ d dr) {ty : Expr} (h : Sc ρ d dr ty) :
    Sc ρ (d + 1) (dr + 1) (.fvar d ty) := by
  refine sc_fvar.2 ⟨⟨Nat.lt_succ_self d, ?_⟩, ?_⟩ <;> rw [hg.at]
  · exact Nat.lt_succ_self dr
  · exact h

theorem Sc.instantiate1 (hg : Good ρ d dr) {ty e : Expr} (hty : Sc ρ d dr ty) (k : Nat)
    (h : Sc ρ d dr e) : Sc ρ (d + 1) (dr + 1) (e.instantiate1 (.fvar d ty) k) :=
  ⟨WScoped.instantiate1 hty.1 k h.1, by
    rw [ren_instantiate1 hg]; exact WScoped.instantiate1 hty.2 k h.2⟩

theorem Sc.instantiate1_gen {v e : Expr} (hv : Sc ρ d dr v) (k : Nat) (h : Sc ρ d dr e) :
    Sc ρ d dr (e.instantiate1 v k) :=
  ⟨WScoped.instantiate1_gen hv.1 k h.1, by
    rw [ren_instantiate1_gen]; exact WScoped.instantiate1_gen hv.2 k h.2⟩

/-- Every member of a list is scoped on both sides. -/
theorem sc_right {l : List Expr} (h : ∀ x ∈ l, Sc ρ d dr x) :
    ∀ x ∈ l.map (ren ρ), WScoped dr x := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact (h y hy).2

theorem Sc.instantiateList {vs : List Expr} (hv : ∀ v ∈ vs, Sc ρ d dr v) {e : Expr} (k : Nat)
    (h : Sc ρ d dr e) : Sc ρ d dr (e.instantiateList vs k) :=
  ⟨WScoped.instantiateList (fun v hv' => (hv v hv').1) k h.1, by
    rw [ren_instantiateList]; exact WScoped.instantiateList (sc_right hv) k h.2⟩

theorem Sc.mkAppN {f : Expr} {as : List Expr} (hf : Sc ρ d dr f) (has : ∀ x ∈ as, Sc ρ d dr x) :
    Sc ρ d dr (Expr.mkAppN f as) :=
  ⟨Expr.WScoped.mkAppN hf.1 (fun x hx => (has x hx).1), by
    rw [ren_mkAppN]; exact Expr.WScoped.mkAppN hf.2 (sc_right has)⟩

theorem Sc.getAppArgs {e : Expr} (h : Sc ρ d dr e) : ∀ x ∈ e.getAppArgs, Sc ρ d dr x :=
  fun x hx => ⟨h.1.getAppArgs x hx, h.2.getAppArgs _ (by
    rw [getAppArgs_ren]; exact List.mem_map_of_mem hx)⟩

theorem Sc.getAppFn {e : Expr} (h : Sc ρ d dr e) : Sc ρ d dr e.getAppFn :=
  ⟨h.1.getAppFn, by rw [← getAppFn_ren]; exact h.2.getAppFn⟩

theorem sc_getD {l : List Expr} (h : ∀ x ∈ l, Sc ρ d dr x) (n : Nat) :
    Sc ρ d dr (l.getD n (.bvar 0)) := by
  by_cases hn : n < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
    exact h _ (List.getElem_mem hn)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    exact Sc.of_not_hasFvar rfl

/-- con-leche's own question, `wscopedB`, answers yes on both sides. -/
theorem Sc.wscopedB_ren {e : Expr} (h : Sc ρ d dr e) :
    (ren ρ e).wscopedB dr = e.wscopedB d := by
  rw [h.1.to_wscopedB, h.2.to_wscopedB]

end Sc

theorem numArgs_ren {ρ : Nat → Nat} :
    ∀ (e : Expr), (ren ρ e).numArgs = e.numArgs := by
  intro e
  induction e <;> simp_all [ren, numArgs]

/-- `getD` through a mapped list, the default mapped too. -/
theorem listGetD_map_ren {ρ : Nat → Nat} (l : List Expr) (i : Nat) (d : Expr) :
    (l.map (ren ρ)).getD i (ren ρ d) = ren ρ (l.getD i d) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map]

theorem ren_getAppFn_not_const {ρ : Nat → Nat} {e : Expr}
    (h : ∀ c us, e.getAppFn ≠ .const c us) :
    ∀ c us, (ren ρ e).getAppFn ≠ .const c us := by
  intro c us hc
  rw [getAppFn_ren] at hc
  cases hf : e.getAppFn <;> rw [hf] at hc <;> simp only [ren, reduceCtorEq] at hc
  case const c' us' => exact h c' us' hf

theorem unwrapIdDefs_ren (find? : Name → Option ConstantInfo) {ρ : Nat → Nat} :
    ∀ (k : Nat) (e : Expr),
      unwrapIdDefs find? k (ren ρ e) = ren ρ (unwrapIdDefs find? k e) := by
  intro k
  induction k with
  | zero => intro e; rfl
  | succ k ih =>
    intro e
    by_cases hc : ∃ c us, e.getAppFn = .const c us
    · obtain ⟨c, us, hh⟩ := hc
      have hfn : (ren ρ e).getAppFn = .const c us := by
        rw [getAppFn_ren, hh]; rfl
      simp only [unwrapIdDefs, hfn, hh, getAppArgs_ren, List.length_map]
      cases find? c with
      | none => rfl
      | some ci =>
        cases ci <;> try rfl
        case defnInfo cv v hint =>
          dsimp only
          cases lamProj? 0 v with
          | none => rfl
          | some kj =>
            dsimp only
            split
            · rw [listGetD_map_ren, ih]
            · rfl
    · have hn : ∀ c us, e.getAppFn ≠ .const c us := fun c us h => hc ⟨c, us, h⟩
      rw [unwrapIdDefs_succ_of_not_const find? hn,
        unwrapIdDefs_succ_of_not_const find? (ren_getAppFn_not_const hn)]

theorem peelPisW_ren (find? : Name → Option ConstantInfo) {ρ : Nat → Nat} :
    ∀ (n : Nat) (e : Expr),
      peelPisW find? n (ren ρ e) = (peelPisW find? n e).map (ren ρ) := by
  intro n
  induction n with
  | zero => intro e; simp [peelPisW, unwrapIdDefs_ren]
  | succ n ih =>
    intro e
    rw [peelPisW_succ_eq, peelPisW_succ_eq, unwrapIdDefs_ren]
    cases unwrapIdDefs find? 4 e with
    | forallE ty b => simp only [ren, ih]
    | _ => rfl

theorem residualPW_map_ren {ρ : Nat → Nat} (o : Option Expr) :
    residualPW (o.map (ren ρ)) = residualPW o := by
  match o with
  | none => rfl
  | some e =>
    cases e <;> try rfl

theorem binderDom_ren {ρ : Nat → Nat} :
    ∀ (k : Nat) (e : Expr), (ren ρ e).binderDom k = (e.binderDom k).map (ren ρ) := by
  intro k e
  induction e generalizing k <;> cases k <;> simp_all [ren, binderDom]

theorem headTypePW_ren (find? : Name → Option ConstantInfo) {ρ : Nat → Nat}
    (root : Expr) (d : Nat) (h : Expr) (n : Nat) :
    headTypePW find? (ren ρ root) d (ren ρ h) n =
      headTypePW find? root d h n := by
  cases h <;> try rfl
  case fvar =>
    simp only [ren]
    simp only [headTypePW, peelPisW_ren, residualPW_map_ren]
  case bvar i =>
    simp only [ren, headTypePW, binderDom_ren]
    split <;> try rfl
    cases root.binderDom (d - 1 - i) <;>
      simp [peelPisW_ren, residualPW_map_ren]

theorem typeSortPWGo_ren (find? : Name → Option ConstantInfo) {ρ : Nat → Nat}
    (root : Expr) :
    ∀ (R : Expr) (d : Nat),
      typeSortPWGo find? (ren ρ root) (ren ρ R) d =
        typeSortPWGo find? root R d := by
  intro R
  induction R with
  | forallE ty b _ ihb => intro d; simp only [ren, typeSortPWGo, ihb]
  | sort u => intro d; rfl
  | fvar idx ty =>
    intro d
    have h := headTypePW_ren find? (ρ := ρ) root d (.fvar idx ty) 0
    exact h
  | bvar i => intro d; exact headTypePW_ren find? root d (.bvar i) 0
  | const n us => intro d; exact headTypePW_ren find? root d (.const n us) 0
  | lam ty b => intro d; exact headTypePW_ren find? root d (.lam ty b) 0
  | letE ty v b => intro d; exact headTypePW_ren find? root d (.letE ty v b) 0
  | lit l => intro d; exact headTypePW_ren find? root d (.lit l) 0
  | proj sn i e => intro d; exact headTypePW_ren find? root d (.proj sn i e) 0
  | app f a =>
    intro d
    show headTypePW find? (ren ρ root) d (ren ρ (.app f a)).getAppFn
        (ren ρ (.app f a)).numArgs =
      headTypePW find? root d (Expr.app f a).getAppFn (Expr.app f a).numArgs
    rw [numArgs_ren, getAppFn_ren, headTypePW_ren]

theorem typeSortPW_ren (find? : Name → Option ConstantInfo) {ρ : Nat → Nat}
    (T : Expr) :
    typeSortPW find? (ren ρ T) = typeSortPW find? T :=
  typeSortPWGo_ren find? T T 0

theorem headProofPW_ren (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) {ρ : Nat → Nat}
    (h : Expr) :
    headProofPW find? findTable? (ren ρ h) = headProofPW find? findTable? h := by
  cases h <;> try rfl
  case fvar =>
    simp only [ren]
    simp only [headProofPW, typeSortPW_ren]

theorem proofPW_ren (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) {ρ : Nat → Nat} :
    ∀ (a : Expr), proofPW find? findTable? (ren ρ a) = proofPW find? findTable? a := by
  intro a
  induction a with
  | lam ty b _ ihb => simp only [ren, proofPW, ihb]
  | letE ty v b _ _ ihb => simp only [ren, proofPW, ihb]
  | app f x ihf _ => simp only [ren, proofPW, ihf]
  | fvar idx ty =>
    have h := headProofPW_ren find? findTable? (ρ := ρ) (.fvar idx ty)
    exact h
  | _ => rfl

theorem notProofFast_ren (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) {ρ : Nat → Nat}
    (a : Expr) :
    notProofFast find? findTable? (ren ρ a) = notProofFast find? findTable? a := by
  simp only [notProofFast, proofPW_ren]

theorem isProofFast_ren (find? : Name → Option ConstantInfo)
    (findTable? : Name → Option ProjTable) {ρ : Nat → Nat}
    (a : Expr) :
    isProofFast find? findTable? (ren ρ a) = isProofFast find? findTable? a := by
  simp only [isProofFast, proofPW_ren]

/-! ## Spines at closed terms -/

theorem ren_instSpine {ρ : Nat → Nat} :
    ∀ (args : List Expr) (t : Nat) (e : Expr),
      ren ρ (Expr.instSpine args t e) = Expr.instSpine (args.map (ren ρ)) t (ren ρ e)
  | [], _, _ => rfl
  | a :: as, t, e => by
    show ren ρ (Expr.instSpine as (t - 1) (e.instantiate1 a t)) = _
    rw [ren_instSpine as (t - 1) _, ren_instantiate1_gen]
    rfl

theorem recFireComparands_snd_ren {cnP : Nat} {ρ : Nat → Nat} (rl : RecRule)
    (lps : List Name) (us : List Level) (cvjLps : List Name)
    (args : List Expr) (mI : Nat)
    (hpins : ∀ lvls pins, rl.fire = .nested lvls pins → ∀ pin ∈ pins, pin.hasFvar = false) :
    (recFireComparands rl cnP lps us cvjLps (args.map (ren ρ)) mI).2 =
      ((recFireComparands rl cnP lps us cvjLps args mI).2).map (ren ρ) := by
  cases hf : rl.fire with
  | nested lvls pins =>
    simp only [recFireComparands, hf, List.map_map]
    refine List.map_congr_left ?_
    intro pin hpin
    show Expr.instSpine ((args.map (ren ρ)).take mI) (mI - 1)
        (pin.instantiateLevelParams lps us) =
      ren ρ (Expr.instSpine (args.take mI) (mI - 1) (pin.instantiateLevelParams lps us))
    rw [ren_instSpine, List.map_take,
      ren_eq_self_of_not_hasFvar (by
        rw [hasFvar_instantiateLevelParams]
        exact hpins lvls pins hf pin hpin)]
  | plain => simp only [recFireComparands, hf, List.map_take]
  | levels lvls => simp only [recFireComparands, hf, List.map_take]

theorem recFireComparands_snd_Sc {cnP : Nat} {ρ : Nat → Nat} {d dr : Nat} (rl : RecRule)
    (lps : List Name) (us : List Level) (cvjLps : List Name)
    (args : List Expr) (mI : Nat) (hargs : ∀ a ∈ args, Sc ρ d dr a)
    (hpins : ∀ lvls pins, rl.fire = .nested lvls pins → ∀ pin ∈ pins, pin.hasFvar = false) :
    ∀ x ∈ (recFireComparands rl cnP lps us cvjLps args mI).2, Sc ρ d dr x := by
  intro x hx
  refine ⟨recFireComparands_snd_WScoped rl lps us cvjLps args mI
    (fun a ha => (hargs a ha).1) hpins x hx, ?_⟩
  refine recFireComparands_snd_WScoped (cnP := cnP) rl lps us cvjLps (args.map (ren ρ)) mI
    (sc_right hargs) hpins _ ?_
  rw [recFireComparands_snd_ren rl lps us cvjLps args mI hpins]
  exact List.mem_map_of_mem hx

theorem unitFieldTele_ren {ρ : Nat → Nat} {cty : Expr} (hc : cty.hasFvar = false)
    (n : Nat) (args : List Expr) :
    unitFieldTele cty n (args.map (ren ρ)) = (unitFieldTele cty n args).map (ren ρ) := by
  rw [unitFieldTele_eq, unitFieldTele_eq]
  cases hb : Expr.peelPis n cty with
  | none => rfl
  | some body =>
    simp only [Option.map_some, List.length_map, ren_instSpine,
      ren_eq_self_of_not_hasFvar (hasFvar_peelPis hc hb)]

theorem typeAt_ren {env : Env} (henv : EnvWF env) {T : Name}
    {i : Nat} {entry : ProjEntry} (hf : env.findProj? T i = some entry)
    (us : List Level) {ρ : Nat → Nat} {targs : List Expr}
    (hlen : targs.length = entry.numParams) (pe : Expr) :
    ren ρ (entry.typeAt us targs pe) = entry.typeAt us (targs.map (ren ρ)) (ren ρ pe) := by
  rw [ProjEntry.typeAt_eq_instSpine entry us hlen pe,
    ProjEntry.typeAt_eq_instSpine entry us (by simp [hlen]) _,
    ren_instSpine, List.map_append,
    ren_eq_self_of_not_hasFvar (projEntry_body_hasFvar henv hf us)]
  rfl

theorem strLitOfList_ren (s : String) (ρ : Nat → Nat) :
    ren ρ (strLitOfList s) = strLitOfList s :=
  ren_eq_self_of_not_hasFvar (strLitOfList_hasFvar s)

end ConLecheX86.Names
