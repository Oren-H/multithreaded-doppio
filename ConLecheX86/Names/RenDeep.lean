-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.Names.Ren

@[expose] public section

namespace ConLecheX86.Names

set_option linter.unusedSimpArgs false

open ConLeche ConLeche.Expr Lean.Order

variable {mode : CheckMode} {eager : Bool}

/-! ## `Except` bind relators -/

/-- Relate two `CheckM` binds: scrutinees related by a value map,
continuations pointwise by a result map. -/
private theorem bind_rel {α α' β β' : Type} {x : CheckM α} {x' : CheckM α'}
    {g : α → CheckM β} {g' : α' → CheckM β'} (σx : α → α') (σ : β → β')
    (hx : x' = x.map σx)
    (hg : ∀ a, x = .ok a → g' (σx a) = (g a).map σ) :
    x' >>= g' = (x >>= g).map σ := by
  subst hx
  cases x with
  | error err => rfl
  | ok a => exact hg a rfl

/-- `bind_rel` with an unchanged scrutinee. -/
private theorem bind_rel_eq {α β β' : Type} {x x' : CheckM α}
    {g : α → CheckM β} {g' : α → CheckM β'} (σ : β → β')
    (hx : x' = x)
    (hg : ∀ a, x = .ok a → g' a = (g a).map σ) :
    x' >>= g' = (x >>= g).map σ := by
  subst hx
  cases x' with
  | error err => rfl
  | ok a => exact hg a rfl

/-- Relate two `CheckM` binds with equal results (the `Bool`-valued
claims): scrutinees related by a value map, continuations equal. -/
private theorem bind_congr {α α' β : Type} {x : CheckM α} {x' : CheckM α'}
    {g : α → CheckM β} {g' : α' → CheckM β} (σx : α → α')
    (hx : x' = x.map σx)
    (hg : ∀ a, x = .ok a → g' (σx a) = g a) :
    x' >>= g' = x >>= g := by
  subst hx
  cases x with
  | error err => rfl
  | ok a => exact hg a rfl

/-- `bind_congr` with an unchanged scrutinee. -/
private theorem bind_congr_eq {α β : Type} {x x' : CheckM α}
    {g g' : α → CheckM β}
    (hx : x' = x)
    (hg : ∀ a, x = .ok a → g' a = g a) :
    x' >>= g' = x >>= g := by
  subst hx
  cases x' with
  | error err => rfl
  | ok a => exact hg a rfl

@[local simp]
private theorem map_ok {α β : Type} (σ : α → β) (a : α) :
    (Except.ok a : CheckM α).map σ = .ok (σ a) := rfl

/-- Congruence for `if` with a common condition. -/
private theorem ite_congr' {α : Sort _} {c : Prop} [Decidable c]
    {x y x' y' : α} (hx : c → x' = x) (hy : ¬ c → y' = y) :
    (if c then x' else y') = (if c then x else y) := by
  split
  next h => exact hx h
  next h => exact hy h

/-- Congruence for `if` with a common condition, under a result map. -/
private theorem ite_rel {β β' : Type} {c : Prop} [Decidable c]
    {x' y' : CheckM β'} {x y : CheckM β} (σ : β → β')
    (hx : c → x' = x.map σ) (hy : ¬ c → y' = y.map σ) :
    (if c then x' else y') = (if c then x else y).map σ := by
  split
  next h => exact hx h
  next h => exact hy h

/-! ## Small renaming facts about the checker's syntactic helpers -/

/-- `getD` with the (unchanged by the renaming) `bvar 0` default commutes with
mapping the renaming. -/
private theorem getD_map_ren (ρ : Nat → Nat) :
    ∀ (l : List Expr) (n : Nat),
      (l.map (ren ρ)).getD n (.bvar 0) =
        ren ρ (l.getD n (.bvar 0)) := by
  intro l
  induction l with
  | nil => intro n; rfl
  | cons x xs ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n => simpa [List.getD] using ih n

/-- `isCtorApp` only reads head constants, which renaming preserves. -/
private theorem isCtorApp_ren {env : Env} (ρ : Nat → Nat) (e : Expr) :
    isCtorApp env (ren ρ e) = isCtorApp env e := by
  unfold isCtorApp
  rw [getAppFn_ren]
  generalize e.getAppFn = f
  cases f <;> try rfl

/-- `isNatSuccApp` only reads the head constant, which renaming preserves. -/
private theorem isNatSuccApp_ren (ρ : Nat → Nat) (e : Expr) :
    (ren ρ e).isNatSuccApp = e.isNatSuccApp := by
  cases e with
  | app f a =>
    rw [ren_app]
    cases f with
    | const n us => cases us <;> rfl
    | fvar => rw [ren_fvar]; rfl
    | _ => rfl
  | fvar => rw [ren_fvar]; rfl
  | _ => rfl

/-- `rawNatLit?` only reads literal and constant heads, which renaming
preserves. -/
private theorem rawNatLit?_ren (ρ : Nat → Nat) (e : Expr) :
    rawNatLit? (ren ρ e) = rawNatLit? e := by
  cases e <;> try rfl

private theorem rawByteLit?_ren (ρ : Nat → Nat) (e : Expr) :
    rawByteLit? (ren ρ e) = rawByteLit? e := by
  cases e <;> try rfl

private theorem isLit_ren {ρ : Nat → Nat} {e : Expr} :
    (ren ρ e).isLit = e.isLit := by
  cases e <;> first | rfl | (rw [ren_fvar]; done) | (rw [ren_fvar]; rfl)

/-- The constructor form of a literal is closed, hence unchanged. -/
private theorem ren_natLitToConstructor (ρ : Nat → Nat) (n : Nat) :
    ren ρ (natLitToConstructor n) = natLitToConstructor n := by
  cases n <;> rfl

/-- The literal-major conversion commutes with the renaming. -/
private theorem litToCtorIfNat_ren {env : Env} (ρ : Nat → Nat) (e : Expr) :
    litToCtorIfNat env (ren ρ e) = ren ρ (litToCtorIfNat env e) := by
  match e with
  | .lit (.natVal n) =>
    show litToCtorIfNat env (.lit (.natVal n)) = _
    rw [litToCtorIfNat]
    split
    · rw [ren_natLitToConstructor]
    · rfl
  | .lit (.strVal _) | .lit (.byteArrayVal _) => rfl
  | .bvar _ | .sort _ | .const _ _ | .app _ _
  | .lam _ _ | .forallE _ _ | .letE _ _ _ | .proj _ _ _ => rfl
  | .fvar idx ty => simp [litToCtorIfNat, ren_fvar]

theorem litToCtorIfNat_Sc {env : Env} {ρ : Nat → Nat} {d dr : Nat} {e : Expr}
    (hw : Sc ρ d dr e) : Sc ρ d dr (litToCtorIfNat env e) :=
  ⟨litToCtorIfNat_WScoped hw.1, by
    rw [← litToCtorIfNat_ren]; exact litToCtorIfNat_WScoped hw.2⟩

/-- Delta-unfolding commutes with the renaming (stored values are closed
by `EnvWF`). -/
private theorem unfoldDefinition_ren {env : Env} (henv : EnvWF env)
    (ρ : Nat → Nat) (e : Expr) :
    unfoldDefinition env (ren ρ e) =
      (unfoldDefinition env e).map (ren ρ) := by
  unfold unfoldDefinition
  rw [getAppFn_ren]
  cases hfn : e.getAppFn <;> try rfl
  case const n us =>
  simp only [ren]
  cases hf : env.find? n with
  | none => rfl
  | some ci =>
    cases ci <;> try rfl
    case defnInfo cv value hint =>
      dsimp only
      split
      · have hval : (value.instantiateLevelParams cv.levelParams
            us).hasFvar = false := by
          obtain ⟨-, -, -, -, hvalwf, -⟩ := henv.consts _ (Env.find?_mem hf)
          obtain ⟨hvc, -, -, -⟩ := hvalwf cv value hint rfl
          rw [hasFvar_instantiateLevelParams]
          exact hvc
        rw [getAppArgs_ren, Option.map_some]
        rw [show Expr.mkAppN
            (value.instantiateLevelParams cv.levelParams us)
            (e.getAppArgs.map (ren ρ)) =
          ren ρ (Expr.mkAppN
            (value.instantiateLevelParams cv.levelParams us)
            e.getAppArgs) from by
          rw [ren_mkAppN, ren_eq_self_of_not_hasFvar hval]]
      · rfl

theorem unfoldDefinition_Sc {env : Env} (henv : EnvWF env) {ρ : Nat → Nat} {d dr : Nat}
    {e e₂ : Expr} (h : unfoldDefinition env e = some e₂) (hw : Sc ρ d dr e) : Sc ρ d dr e₂ :=
  ⟨unfoldDefinition_WScoped henv h hw.1,
    unfoldDefinition_WScoped henv (by rw [unfoldDefinition_ren henv, h]; rfl) hw.2⟩

/-- `headHint` only reads a head constant's name, which renaming
preserves. -/
private theorem headHint_ren {env : Env} (ρ : Nat → Nat) (e : Expr) :
    headHint env (ren ρ e) = headHint env e := by
  unfold headHint
  rw [getAppFn_ren]
  generalize e.getAppFn = f
  cases f <;> try rfl

/-- The lazy-delta *decision* only reads the head constant and its
level count, which renaming preserves. -/
private theorem unfoldableHead_ren {env : Env} (ρ : Nat → Nat) (e : Expr) :
    unfoldableHead env (ren ρ e) = unfoldableHead env e := by
  unfold unfoldableHead
  rw [getAppFn_ren]
  generalize e.getAppFn = f
  cases f <;> try rfl

/-- The same-head test only reads app shapes and head constants, which
renaming preserves. -/
private theorem sameConstHeads_ren (ρ : Nat → Nat) (a b : Expr) :
    sameConstHeads (ren ρ a) (ren ρ b) = sameConstHeads a b := by
  cases a <;> cases b <;>
    try (first
      | rfl
      | (simp only [ren_fvar]; rfl))
  case app.app f₁ x₁ f₂ x₂ =>
    show sameConstHeads (.app (ren ρ f₁) (ren ρ x₁))
      (.app (ren ρ f₂) (ren ρ x₂)) = _
    unfold sameConstHeads
    dsimp only
    rw [getAppFn_ren, getAppFn_ren]
    generalize f₁.getAppFn = g₁
    generalize f₂.getAppFn = g₂
    cases g₁ <;> cases g₂ <;> (try simp only [ren_fvar]) <;> rfl

/-- Peeling a `∀`-telescope along arguments commutes with the renaming. -/
private theorem piResidual_ren {ρ : Nat → Nat} :
    ∀ (as : List Expr) (t : Expr),
      piResidual (ren ρ t) (as.map (ren ρ)) =
        (piResidual t as).map (ren ρ)
  | [], t => rfl
  | a :: as, t => by
    cases t <;> try rfl
    case forallE ty body =>
      show piResidual ((ren ρ body).instantiate1 (ren ρ a))
        (as.map (ren ρ)) = _
      rw [← ren_instantiate1_gen]
      exact piResidual_ren as _

theorem piResidual_Sc {ρ : Nat → Nat} {d dr : Nat} {as : List Expr} {ty res : Expr}
    (h : piResidual ty as = some res) (ht : Sc ρ d dr ty) (has : ∀ x ∈ as, Sc ρ d dr x) :
    Sc ρ d dr res :=
  ⟨piResidual_WScoped h ht.1 (fun x hx => (has x hx).1),
    piResidual_WScoped (by rw [piResidual_ren, h]; rfl) ht.2 (sc_right has)⟩

/-- A slot of shape depth → term (`whnf`, `infer`, `inferIO`) commutes
with the renaming. -/
def ExprRen (f : Nat → Expr → CheckM Expr) : Prop :=
  ∀ {ρ : Nat → Nat} {d dr : Nat}, Good ρ d dr → ∀ {e : Expr}, Sc ρ d dr e →
    f dr (ren ρ e) = (f d e).map (ren ρ)

/-- `whnfCore`'s slot (cheap flag first) commutes with the renaming. -/
def WhnfCoreRen (f : Bool → Nat → Expr → CheckM Expr) : Prop :=
  ∀ {c : Bool} {ρ : Nat → Nat} {d dr : Nat}, Good ρ d dr → ∀ {e : Expr}, Sc ρ d dr e →
    f c dr (ren ρ e) = (f c d e).map (ren ρ)

/-- A definitional-equality slot is invariant under the renaming. -/
def DefEqRen (f : Nat → Expr → Expr → CheckM Bool) : Prop :=
  ∀ {ρ : Nat → Nat} {d dr : Nat}, Good ρ d dr → ∀ {a b : Expr}, Sc ρ d dr a → Sc ρ d dr b →
    f dr (ren ρ a) (ren ρ b) = f d a b

/-- All entry-point bisimulation claims of a record, with its scoping. -/
structure RenClaims (r : CoreFns) : Prop extends CoreFns.Scoped r where
  whnfCore : WhnfCoreRen r.whnfCore
  whnf : ExprRen r.whnf
  infer : ExprRen r.infer
  defeq : DefEqRen r.defeq
  /-- the eager slot: the eager tower's `defeq` -/
  defeqE : DefEqRen r.defeqE
  inferIO : ExprRen r.inferIO

section ScClaims
variable {r : CoreFns} {ρ : Nat → Nat} {d dr : Nat} {e e' : Expr}

/-- The right run's result, from the left one's. -/
theorem right_ok {x x' : CheckM Expr} (h : x' = x.map (ren ρ)) (hx : x = .ok e') :
    x' = .ok (ren ρ e') := by rw [h, hx]; rfl

theorem RenClaims.scCore (ih : RenClaims r) (hpd : Good ρ d dr) {c : Bool}
    (h : r.whnfCore c d e = .ok e') (hw : Sc ρ d dr e) : Sc ρ d dr e' :=
  ⟨ih.wsCore h hw.1, ih.wsCore (right_ok (ih.whnfCore hpd hw) h) hw.2⟩

theorem RenClaims.scWhnf (ih : RenClaims r) (hpd : Good ρ d dr)
    (h : r.whnf d e = .ok e') (hw : Sc ρ d dr e) : Sc ρ d dr e' :=
  ⟨ih.wsWhnf h hw.1, ih.wsWhnf (right_ok (ih.whnf hpd hw) h) hw.2⟩

theorem RenClaims.scInfer (ih : RenClaims r) (hpd : Good ρ d dr)
    (h : r.infer d e = .ok e') (hw : Sc ρ d dr e) : Sc ρ d dr e' :=
  ⟨ih.wsInfer h hw.1, ih.wsInfer (right_ok (ih.infer hpd hw) h) hw.2⟩

theorem RenClaims.scIO (ih : RenClaims r) (hpd : Good ρ d dr)
    (h : r.inferIO d e = .ok e') (hw : Sc ρ d dr e) : Sc ρ d dr e' :=
  ⟨ih.wsIO h hw.1, ih.wsIO (right_ok (ih.inferIO hpd hw) h) hw.2⟩

end ScClaims

/-- An `eagerReduce _ _` application stays one under the renaming (its
head is a constant, which the renaming fixes). -/
theorem isEagerReduce_ren {ρ : Nat → Nat} {e : Expr} :
    (ren ρ e).isEagerReduce = e.isEagerReduce := by
  match e with
  | .app (.app f x) y =>
    cases f <;> first
      | rfl
      | (rfl)
  | .app (.fvar i t) y => rfl
  | .app (.bvar _) _ | .app (.sort _) _ | .app (.const _ _) _ | .app (.lam _ _) _
  | .app (.forallE _ _) _ | .app (.letE _ _ _) _ | .app (.lit _) _
  | .app (.proj _ _ _) _ => rfl
  | .fvar i t => rfl
  | .bvar _ | .sort _ | .const _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _
  | .lit _ | .proj _ _ _ => rfl

section Helpers

variable {env : Env} {r : CoreFns}

private theorem ensureSort_ren (_henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {e : Expr}
    (hw : Sc ρ d dr e) :
    ensureSort r env dr (ren ρ e) =
      ensureSort r env d e := by
  simp only [ensureSort]
  refine bind_congr _ (ih.whnf hpd hw) ?_
  intro w _
  cases w <;> try rfl

private theorem reduceNat_ren (_henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {e : Expr}
    (hw : Sc ρ d dr e) :
    reduceNat r env dr (ren ρ e) =
      (reduceNat r env d e).map
        (Option.map (ren ρ)) := by
  match e with
  | .bvar _ | .fvar _ _ | .sort _ | .lam _ _ | .forallE _ _
  | .letE _ _ _ | .lit _ | .proj _ _ _ | .const _ _ =>
    first
    | rfl
    | (simp only [ren_fvar]; rfl)
  | .app f a =>
    have hwfa : Sc ρ d dr f ∧ Sc ρ d dr a := by simpa only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] using hw
    match f with
    | .bvar _ | .fvar _ _ | .sort _ | .lam _ _ | .forallE _ _
    | .letE _ _ _ | .lit _ | .proj _ _ _ =>
      first
      | rfl
      | (simp only [ren_app, ren_fvar]; rfl)
    | .const c us =>
      match us with
      | _ :: _ => rfl
      | [] =>
        show reduceNat _ env dr (.app (.const c []) (ren ρ a)) = _
        simp only [reduceNat]
        refine ite_rel _ (fun _ => ?_) (fun _ => ?_)
        · refine bind_rel _ _ (ih.whnf hpd hwfa.2) ?_
          intro w _
          rw [rawNatLit?_ren]
          cases rawNatLit? w <;> rfl
        · refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
          refine bind_rel _ _ (ih.whnf hpd hwfa.2) ?_
          intro w _
          rw [rawByteLit?_ren]
          cases rawByteLit? w <;> try rfl
          cases byteLitStored env <;> rfl
    | .app g b =>
      have hwgb : Sc ρ d dr g ∧ Sc ρ d dr b := by
        simpa only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] using hwfa.1
      match g with
      | .bvar _ | .fvar _ _ | .sort _ | .lam _ _ | .forallE _ _
      | .letE _ _ _ | .lit _ | .proj _ _ _ | .app _ _ =>
        first
        | rfl
        | (simp only [ren_app, ren_fvar]; rfl)
      | .const c us =>
        match us with
        | _ :: _ => rfl
        | [] =>
          show reduceNat _ env dr
            (.app (.app (.const c []) (ren ρ b)) (ren ρ a)) = _
          simp only [reduceNat]
          refine ite_rel _ (fun _ => ?_) (fun _ => ?_)
          rotate_left
          · refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
            refine bind_rel _ _ (ih.whnf hpd hwgb.2) ?_
            intro w₁ _
            rw [rawByteLit?_ren]
            cases rawByteLit? w₁ with
            | none => rfl
            | some ba =>
              refine bind_rel _ _ (ih.whnf hpd hwfa.2) ?_
              intro w₂ _
              rw [rawNatLit?_ren]
              cases rawNatLit? w₂ <;> try rfl
              cases byteLitStored env <;> rfl
          ·
            refine bind_rel _ _ (ih.whnf hpd hwgb.2) ?_
            intro w₁ _
            rw [rawNatLit?_ren]
            cases rawNatLit? w₁ with
            | none => rfl
            | some n₁ =>
              refine bind_rel _ _ (ih.whnf hpd hwfa.2) ?_
              intro w₂ _
              rw [rawNatLit?_ren]
              cases rawNatLit? w₂ with
              | none => rfl
              | some n₂ =>
                dsimp only
                cases hres : natOpResult c n₁ n₂ with
                | none => rfl
                | some r =>
                  rcases natOpResult_shape hres with ⟨n', rfl⟩ | ⟨bn, rfl⟩ <;>
                    rfl

/-- `reduceNat_ren` under the defeq-side fvar guard: the pruned
branch is `pure none` on both sides. -/
private theorem reduceNatIf_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {e : Expr}
    (hw : Sc ρ d dr e) (g : Bool) :
    (if g then reduceNat r env dr (ren ρ e)
      else pure none) =
      (if g then reduceNat r env d e
        else (pure none : CheckM (Option Expr))).map
        (Option.map (ren ρ)) := by
  cases g
  · rfl
  · exact reduceNat_ren henv ih hpd hw

/-- A `some` result of the guarded fold always comes from `reduceNat`
itself (the pruned branch returns `none`). -/
private theorem reduceNatIf_some {g : Bool} {x : CheckM (Option Expr)}
    {a : Expr} (h : (if g then x else pure none) = .ok (some a)) :
    x = .ok (some a) := by
  cases g
  · exact absurd h (by simp [pure, Except.pure])
  · exact h

/-- Renaming keeps the head's kind. -/
private theorem ioNeutral_ren (ρ : Nat → Nat) (e : Expr) :
    (ren ρ e).ioNeutral = e.ioNeutral := by
  unfold Expr.ioNeutral
  rw [getAppFn_ren]
  cases e.getAppFn <;> try rfl

/-- Renaming keeps a ∀ a ∀. -/
private theorem isForallE_ren (ρ : Nat → Nat) (e : Expr) :
    (ren ρ e).isForallE = e.isForallE := by
  cases e <;> rfl

private theorem iotaCertsFull_ren (_henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) :
    ∀ {args : List Expr} {ty : Expr}, Sc ρ d dr ty →
      (∀ x ∈ args, Sc ρ d dr x) →
      iotaCertsFull r env dr (ren ρ ty)
          (args.map (ren ρ)) =
        iotaCertsFull r env d ty args := by
  intro args
  induction args with
  | nil => intro ty _ _; rfl
  | cons arg rest ihrest =>
    intro ty hwty hwargs
    have hwarg : Sc ρ d dr arg := hwargs arg (List.mem_cons_self ..)
    have hwrest : ∀ x ∈ rest, Sc ρ d dr x :=
      fun x hx => hwargs x (List.mem_cons_of_mem _ hx)
    match ty with
    | .forallE ty' body =>
      have hwty' : Sc ρ d dr ty' ∧ Sc ρ d dr body := by
        simpa only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] using hwty
      show (do
          let ta ← r.infer dr (ren ρ arg)
          if ← r.defeq dr ta (ren ρ ty') then
            iotaCertsFull r env dr
              ((ren ρ body).instantiate1 (ren ρ arg))
              (rest.map (ren ρ))
          else pure false : CheckM Bool) =
        (do
          let ta ← r.infer d arg
          if ← r.defeq d ta ty' then
            iotaCertsFull r env d (body.instantiate1 arg) rest
          else pure false : CheckM Bool)
      have hrest := ihrest (Sc.instantiate1_gen hwarg 0 hwty'.2) hwrest
      rw [ren_instantiate1_gen] at hrest
      refine bind_congr _ (ih.infer hpd hwarg) ?_
      intro ta hta
      refine bind_congr_eq
        (ih.defeq hpd (ih.scInfer hpd hta hwarg)
          hwty'.1) ?_
      intro bb _
      refine ite_congr' (fun _ => ?_) (fun _ => rfl)
      exact hrest
    | .bvar i => rfl
    | .fvar idx ty'' => rw [ren_fvar]; rfl
    | .sort u => rfl
    | .const n' us => rfl
    | .app f a => rfl
    | .lam ty'' body' => rfl
    | .letE ty'' v' b' => rfl
    | .lit l => rfl
    | .proj sp i' e' => rfl

/-- The fabricated projections commute with the renaming (the `.proj`
nodes by `ren`'s own clause). -/
private theorem etaProjs_ren (ρ : Nat → Nat) (T : Name) (b : Expr) (nF : Nat) :
    etaProjs T (ren ρ b) nF
      = List.map (ren ρ) (etaProjs T b nF) := by
  unfold etaProjs
  rw [List.map_map]
  rfl

private theorem etaFabArgsE_ren (ρ : Nat → Nat) (T : Name)
    (targs : List Expr) (major : Expr) (nF : Nat) :
    etaFabArgsE T (List.map (ren ρ) targs) (ren ρ major)
      nF = List.map (ren ρ) (etaFabArgsE T targs major nF) := by
  unfold etaFabArgsE
  rw [List.map_append, etaProjs_ren]

private theorem defEqList_ren (_henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) :
    ∀ {as bs : List Expr}, (∀ x ∈ as, Sc ρ d dr x) →
      (∀ x ∈ bs, Sc ρ d dr x) →
      defEqList r env dr (as.map (ren ρ))
          (bs.map (ren ρ)) =
        defEqList r env d as bs := by
  intro as
  induction as with
  | nil =>
    intro bs _ _
    cases bs <;> rfl
  | cons a as ihas =>
    intro bs hwas hwbs
    cases bs with
    | nil => rfl
    | cons b bs =>
      have hwa : Sc ρ d dr a := hwas a (List.mem_cons_self ..)
      have hwb : Sc ρ d dr b := hwbs b (List.mem_cons_self ..)
      show ((do
          if ← r.defeq dr (ren ρ a)
              (ren ρ b) then
            defEqList r env dr
              (as.map (ren ρ)) (bs.map (ren ρ))
          else pure false : CheckM Bool)) = _
      refine bind_congr_eq (ih.defeq hpd hwa hwb) ?_
      intro bb _
      refine ite_congr' (fun _ => ?_) (fun _ => rfl)
      exact ihas (fun x hx => hwas x (List.mem_cons_of_mem _ hx))
        (fun x hx => hwbs x (List.mem_cons_of_mem _ hx))

/-- The lazy delta same-head spine congruence is unchanged by the
renaming: the head constants and levels are unchanged, the spine
lengths are preserved, and the argument comparisons commute
(`defEqList_ren`). -/
private theorem defeqSpine_ren (_henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {a b : Expr}
    (hwa : Sc ρ d dr a) (hwb : Sc ρ d dr b) :
    defeqSpine r env dr (ren ρ a)
      (ren ρ b) = defeqSpine r env d a b := by
  unfold defeqSpine
  rw [getAppFn_ren]
  cases hfa : a.getAppFn <;> try rfl
  case const n us =>
  dsimp only
  rw [getAppFn_ren]
  cases hfb : b.getAppFn <;> try rfl
  case const n' us' =>
  dsimp only
  rw [getAppArgs_ren, getAppArgs_ren]
  simp only [List.length_map]
  refine ite_congr' (fun _ => ?_) (fun _ => rfl)
  cases Level.isEquivList us us' with
    | true =>
      rw [← List.map_reverse, ← List.map_reverse]
      exact defEqList_ren _henv ih hpd
        (fun x hx => hwa.getAppArgs x (List.mem_reverse.mp hx))
        (fun x hx => hwb.getAppArgs x (List.mem_reverse.mp hx))
    | false => rfl

private theorem proofIrrel_ren (_henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {a b : Expr}
    (hwa : Sc ρ d dr a) (hwb : Sc ρ d dr b) :
    proofIrrel r dr (ren ρ a)
        (ren ρ b) =
      proofIrrel r d a b := by
  simp only [proofIrrel]
  refine bind_congr _ (ih.inferIO hpd hwa) ?_
  intro ta hta
  have hwta : Sc ρ d dr ta := ih.scIO hpd hta hwa
  refine bind_congr _ (ih.inferIO hpd hwta) ?_
  intro tta htta
  have hwtta : Sc ρ d dr tta := ih.scIO hpd htta hwta
  refine bind_congr _ (ih.whnf hpd hwtta) ?_
  intro w _
  cases w <;> try rfl
  case sort u =>
  refine bind_congr _ (ih.inferIO hpd hwb) ?_
  intro tb htb
  have hwtb : Sc ρ d dr tb := ih.scIO hpd htb hwb
  refine bind_congr _ (ih.inferIO hpd hwtb) ?_
  intro ttb httb
  have hwttb : Sc ρ d dr ttb := ih.scIO hpd httb hwtb
  refine bind_congr _ (ih.whnf hpd hwttb) ?_
  intro w' _
  cases w' <;> try rfl

private theorem structEtaCertWith_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {a b wtb : Expr}
    (hwa : Sc ρ d dr a) (hwb : Sc ρ d dr b) (hwwtb : Sc ρ d dr wtb) :
    structEtaCertWith r env dr (ren ρ a)
        (ren ρ b) (ren ρ wtb) =
      structEtaCertWith r env d a b wtb := by
  simp only [structEtaCertWith]
  rw [getAppFn_ren]
  cases hfa : a.getAppFn <;> try rfl
  case const c us =>
  simp only [ren]
  cases hfc : env.find? c with
  | none => rfl
  | some ci =>
    cases ci <;> try rfl
    case ctorInfo cvc cnP cnF _ =>
    simp only [getAppArgs_ren, List.length_map]
    refine ite_congr' (fun _ => ?_) (fun _ => rfl)
    rw [getAppFn_ren]
    cases hfw : wtb.getAppFn <;> try rfl
    case const T us' =>
    simp only [ren]
    cases hfT : env.find? T with
    | none => rfl
    | some ciT =>
      cases ciT <;> try rfl
      case indInfo cvT caps =>
      dsimp only
      cases env.findTable? T with
      | none => rfl
      | some tbl =>
      dsimp only
      refine ite_congr' (fun _ => ?_) (fun _ => rfl)
      refine ite_congr' (fun _ => ?_) (fun _ => rfl)
      have h2 := defEqList_ren henv ih hpd (as := a.getAppArgs.take tbl.numParams)
        (bs := wtb.getAppArgs)
        (fun x hx => hwa.getAppArgs x (List.mem_of_mem_take hx))
        (fun x hx => hwwtb.getAppArgs x hx)
      rw [List.map_take] at h2
      refine bind_congr_eq h2 ?_
      intro b₃ _
      refine ite_congr' (fun _ => ?_) (fun _ => rfl)
      have hlist := etaProjs_ren ρ T b tbl.numFields
      have hwprojs : ∀ x ∈ etaProjs T b tbl.numFields,
          Sc ρ d dr x := by
        intro x hx
        unfold etaProjs at hx
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
        simpa [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] using hwb
      have h3 := defEqList_ren henv ih hpd (as := a.getAppArgs.drop tbl.numParams)
        (bs := etaProjs T b tbl.numFields)
        (fun x hx => hwa.getAppArgs x (List.mem_of_mem_drop hx))
        hwprojs
      rw [List.map_drop, ← hlist] at h3
      exact h3

/-- `etaCtorShape` reads the head constant and the spine length, both
unchanged by the renaming. -/
private theorem etaCtorShape_ren {env : Env} (ρ : Nat → Nat) (e : Expr) :
    etaCtorShape env (ren ρ e) = etaCtorShape env e := by
  unfold etaCtorShape
  rw [getAppFn_ren, getAppArgs_ren, List.length_map]
  generalize e.getAppFn = f
  cases f <;> try rfl

/-- `etaCtorPartial` reads the head constant and the spine length, both
unchanged by the renaming. -/
private theorem etaCtorPartial_ren {env : Env} (ρ : Nat → Nat) (e : Expr) :
    etaCtorPartial env (ren ρ e) = etaCtorPartial env e := by
  unfold etaCtorPartial
  rw [getAppFn_ren, getAppArgs_ren, List.length_map]
  generalize e.getAppFn = f
  cases f <;> try rfl

private theorem structEtaFull_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {a b : Expr}
    (hwa : Sc ρ d dr a) (hwb : Sc ρ d dr b) :
    structEtaFull r env dr (ren ρ a)
        (ren ρ b) =
      structEtaFull r env d a b := by
  simp only [structEtaFull]
  rw [etaCtorShape_ren]
  refine ite_congr' (fun _ => ?_) (fun _ => rfl)
  refine bind_congr _ (ih.inferIO hpd hwb) ?_
  intro tb htb
  have hwtb : Sc ρ d dr tb := ih.scIO hpd htb hwb
  refine bind_congr _ (ih.whnf hpd hwtb) ?_
  intro wtb hwtb'
  exact structEtaCertWith_ren henv ih hpd hwa hwb
    (ih.scWhnf hpd hwtb' hwtb)

private theorem structEtaExpand_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} :
    ∀ (k d dr : Nat) {a b t : Expr}, Good ρ d dr → Sc ρ d dr a → Sc ρ d dr b → Sc ρ d dr t →
      structEtaExpand r env k dr (ren ρ a)
          (ren ρ b) (ren ρ t) =
        structEtaExpand r env k d a b t
  | 0, d, dr, a, b, t, hpd, hwa, hwb, _ => by
    simp only [structEtaExpand]
    exact structEtaFull_ren henv ih hpd hwa hwb
  | k + 1, d, dr, a, b, t, hpd, hwa, hwb, hwt => by
    cases t with
    | forallE dom body =>
      simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwt
      simp only [ren, structEtaExpand]
      have h := structEtaExpand_ren henv ih k (d + 1) (dr + 1) hpd.succ
        (show Sc ρ (d + 1) (dr + 1) (Expr.app a (.fvar d dom)) from sc_app.2 ⟨hwa.succ, Sc.fresh hpd hwt.1⟩)
        (show Sc ρ (d + 1) (dr + 1) (Expr.app b (.fvar d dom)) from sc_app.2 ⟨hwb.succ, Sc.fresh hpd hwt.1⟩)
        (Sc.instantiate1 hpd hwt.1 0 hwt.2)
      rw [ren_instantiate1 hpd, ren_app, ren_app,
        ren_fvar_ge hpd] at h
      exact h
    | fvar i ty =>
      simp [ren, structEtaExpand]
    | _ => simp [ren, structEtaExpand]

private theorem structEtaCert_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {a b : Expr}
    (hwa : Sc ρ d dr a) (hwb : Sc ρ d dr b) :
    structEtaCert r env dr (ren ρ a)
        (ren ρ b) =
      structEtaCert r env d a b := by
  simp only [structEtaCert]
  rw [etaCtorShape_ren, etaCtorPartial_ren]
  refine ite_congr' (fun _ => structEtaFull_ren henv ih hpd hwa hwb) (fun _ => ?_)
  cases etaCtorPartial env a with
  | none => rfl
  | some k =>
  dsimp only
  rw [ioNeutral_ren]
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine bind_congr _ (ih.inferIO hpd hwa) ?_
  intro ta hta
  have hwta : Sc ρ d dr ta := ih.scIO hpd hta hwa
  refine bind_congr _ (ih.inferIO hpd hwb) ?_
  intro tb htb
  have hwtb : Sc ρ d dr tb := ih.scIO hpd htb hwb
  refine bind_congr_eq (ih.defeq hpd hwtb hwta) ?_
  intro ok _
  exact ite_congr' (fun _ => structEtaExpand_ren henv ih k d dr hpd hwa hwb hwta)
    (fun _ => rfl)

private theorem isPropType_ren (_henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {T : Expr}
    (hwT : Sc ρ d dr T) :
    isPropType r dr (ren ρ T) =
      isPropType r d T := by
  simp only [isPropType]
  refine bind_congr _ (ih.inferIO hpd hwT) ?_
  intro tt htt
  have hwtt : Sc ρ d dr tt := ih.scIO hpd htt hwT
  refine bind_congr _ (ih.whnf hpd hwtt) ?_
  intro w _
  cases w <;> try rfl

private theorem majorIsProof_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) (rules : List RecRule) {m : Expr}
    (hwm : Sc ρ d dr m) :
    majorIsProof r env dr rules (ren ρ m) =
      majorIsProof r env d rules m := by
  simp only [majorIsProof, notProofFast_ren, isProofFast_ren]
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine bind_congr _ (ih.inferIO hpd hwm) ?_
  intro t ht
  exact isPropType_ren henv ih hpd (ih.scIO hpd ht hwm)

private theorem unitLikeFields_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {ul : Nat → Expr → CheckM Bool}
    (hul : ∀ (d dr : Nat) (e : Expr), Good ρ d dr → Sc ρ d dr e →
      ul dr (ren ρ e) = ul d e) :
    ∀ (n d dr : Nat) {t : Expr}, Good ρ d dr → Sc ρ d dr t →
      unitLikeFields r ul n dr (ren ρ t) =
        unitLikeFields r ul n d t
  | 0, d, dr, t, _, _ => by simp only [unitLikeFields]
  | n + 1, d, dr, t, hpd, hwt => by
    cases t with
    | forallE dom body =>
      simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwt
      simp only [ren, unitLikeFields]
      have h := unitLikeFields_ren henv ih hul n (d + 1) (dr + 1) hpd.succ
        (Sc.instantiate1 hpd hwt.1 0 hwt.2)
      rw [ren_instantiate1 hpd] at h
      refine bind_congr_eq (isPropType_ren henv ih hpd hwt.1) ?_
      intro pr _
      refine ite_congr' (fun _ => h) (fun _ => ?_)
      refine bind_congr_eq (hul d dr dom hpd hwt.1) ?_
      intro u _
      exact ite_congr' (fun _ => h) (fun _ => rfl)
    | fvar i ty =>
      simp [ren, unitLikeFields]
    | _ => simp [ren, unitLikeFields]

/-- `unitLikeShape` reads the head and the stored records, and builds the
field telescope from closed constructor types: it commutes with the
renaming. -/
theorem unitLikeShape_ren (henv : EnvWF env) (ρ : Nat → Nat) (w : Expr) :
    unitLikeShape env (ren ρ w) =
      (unitLikeShape env w).map fun x => (ren ρ x.1, x.2) := by
  unfold unitLikeShape
  rw [getAppFn_ren]
  cases hfn : w.getAppFn <;> try rfl
  case const S us =>
  simp only [ren]
  cases hfS : env.find? S with
  | none => rfl
  | some ci =>
    cases ci <;> try rfl
    case indInfo cvS caps =>
    dsimp only
    rw [getAppArgs_ren, List.length_map]
    by_cases h1 : caps.eta = true ∧ us.length = cvS.levelParams.length
    · rw [ite_eq_left h1, ite_eq_left h1]
      cases hT : env.findTable? S with
      | none => rfl
      | some tbl =>
      dsimp only
      by_cases h2 : w.getAppArgs.length = tbl.numParams
      · rw [ite_eq_left h2, ite_eq_left h2]
        cases hfC : env.find? tbl.ctor with
        | none => rfl
        | some ci =>
          cases ci <;> try rfl
          case ctorInfo cvC nPc nFc _ =>
          dsimp only
          have hc : (cvC.type.instantiateLevelParams cvC.levelParams us).hasFvar = false := by
            rw [hasFvar_instantiateLevelParams]
            exact (henv.consts _ (Env.find?_mem hfC)).1
          rw [unitFieldTele_ren hc]
          cases unitFieldTele (cvC.type.instantiateLevelParams cvC.levelParams us)
            tbl.numParams w.getAppArgs <;> rfl
      · rw [ite_eq_right h2, ite_eq_right h2]; rfl
    · rw [ite_eq_right h1, ite_eq_right h1]; rfl

theorem unitLikeShape_Sc (henv : EnvWF env) {ρ : Nat → Nat} {d dr : Nat} {w tele : Expr}
    {n : Nat} (hw : Sc ρ d dr w) (h : unitLikeShape env w = some (tele, n)) : Sc ρ d dr tele :=
  ⟨unitLikeShape_WScoped henv hw.1 h,
    unitLikeShape_WScoped henv (n := n) hw.2 (by rw [unitLikeShape_ren henv, h]; rfl)⟩

private theorem unitLikeStruct_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {ul : Nat → Expr → CheckM Bool}
    (hul : ∀ (d dr : Nat) (e : Expr), Good ρ d dr → Sc ρ d dr e →
      ul dr (ren ρ e) = ul d e)
    {d dr : Nat} {w : Expr} (hpd : Good ρ d dr) (hww : Sc ρ d dr w) :
    unitLikeStruct r ul env dr (ren ρ w) =
      unitLikeStruct r ul env d w := by
  unfold unitLikeStruct
  rw [unitLikeShape_ren henv]
  cases hsh : unitLikeShape env w with
  | none => rfl
  | some x =>
    obtain ⟨tele, n⟩ := x
    exact unitLikeFields_ren henv ih hul n d dr hpd (unitLikeShape_Sc henv hww hsh)

private theorem unitLikeLoop_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} :
    ∀ (f d dr : Nat) {T : Expr}, Good ρ d dr → Sc ρ d dr T →
      unitLikeLoop r env f dr (ren ρ T) =
        unitLikeLoop r env f d T
  | 0, d, dr, T, _, _ => by simp only [unitLikeLoop]
  | f + 1, d, dr, T, hpd, hwT => by
    simp only [unitLikeLoop]
    refine bind_congr _ (ih.whnf hpd hwT) ?_
    intro w hw
    have hww : Sc ρ d dr w := ih.scWhnf hpd hw hwT
    have hS := unitLikeStruct_ren henv ih
      (fun d' dr' e hpd' hwe => unitLikeLoop_ren henv ih f d' dr' hpd' hwe) hpd hww
    cases w with
    | forallE dom body =>
      simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hww
      simp only [ren]
      have h := unitLikeLoop_ren henv ih f (d + 1) (dr + 1) hpd.succ
        (Sc.instantiate1 hpd hww.1 0 hww.2)
      rw [ren_instantiate1 hpd] at h
      exact h
    | fvar i ty =>
      rw [ren_fvar] at hS ⊢
      exact hS
    | _ => exact hS

private theorem structUnitCert_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {a b : Expr}
    (hwa : Sc ρ d dr a) (hwb : Sc ρ d dr b) :
    structUnitCert r env dr (ren ρ a)
        (ren ρ b) =
      structUnitCert r env d a b := by
  simp only [structUnitCert]
  refine bind_congr _ (ih.inferIO hpd hwa) ?_
  intro ta hta
  have hwta : Sc ρ d dr ta := ih.scIO hpd hta hwa
  refine bind_congr _ (ih.whnf hpd hwta) ?_
  intro wta hwta'
  have hwwta : Sc ρ d dr wta := ih.scWhnf hpd hwta' hwta
  rw [isForallE_ren, ioNeutral_ren]
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine bind_congr_eq (unitLikeLoop_ren henv ih unitLikeFuel d dr hpd hwwta) ?_
  intro u _
  refine ite_congr' (fun _ => ?_) (fun _ => rfl)
  refine bind_congr _ (ih.inferIO hpd hwb) ?_
  intro tb htb
  have hwtb : Sc ρ d dr tb := ih.scIO hpd htb hwb
  refine bind_congr _ (ih.whnf hpd hwtb) ?_
  intro wtb hwtb'
  rw [isForallE_ren, ioNeutral_ren]
  exact ite_congr' (fun _ => rfl)
    (fun _ => ih.defeq hpd hwwta (ih.scWhnf hpd hwtb' hwtb))
private theorem etaCert_ren (_henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr)
    {ty₁ body₁ : Expr} {b : Expr}
    (hwty₁ : Sc ρ d dr ty₁) (hwbody₁ : Sc ρ d dr body₁)
    (hwb : Sc ρ d dr b) :
    etaCert mode r env dr (ren ρ ty₁)
        (ren ρ body₁) (ren ρ b) =
      etaCert mode r env d ty₁ body₁ b := by
  simp only [etaCert]
  rw [ioNeutral_ren]
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine bind_congr _ (ih.inferIO hpd hwb) ?_
  intro tb htb
  have hwtb : Sc ρ d dr tb := ih.scIO hpd htb hwb
  refine bind_congr _ (ih.whnf hpd hwtb) ?_
  intro wtb hwtb'
  cases wtb <;> try rfl
  case forallE ty₂ body₂ =>
    have hwPi : Sc ρ d dr (Expr.forallE ty₂ body₂) :=
      ih.scWhnf hpd hwtb' hwtb
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwPi
    simp only [ren]
    refine bind_congr_eq (ih.defeq hpd hwPi.1 hwty₁) ?_
    intro bb _
    refine ite_congr' (fun _ => ?_) (fun _ => rfl)
    have hwb₁ : Sc ρ (d + 1) (dr + 1) (body₁.instantiate1 (.fvar d ty₁)) :=
      Sc.instantiate1 hpd hwty₁ 0 hwbody₁
    have h := ih.defeq (ρ := ρ) (d := d + 1) (dr := dr + 1) hpd.succ hwb₁
      (show Sc ρ (d + 1) (dr + 1) (Expr.app b (.fvar d ty₁)) from sc_app.2 ⟨hwb.succ, Sc.fresh hpd hwty₁⟩)
    rw [ren_instantiate1 hpd, show
        ren ρ (Expr.app b (.fvar d ty₁)) =
          Expr.app (ren ρ b) (.fvar dr (ren ρ ty₁))
      from by rw [ren_app, ren_fvar_ge hpd]] at h
    refine bind_congr_eq h ?_
    intro bb₂ _
    refine ite_congr' (fun _ => ?_) (fun _ => rfl)
    refine ite_congr' (fun _ => ?_) (fun _ => rfl)
    have hi := ih.infer (ρ := ρ) (d := d + 1) (dr := dr + 1) hpd.succ hwb₁
    rw [ren_instantiate1 hpd] at hi
    refine bind_congr _ hi ?_
    intro t₁ ht₁
    have hwt₁ : Sc ρ (d + 1) (dr + 1) t₁ := ih.scInfer hpd.succ ht₁ hwb₁
    have hcod : Sc ρ (d + 1) (dr + 1) (body₂.instantiate1 (.fvar d ty₁)) :=
      Sc.instantiate1 hpd hwty₁ 0 hwPi.2
    have hde := ih.defeq (ρ := ρ) (d := d + 1) (dr := dr + 1) hpd.succ hwt₁ hcod
    rw [ren_instantiate1 hpd] at hde
    refine bind_congr_eq hde ?_
    intro _ _
    rfl

/-- The hoisted `Prop`-branch test: the fast arm reads
head symbols only, which the renaming preserves (`notProofFast_ren`);
the slow branch is `proofIrrel_ren`'s `Prop` branch. -/
private theorem propIrrel_ren (_henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {a b : Expr}
    (hwa : Sc ρ d dr a) (hwb : Sc ρ d dr b) :
    propIrrel r env dr (ren ρ a)
        (ren ρ b) =
      propIrrel r env d a b := by
  simp only [propIrrel, notProofFast_ren, isProofFast_ren]
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine bind_congr _ (ih.inferIO hpd hwa) ?_
  intro ta hta
  have hwta : Sc ρ d dr ta := ih.scIO hpd hta hwa
  refine bind_congr _ (ih.inferIO hpd hwta) ?_
  intro tta htta
  have hwtta : Sc ρ d dr tta := ih.scIO hpd htta hwta
  refine bind_congr _ (ih.whnf hpd hwtta) ?_
  intro w _
  cases w <;> try rfl
  case sort u =>
  refine bind_congr _ (ih.inferIO hpd hwb) ?_
  intro tb htb
  have hwtb : Sc ρ d dr tb := ih.scIO hpd htb hwb
  refine bind_congr _ (ih.inferIO hpd hwtb) ?_
  intro ttb httb
  have hwttb : Sc ρ d dr ttb := ih.scIO hpd httb hwtb
  refine bind_congr _ (ih.whnf hpd hwttb) ?_
  intro w' _
  cases w' <;> try rfl

/-- The projection fire's arity check reads the spine's length only. -/
private theorem projCertAt_ren {ρ : Nat → Nat} (v : Bool) (c : Name) (args : List Expr) :
    projCertAt env v c (args.map (ren ρ)) = projCertAt env v c args := by
  simp only [projCertAt, projCert, teleArityOk, List.length_map]

private theorem majorToCtor_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) (recName : Name) (isK : Bool)
    (rules : List RecRule) {major : Expr} (hwmaj : Sc ρ d dr major) :
    majorToCtor mode r env dr recName isK rules
        (ren ρ major) =
      (majorToCtor mode r env d recName isK rules major).map
        (ren ρ) := by
  simp only [majorToCtor]
  rw [isCtorApp_ren]
  refine ite_rel _ (fun _ => rfl) (fun _ => ?_)
  cases rules with
  | nil => rfl
  | cons rl rest =>
    cases rest with
    | cons rl' rest' => rfl
    | nil =>
      dsimp only
      cases hfr : env.find? rl.ctor with
      | none => rfl
      | some ci =>
        cases ci <;> try rfl
        case ctorInfo cvj cnP cnF T =>
        dsimp only
        cases hfT : env.find? T with
        | none => rfl
        | some ciT =>
          cases ciT <;> try rfl
          case indInfo cvT caps =>
          dsimp only
          refine ite_rel _ (fun _ => ?_) (fun _ => ?_)
          ·
            refine bind_rel _ _ (ih.inferIO hpd hwmaj) ?_
            intro tmaj₀ htmaj₀
            have hwtmaj₀ : Sc ρ d dr tmaj₀ :=
              ih.scIO hpd htmaj₀ hwmaj
            refine bind_rel _ _ (ih.whnf hpd hwtmaj₀) ?_
            intro tmaj htmaj
            have hwtmaj : Sc ρ d dr tmaj :=
              ih.scWhnf hpd htmaj hwtmaj₀
            rw [getAppFn_ren]
            cases hfn : tmaj.getAppFn <;> try rfl
            case const T' ust =>
            simp only [ren]
            refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
            rw [getAppArgs_ren, List.length_map]
            refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
            have hfab : Expr.mkAppN (Expr.const rl.ctor ust)
                ((List.map (ren ρ) tmaj.getAppArgs).take cnP) =
                ren ρ (Expr.mkAppN (.const rl.ctor ust)
                  (tmaj.getAppArgs.take cnP)) := by
              rw [ren_mkAppN, List.map_take]
              rfl
            rw [hfab]
            have hwfab : Sc ρ d dr (Expr.mkAppN (.const rl.ctor ust)
                (tmaj.getAppArgs.take cnP)) := by
              refine Sc.mkAppN (Sc.of_not_hasFvar rfl) ?_
              intro x hx
              exact hwtmaj.getAppArgs x (List.mem_of_mem_take hx)
            rw [hwfab.wscopedB_ren, looseBVarsBounded_ren,
              fvarLeaves_all_contains_ren hpd]
            refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
            refine bind_rel _ _ (ih.inferIO hpd hwfab) ?_
            intro tfab htfab
            have hwtfab : Sc ρ d dr tfab :=
              ih.scIO hpd htfab hwfab
            refine bind_rel_eq _ (ih.defeq hpd hwtmaj hwtfab) ?_
            intro bde _
            refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
            refine bind_rel_eq _
                (ite_congr' (fun _ => proofIrrel_ren henv ih hpd hwfab hwmaj)
                  (fun _ => rfl)) ?_
            intro bb _
            exact ite_rel _ (fun _ => rfl) (fun _ => rfl)
          ·
            cases etaRescueTable? (env.findTable? T) rl.ctor cvj cvT caps with
            | none => rfl
            | some tbl =>
              dsimp only
              refine bind_rel _ _ (ih.inferIO hpd hwmaj) ?_
              intro tmaj₀ htmaj₀
              have hwtmaj₀ : Sc ρ d dr tmaj₀ :=
                ih.scIO hpd htmaj₀ hwmaj
              refine bind_rel _ _ (ih.whnf hpd hwtmaj₀) ?_
              intro tmaj htmaj
              have hwtmaj : Sc ρ d dr tmaj :=
                ih.scWhnf hpd htmaj hwtmaj₀
              rw [getAppFn_ren]
              cases hfn : tmaj.getAppFn <;> try rfl
              case const T' ust =>
              simp only [ren]
              rw [getAppArgs_ren, List.length_map]
              refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
              rw [etaFabArgsE_ren]
              have hfab : Expr.mkAppN (Expr.const tbl.ctor ust)
                  (List.map (ren ρ)
                    (etaFabArgsE T tmaj.getAppArgs major
                      tbl.numFields)) =
                  ren ρ (Expr.mkAppN (.const tbl.ctor ust)
                    (etaFabArgsE T tmaj.getAppArgs major
                      tbl.numFields)) := by
                rw [ren_mkAppN]
                rfl
              rw [hfab]
              have hwfabArgs : ∀ x ∈ etaFabArgsE T tmaj.getAppArgs
                  major tbl.numFields, Sc ρ d dr x := by
                intro x hx
                unfold etaFabArgsE at hx
                rcases List.mem_append.mp hx with hx | hx
                · exact hwtmaj.getAppArgs x hx
                · unfold etaProjs at hx
                  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
                  simpa [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] using hwmaj
              have hwfab : Sc ρ d dr (Expr.mkAppN (.const tbl.ctor ust)
                  (etaFabArgsE T tmaj.getAppArgs major
                    tbl.numFields)) :=
                Sc.mkAppN (Sc.of_not_hasFvar rfl) hwfabArgs
              rw [hwfab.wscopedB_ren, looseBVarsBounded_ren,
                fvarLeaves_all_contains_ren hpd]
              exact ite_rel _ (fun _ => rfl) (fun _ => rfl)

theorem majorToCtor_Sc (henv : EnvWF env) (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat}
    (hpd : Good ρ d dr) {recName : Name} {isK : Bool} {rules : List RecRule} {major mE : Expr}
    (h : majorToCtor mode r env d recName isK rules major = .ok mE) (hw : Sc ρ d dr major) :
    Sc ρ d dr mE := by
  constructor
  · rcases majorToCtor_inv h with rfl | ⟨hwsc, -, -, -⟩
    · exact hw.1
    · exact WScoped.of_wscopedB hwsc
  · rcases majorToCtor_inv (right_ok (majorToCtor_ren henv ih hpd recName isK rules hw) h) with
      he | ⟨hwsc, -, -, -⟩
    · rw [he]; exact hw.2
    · exact WScoped.of_wscopedB hwsc

/-- Renaming commutes with the literal projection: a literal is closed, and so is its
projection's reduct. -/
private theorem litProj?_ren {ρ : Nat → Nat} {sn : Name} {i : Nat} {c : Expr} :
    litProj? env sn i (ren ρ c) = (litProj? env sn i c).map (ren ρ) := by
  cases c with
  | lit l =>
    show litProj? env sn i (.lit l) = _
    cases h : litProj? env sn i (.lit l) with
    | none => rfl
    | some x =>
      simp only [Option.map_some]
      rw [ren_eq_self_of_not_hasFvar (litProj?_closed h).1]
  | fvar idx ty => rw [ren_fvar]; rfl
  | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ | forallE _ _ | letE _ _ _ | proj _ _ _ =>
    rfl

/-- The projection rule commutes with the renaming. -/
private theorem reduceProjCore_ren {ρ : Nat → Nat} {sn : Name} {i : Nat} {c : Expr} :
    reduceProjCore mode env sn i (ren ρ c) =
      (reduceProjCore mode env sn i c).map (ren ρ) := by
  unfold reduceProjCore
  rw [litProj?_ren]
  cases litProj? env sn i c with
  | some x => rfl
  | none =>
  dsimp only [Option.map_none]
  cases hfp : env.findProj? sn i with
  | none => rfl
  | some entry =>
    dsimp only
    rw [getAppFn_ren]
    cases hfn : c.getAppFn <;> try rfl
    case const k us₂ =>
    simp only [ren]
    simp only [getAppArgs_ren, List.length_map, projCertAt_ren]
    split
    · split
      · simp only [Option.map_some]
        rw [getD_map_ren]
      · rfl
    · rfl

/-- A literal projection's reduct is in scope. -/
private theorem litProj?_Sc {sn : Name} {i : Nat} {c x : Expr} {ρ : Nat → Nat} {d dr : Nat}
    (h : litProj? env sn i c = some x) : Sc ρ d dr x :=
  Sc.of_not_hasFvar (litProj?_closed h).1

private theorem iotaIndexOk_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr)
    {mI rP cnP : Nat} {tyCtor : Expr} (htel : tyCtor.hasFvar = false)
    {margs idx : List Expr} (hwm : ∀ x ∈ margs, Sc ρ d dr x)
    (hwi : ∀ x ∈ idx, Sc ρ d dr x) :
    iotaIndexOk r env dr mI rP cnP tyCtor
        (margs.map (ren ρ)) (idx.map (ren ρ)) =
      iotaIndexOk r env d mI rP cnP tyCtor margs idx := by
  by_cases hmr : mI = rP
  · simp only [iotaIndexOk, ite_eq_left hmr]
  · simp only [iotaIndexOk, ite_eq_right hmr]
    have hres := piResidual_ren (ρ := ρ) margs tyCtor
    rw [ren_eq_self_of_not_hasFvar htel] at hres
    rw [hres]
    cases hresid : piResidual tyCtor margs with
    | none => rfl
    | some residual =>
      simp only [Option.map_some]
      have hwres : Sc ρ d dr residual :=
        piResidual_Sc hresid (Sc.of_not_hasFvar htel) hwm
      have h4 := defEqList_ren henv ih hpd
        (as := residual.getAppArgs.drop cnP) (bs := idx)
        (fun x hx => hwres.getAppArgs x (List.mem_of_mem_drop hx)) hwi
      simp only [List.map_drop] at h4
      rw [← getAppArgs_ren] at h4
      exact h4

/-- The major chain commutes with the renaming, in either order. -/
private theorem prepareMajor_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) (recName : Name) (isK : Bool)
    (rules : List RecRule) {major : Expr} (hwmaj : Sc ρ d dr major) :
    prepareMajor mode r env dr recName isK rules
        (ren ρ major) =
      (prepareMajor mode r env d recName isK rules major).map
        (ren ρ) := by
  simp only [prepareMajor]
  by_cases hk : isK = true
  · rw [ite_eq_left hk, ite_eq_left hk]
    exact majorToCtor_ren henv ih hpd recName isK rules hwmaj
  · rw [ite_eq_right hk, ite_eq_right hk]
    refine bind_rel _ _ (majorToCtor_ren henv ih hpd recName isK rules hwmaj) ?_
    intro mE hmE
    have hwE : Sc ρ d dr mE := majorToCtor_Sc henv ih hpd hmE hwmaj
    rw [isCtorApp_ren, isNatSuccApp_ren]
    refine ite_rel _ (fun _ => rfl) (fun _ => ?_)
    refine bind_rel_eq _ (majorIsProof_ren henv ih hpd rules hwE) ?_
    intro b _
    refine ite_rel _ (fun _ => rfl) (fun _ => ?_)
    refine bind_rel _ _ (ih.whnf hpd hwE) ?_
    intro m₀ hm₀
    have hw₀ : Sc ρ d dr m₀ := ih.scWhnf hpd hm₀ hwE
    rw [litToCtorIfNat_ren]
    exact majorToCtor_ren henv ih hpd recName isK rules (litToCtorIfNat_Sc hw₀)

theorem prepareMajor_Sc (henv : EnvWF env) (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat}
    (hpd : Good ρ d dr) {recName : Name} {isK : Bool} {rules : List RecRule} {major m : Expr}
    (h : prepareMajor mode r env d recName isK rules major = .ok m) (hw : Sc ρ d dr major) :
    Sc ρ d dr m :=
  ⟨prepareMajor_WScoped ih.wsWhnf h hw.1,
    prepareMajor_WScoped ih.wsWhnf
      (right_ok (prepareMajor_ren henv ih hpd recName isK rules hw) h) hw.2⟩

private theorem iotaRec_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {e : Expr}
    (hwe : Sc ρ d dr e) :
    iotaRec mode r env dr (ren ρ e) =
      (iotaRec mode r env d e).map
        (Option.map (ren ρ)) := by
  simp only [iotaRec]
  rw [getAppFn_ren]
  cases hfn : e.getAppFn <;> try rfl
  case const c us =>
  simp only [ren]
  cases hfc : env.find? c with
  | none => rfl
  | some ci =>
    cases ci <;> try rfl
    case recInfo cv mI rP isK rules =>
    dsimp only
    simp only [getAppArgs_ren, List.length_map]
    refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
    rw [getD_map_ren]
    have hwgd : Sc ρ d dr (e.getAppArgs.getD mI (.bvar 0)) :=
      sc_getD (fun x hx => hwe.getAppArgs x hx) _
    refine bind_rel _ _ (prepareMajor_ren henv ih hpd c isK rules hwgd) ?_
    intro major hmaj
    have hwmaj : Sc ρ d dr major := prepareMajor_Sc henv ih hpd hmaj hwgd
    rw [getAppFn_ren]
    cases hmfn : major.getAppFn <;> try rfl
    case const cj usj =>
    simp only [ren]
    cases hfj : env.find? cj with
    | none => rfl
    | some cij =>
      cases cij <;> try rfl
      case ctorInfo cvj cnP cnF _ =>
      dsimp only
      cases hrule : rules.find? (fun r' => r'.ctor == cj) with
      | none => rfl
      | some rl =>
        dsimp only
        simp only [getAppArgs_ren, List.length_map]
        refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
        rw [recFireComparands_fst_congr rl cv.levelParams us
            cvj.levelParams (e.getAppArgs.map (ren ρ))
            e.getAppArgs rP]
        have hpins : ∀ lvls pins, rl.fire = .nested lvls pins →
            ∀ pin ∈ pins, pin.hasFvar = false := by
          intro lvls pins hf' pin hpin
          obtain ⟨-, -, -, -, g5⟩ :=
            (henv.consts _ (Env.find?_mem hfc)).2.2.2.2.2 cv mI rP isK rules rfl rl
              (List.mem_of_find?_eq_some hrule)
          exact ((g5 lvls pins hf').2.2.1 pin hpin).1
        have h1 := defEqList_ren henv ih hpd
          (as := major.getAppArgs.take cnP)
          (bs := (recFireComparands rl cnP cv.levelParams us
            cvj.levelParams e.getAppArgs rP).2)
          (fun x hx => hwmaj.getAppArgs x (List.mem_of_mem_take hx))
          (recFireComparands_snd_Sc rl cv.levelParams us
            cvj.levelParams e.getAppArgs rP
            (fun x hx => hwe.getAppArgs x hx) hpins)
        rw [← recFireComparands_snd_ren rl cv.levelParams us
          cvj.levelParams e.getAppArgs rP hpins,
          List.map_take] at h1
        have htel₂ : (cvj.type.instantiateLevelParams cvj.levelParams
            usj).hasFvar = false := by
          rw [hasFvar_instantiateLevelParams]
          exact (henv.consts _ (Env.find?_mem hfj)).1
        refine bind_rel_eq _ ?_ ?_
        ·
          by_cases hμ : mode.verifiedChecks = true
          · rw [ite_eq_left hμ, ite_eq_left hμ]
            refine bind_congr_eq rfl fun c3 _ => ?_
            by_cases h3 : c3 = true
            · rw [ite_eq_left h3, ite_eq_left h3]
              refine ite_congr' (fun _ => ?_) (fun _ => rfl)
              refine bind_congr_eq h1 ?_
              intro b₁ _
              refine ite_congr' (fun _ => ?_) (fun _ => rfl)
              have h3c := iotaCertsFull_ren henv ih hpd
                (ty := cvj.type.instantiateLevelParams cvj.levelParams usj)
                (Sc.of_not_hasFvar htel₂)
                (args := major.getAppArgs)
                (fun x hx => hwmaj.getAppArgs x hx)
              rw [ren_eq_self_of_not_hasFvar htel₂] at h3c
              refine bind_congr_eq h3c ?_
              intro b₃ _
              refine ite_congr' (fun _ => ?_) (fun _ => rfl)
              have hidx := iotaIndexOk_ren henv ih hpd htel₂
                (mI := mI) (rP := rP) (cnP := cnP)
                (margs := major.getAppArgs) (idx := (e.getAppArgs.take mI).drop rP)
                (fun x hx => hwmaj.getAppArgs x hx)
                (fun x hx => hwe.getAppArgs x
                  (List.mem_of_mem_take (List.mem_of_mem_drop hx)))
              simp only [List.map_drop, List.map_take] at hidx
              exact hidx
            · rw [ite_eq_right h3, ite_eq_right h3]
          · rw [ite_eq_right hμ, ite_eq_right hμ]
        intro b₄ _
        refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
        have hrhs : ((rl.rhs.lamBody (rP + rl.nfields)).instantiateLevelParams cv.levelParams
            us).hasFvar = false := by
          obtain ⟨-, -, -, -, -, hrules⟩ := henv.consts _ (Env.find?_mem hfc)
          obtain ⟨hrf, -, -, -, -⟩ := hrules cv mI rP isK rules rfl rl
            (List.mem_of_find?_eq_some hrule)
          rw [hasFvar_instantiateLevelParams]
          exact Expr.hasFvar_lamBody _ hrf
        have hout : rl.iotaReduct cv.levelParams us rP
            ((List.map (ren ρ) e.getAppArgs).take rP ++
              (List.map (ren ρ) major.getAppArgs).drop cnP) =
            ren ρ (rl.iotaReduct cv.levelParams us rP
              (e.getAppArgs.take rP ++
                major.getAppArgs.drop cnP)) := by
          rw [RecRule.iotaReduct_eq_instSpine, RecRule.iotaReduct_eq_instSpine,
            ren_instSpine, ren_eq_self_of_not_hasFvar hrhs, List.map_append,
            List.map_take, List.map_drop]
          simp only [List.length_append, List.length_take, List.length_drop, List.length_map]
        rw [hout]
        rfl

theorem iotaRec_Sc (henv : EnvWF env) (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat}
    (hpd : Good ρ d dr) {e e'' : Expr} (h : iotaRec mode r env d e = .ok (some e''))
    (hw : Sc ρ d dr e) : Sc ρ d dr e'' :=
  ⟨iotaRec_WScoped henv ih.toScoped h hw.1,
    iotaRec_WScoped henv ih.toScoped (by rw [iotaRec_ren henv ih hpd hw, h]; rfl) hw.2⟩

/-! ## The body step lemmas -/

private theorem whnfCore_step (henv : EnvWF env)
    (ih : RenClaims r) : WhnfCoreRen (whnfCoreBody mode r env) := by
  intro c ρ d dr hpd e hw
  match e with
  | .bvar i => rfl
  | .sort u => rfl
  | .fvar idx ty =>
    rw [ren_fvar]
    simp only [whnfCoreBody, pure, Except.pure, map_ok, ren_fvar]
  | .forallE ty body => rfl
  | .lam ty body => rfl
  | .const n us => rfl
  | .lit l => rfl
  | .letE ty v body =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hw
    show whnfCoreBody mode r env c dr
        (.letE (ren ρ ty) (ren ρ v) (ren ρ body)) =
      (whnfCoreBody mode r env c d (.letE ty v body)).map
        (ren ρ)
    simp only [whnfCoreBody]
    have h := ih.whnfCore (c := c) hpd (Sc.instantiate1_gen hw.2.1 0 hw.2.2)
    rw [ren_instantiate1_gen] at h
    exact h
  | .app f a =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hw
    rw [ren_app]
    simp only [whnfCoreBody]
    refine bind_rel _ _ (ih.whnfCore hpd hw.1) ?_
    intro f' hf'
    have hwf' : Sc ρ d dr f' := ih.scCore hpd hf' hw.1
    have hiota : ∀ (f'' : Expr), Sc ρ d dr f'' →
        (iotaRec mode r env dr
            (.app (ren ρ f'') (ren ρ a)) >>= fun o =>
          match o with
          | some e'' => r.whnfCore c dr e''
          | none => pure (.app (ren ρ f'') (ren ρ a))) =
        ((iotaRec mode r env d (.app f'' a) >>= fun o =>
          match o with
          | some e'' => r.whnfCore c d e''
          | none => pure (.app f'' a)).map (ren ρ)) := by
      intro f'' hwf''
      have hwapp : Sc ρ d dr (Expr.app f'' a) := by
        simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj]; exact ⟨hwf'', hw.2⟩
      refine bind_rel _ _ (iotaRec_ren henv ih hpd hwapp) ?_
      intro o ho
      cases o with
      | none => rfl
      | some e'' =>
        exact ih.whnfCore hpd (iotaRec_Sc henv ih hpd ho hwapp)
    cases f' with
    | lam ty₁ body₁ =>
      simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwf'
      dsimp only [ren]
      have h := ih.whnfCore (c := c) hpd
        (Sc.instantiate1_gen hw.2 0 hwf'.2)
      rw [ren_instantiate1_gen] at h
      exact h
    | bvar i => exact hiota _ hwf'
    | fvar idx ty =>
      have h := hiota _ hwf'
      simp only [ren_fvar] at h ⊢
      exact h
    | sort u => exact hiota _ hwf'
    | const n' us => exact hiota _ hwf'
    | forallE ty' body' => exact hiota _ hwf'
    | letE ty' v' body' => exact hiota _ hwf'
    | lit l => exact hiota _ hwf'
    | proj s' i' e' => exact hiota _ hwf'
    | app f'' a'' => exact hiota _ hwf'
  | .proj sn i pe =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hw
    show whnfCoreBody mode r env c dr
        (.proj sn i (ren ρ pe)) =
      (whnfCoreBody mode r env c d (.proj sn i pe)).map
        (ren ρ)
    cases c
    · simp only [whnfCoreBody, Bool.false_eq_true, ↓reduceIte]
      refine bind_rel (ren ρ) _ (ih.whnf hpd hw) ?_
      intro e₂ he₂
      have hwe₂ : Sc ρ d dr e₂ := ih.scWhnf hpd he₂ hw
      rw [reduceProjCore_ren]
      cases ho : reduceProjCore mode env sn i e₂ with
      | none => rfl
      | some m =>
        simp only [Option.map_some]
        exact ih.whnfCore hpd (reduceProjCore_pres (Sc ρ d dr)
          (fun hx => hx.getAppArgs) (fun hl => litProj?_Sc hl) ho hwe₂)
    · simp only [whnfCoreBody, ↓reduceIte]
      refine bind_rel (ren ρ) _ (ih.whnfCore hpd hw) ?_
      intro e₂ he₂
      have hwe₂ : Sc ρ d dr e₂ := ih.scCore hpd he₂ hw
      rw [reduceProjCore_ren]
      cases ho : reduceProjCore mode env sn i e₂ with
      | none => rfl
      | some m =>
        simp only [Option.map_some]
        exact ih.whnfCore hpd (reduceProjCore_pres (Sc ρ d dr)
          (fun hx => hx.getAppArgs) (fun hl => litProj?_Sc hl) ho hwe₂)

/-- `recEtaPartial` reads the head constant and the spine length, both
unchanged by the renaming. -/
private theorem recEtaPartial_ren {env : Env} (ρ : Nat → Nat) (e : Expr) :
    recEtaPartial env (ren ρ e) = recEtaPartial env e := by
  unfold recEtaPartial
  rw [getAppFn_ren, getAppArgs_ren, List.length_map]
  generalize e.getAppFn = f
  cases f <;> try rfl

private theorem recEtaTele_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} :
    ∀ (k d dr : Nat) {f T : Expr}, Good ρ d dr → Sc ρ d dr f → Sc ρ d dr T →
      recEtaTele mode r env k dr (ren ρ f) (ren ρ T) =
        (recEtaTele mode r env k d f T).map (Option.map (ren ρ))
  | 0, d, dr, f, T, hpd, hwf, hwT => by
    simp only [recEtaTele]
    refine bind_rel _ _ (iotaRec_ren henv ih hpd hwf) ?_
    intro o ho
    cases o with
    | none => rfl
    | some e =>
      have hwe : Sc ρ d dr e := iotaRec_Sc henv ih hpd ho hwf
      dsimp only [Option.map]
      by_cases hv : mode.verifiedChecks = true
      · simp only [hv, ↓reduceIte]
        refine bind_rel _ _ (ih.infer hpd hwe) ?_
        intro te hte
        have hwte : Sc ρ d dr te := ih.scInfer hpd hte hwe
        refine bind_rel_eq _ (ih.defeq hpd hwte hwT) ?_
        intro v _
        cases v <;> rfl
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        rfl
  | k + 1, d, dr, f, T, hpd, hwf, hwT => by
    simp only [recEtaTele]
    refine bind_rel _ _ (ih.whnf hpd hwT) ?_
    intro w hw
    have hwW := ih.scWhnf hpd hw hwT
    cases w with
    | forallE dom body =>
      simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwW
      simp only [ren]
      have h := recEtaTele_ren henv ih k (d + 1) (dr + 1) hpd.succ
        (show Sc ρ (d + 1) (dr + 1) (Expr.app f (.fvar d dom)) from sc_app.2 ⟨hwf.succ, Sc.fresh hpd hwW.1⟩)
        (Sc.instantiate1 hpd hwW.1 0 hwW.2)
      rw [ren_instantiate1 hpd, ren_app, ren_fvar_ge hpd] at h
      refine bind_rel _ _ h ?_
      intro o _
      cases o with
      | none => rfl
      | some e =>
        show pure _ = Except.map _ (pure _)
        rw [← ren_abstract1 hpd]; rfl
    | fvar i ty =>
      rfl
    | _ => rfl

theorem recEtaTele_Sc (henv : EnvWF env) (ih : RenClaims r) {ρ : Nat → Nat} {k d dr : Nat}
    (hpd : Good ρ d dr) {f T e : Expr} (h : recEtaTele mode r env k d f T = .ok (some e))
    (hf : Sc ρ d dr f) (hT : Sc ρ d dr T) : Sc ρ d dr e :=
  ⟨recEtaTele_WScoped henv ih.toScoped k d h hf.1 hT.1,
    recEtaTele_WScoped henv ih.toScoped k dr
      (by rw [recEtaTele_ren henv ih k d dr hpd hf hT, h]; rfl) hf.2 hT.2⟩

private theorem recEtaCert_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {a b : Expr}
    (hwa : Sc ρ d dr a) (hwb : Sc ρ d dr b) :
    recEtaCert mode r env dr (ren ρ a) (ren ρ b) =
      recEtaCert mode r env d a b := by
  simp only [recEtaCert]
  rw [ioNeutral_ren, recEtaPartial_ren]
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  cases recEtaPartial env b with
  | none => rfl
  | some k =>
  dsimp only
  refine bind_congr _ (ih.inferIO hpd hwb) ?_
  intro tb htb
  have hwtb : Sc ρ d dr tb := ih.scIO hpd htb hwb
  refine bind_congr _ (recEtaTele_ren henv ih k d dr hpd hwb hwtb) ?_
  intro o ho
  cases o with
  | none => rfl
  | some lam => exact ih.defeq hpd hwa (recEtaTele_Sc henv ih hpd ho hwb hwtb)

private theorem stuckIrrel_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {a b : Expr}
    (hwa : Sc ρ d dr a) (hwb : Sc ρ d dr b) :
    stuckIrrel mode r env dr (ren ρ a) (ren ρ b) =
      stuckIrrel mode r env d a b := by
  simp only [stuckIrrel]
  refine bind_congr_eq (recEtaCert_ren henv ih hpd hwa hwb) ?_
  intro b₁ _
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine bind_congr_eq (recEtaCert_ren henv ih hpd hwb hwa) ?_
  intro b₂ _
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine bind_congr_eq (structEtaCert_ren henv ih hpd hwa hwb) ?_
  intro b₃ _
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine bind_congr_eq (structEtaCert_ren henv ih hpd hwb hwa) ?_
  intro b₄ _
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine bind_congr_eq (structUnitCert_ren henv ih hpd hwa hwb) ?_
  intro b₅ _
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  exact proofIrrel_ren henv ih hpd hwa hwb

theorem whnfLoop_ren (henv : EnvWF env)
    (ih : RenClaims r) :
    ∀ (n : Nat) {ρ : Nat → Nat} {d dr : Nat}, Good ρ d dr → ∀ {e : Expr}, Sc ρ d dr e →
      whnfLoop r env dr n (ren ρ e) =
        (whnfLoop r env d n e).map (ren ρ) := by
  intro n
  induction n with
  | zero => intro ρ d dr hpd e hw; rfl
  | succ n ihN =>
  intro ρ d dr hpd e hw
  simp only [whnfLoop, whnfStep]
  refine bind_rel _ _ (ih.whnfCore hpd hw) ?_
  intro e₁ he₁
  have hwe₁ : Sc ρ d dr e₁ := ih.scCore hpd he₁ hw
  refine bind_rel _ _ (reduceNat_ren henv ih hpd hwe₁) ?_
  intro o ho
  cases o with
  | some e₂ =>
    simp only [Option.map_some]
    have hwe₂ : Sc ρ d dr e₂ := by
      rcases reduceNat_inv ho with ⟨k, rfl⟩ | ⟨bn, rfl⟩ <;>
        exact Sc.of_not_hasFvar rfl
    rw [isLit_ren]
    by_cases hl : e₂.isLit = true
    · rw [ite_eq_left hl, ite_eq_left hl]; rfl
    · rw [ite_eq_right hl, ite_eq_right hl]; exact ihN hpd hwe₂
  | none =>
    rw [unfoldDefinition_ren henv]
    cases hu : unfoldDefinition env e₁ with
    | none => rfl
    | some e₂ =>
      simp only [Option.map_some]
      exact ihN hpd (unfoldDefinition_Sc henv hu hwe₁)

private theorem whnf_step (henv : EnvWF env)
    (ih : RenClaims r) : ExprRen (whnfBody r env) := by
  intro ρ d dr hpd e hw
  exact whnfLoop_ren henv ih whnfLoopFuel hpd hw

private theorem infer_step (henv : EnvWF env)
    (ih : RenClaims r) : ExprRen (inferBody r env) := by
  intro ρ d dr hpd e hw
  match e with
  | .bvar i => rfl
  | .letE ty v body =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hw
    show inferBody r env dr
        (.letE (ren ρ ty) (ren ρ v) (ren ρ body)) =
      (inferBody r env d (.letE ty v body)).map
        (ren ρ)
    simp only [inferBody]
    refine bind_rel (ren ρ) _ (ih.infer hpd hw.1) ?_
    intro tty htty
    have hwtty : Sc ρ d dr tty := ih.scInfer hpd htty hw.1
    refine bind_rel_eq _ (ensureSort_ren henv ih hpd hwtty) ?_
    intro u _
    refine bind_rel (ren ρ) _ (ih.infer hpd hw.2.1) ?_
    intro tv htv
    have hwtv : Sc ρ d dr tv := ih.scInfer hpd htv hw.2.1
    refine bind_rel_eq _ (ih.defeq hpd hwtv hw.1) ?_
    intro bb _
    refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
    have h := ih.infer hpd (Sc.instantiate1_gen hw.2.1 0 hw.2.2)
    rw [ren_instantiate1_gen] at h
    exact h
  | .sort u => rfl
  | .lit (.natVal n) =>
    show inferBody r env dr (.lit (.natVal n)) =
      (inferBody r env d (.lit (.natVal n))).map
        (ren ρ)
    simp only [inferBody]
    exact ite_rel _ (fun _ => rfl) (fun _ => rfl)
  | .lit (.strVal str) =>
    show inferBody r env dr (.lit (.strVal str)) =
      (inferBody r env d (.lit (.strVal str))).map
        (ren ρ)
    simp only [inferBody]
    exact ite_rel _ (fun _ => rfl) (fun _ => rfl)
  | .lit (.byteArrayVal b) =>
    show inferBody r env dr (.lit (.byteArrayVal b)) =
      (inferBody r env d (.lit (.byteArrayVal b))).map
        (ren ρ)
    simp only [inferBody]
    exact ite_rel _ (fun _ => rfl) (fun _ => rfl)
  | .fvar idx ty =>
    have hw := sc_fvar.1 hw
    rw [ren_fvar]
    simp only [inferBody]
    rw [ite_eq_left hw.1.2, ite_eq_left hw.1.1]
    rfl
  | .const n us =>
    show inferBody r env dr (.const n us) =
      (inferBody r env d (.const n us)).map (ren ρ)
    simp only [inferBody]
    cases hf : env.find? n with
    | none => rfl
    | some ci =>
      dsimp only
      refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
      have hty : (ci.toConstantVal.type.instantiateLevelParams
          ci.toConstantVal.levelParams us).hasFvar = false := by
        rw [hasFvar_instantiateLevelParams]
        exact (henv.consts _ (Env.find?_mem hf)).1
      simp only [pure, Except.pure, map_ok,
        ren_eq_self_of_not_hasFvar hty]
  | .forallE ty body =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hw
    show inferBody r env dr
        (.forallE (ren ρ ty) (ren ρ body)) =
      (inferBody r env d (.forallE ty body)).map
        (ren ρ)
    simp only [inferBody]
    refine bind_rel _ _ (ih.infer hpd hw.1) ?_
    intro tty htty
    refine bind_rel _ _
      (ih.whnf hpd (ih.scInfer hpd htty hw.1)) ?_
    intro w _
    cases w <;> try rfl
    case sort u =>
    have hwo : Sc ρ (d + 1) (dr + 1) (body.instantiate1 (.fvar d ty)) :=
      Sc.instantiate1 hpd hw.1 0 hw.2
    have hbody := ih.infer (ρ := ρ) (d := d + 1) (dr := dr + 1) hpd.succ hwo
    rw [ren_instantiate1 hpd] at hbody
    refine bind_rel _ _ hbody ?_
    intro bt hbt
    have hwbt : Sc ρ (d + 1) (dr + 1) bt :=
      ih.scInfer hpd.succ hbt hwo
    refine bind_rel_eq _ (ensureSort_ren henv ih (ρ := ρ) (d := d + 1) (dr := dr + 1) hpd.succ hwbt) ?_
    intro v _
    rfl
  | .lam ty body =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hw
    show inferBody r env dr
        (.lam (ren ρ ty) (ren ρ body)) =
      (inferBody r env d (.lam ty body)).map
        (ren ρ)
    simp only [inferBody]
    refine bind_rel _ _ (ih.infer hpd hw.1) ?_
    intro tty htty
    refine bind_rel _ _
      (ih.whnf hpd (ih.scInfer hpd htty hw.1)) ?_
    intro w _
    cases w <;> try rfl
    case sort u =>
    have hwo : Sc ρ (d + 1) (dr + 1) (body.instantiate1 (.fvar d ty)) :=
      Sc.instantiate1 hpd hw.1 0 hw.2
    have hbody := ih.infer (ρ := ρ) (d := d + 1) (dr := dr + 1) hpd.succ hwo
    rw [ren_instantiate1 hpd] at hbody
    refine bind_rel _ _ hbody ?_
    intro bt hbt
    have hwbt : Sc ρ (d + 1) (dr + 1) bt :=
      ih.scInfer hpd.succ hbt hwo
    show pure _ = Except.map _ (pure _)
    rw [← ren_abstract1 hpd]; rfl
  | .app f a =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hw
    rw [ren_app]
    simp only [inferBody]
    refine bind_rel _ _ (ih.infer hpd hw.1) ?_
    intro tf htf
    refine bind_rel _ _
      (ih.whnf hpd (ih.scInfer hpd htf hw.1)) ?_
    intro w hww
    cases w <;> try rfl
    case forallE ty' body' =>
    have hwPi : Sc ρ d dr (Expr.forallE ty' body') :=
      ih.scWhnf hpd hww (ih.scInfer hpd htf hw.1)
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwPi
    refine bind_rel _ _ (ih.infer hpd hw.2) ?_
    intro ta hta
    have hdeq : defeqArg r dr (ren ρ a)
        (ren ρ ta) (ren ρ ty') =
        defeqArg r d a ta ty' := by
      unfold defeqArg
      rw [isEagerReduce_ren]
      split
      · exact ih.defeqE hpd (ih.scInfer hpd hta hw.2) hwPi.1
      · exact ih.defeq hpd (ih.scInfer hpd hta hw.2) hwPi.1
    refine bind_rel_eq _ hdeq ?_
    intro bb _
    refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
    rw [← ren_instantiate1_gen]
    rfl
  | .proj sn i pe =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hw
    show inferBody r env dr
        (.proj sn i (ren ρ pe)) =
      (inferBody r env d (.proj sn i pe)).map
        (ren ρ)
    simp only [inferBody]
    refine bind_rel _ _ (ih.infer hpd hw) ?_
    intro te hte
    refine bind_rel _ _
      (ih.whnf hpd (ih.scInfer hpd hte hw)) ?_
    intro w hww
    rw [getAppFn_ren]
    cases hfn : w.getAppFn <;> try rfl
    case const T us₂ =>
    simp only [ren]
    cases hfp : env.findProj? T i with
    | none => rfl
    | some entry =>
      dsimp only
      simp only [getAppArgs_ren, List.length_map]
      refine ite_rel _ (fun hc => ?_) (fun _ => rfl)
      obtain ⟨-, hlen, -⟩ := hc
      have hsh := typeAt_ren (ρ := ρ) henv hfp us₂ hlen pe
      generalize checkProjGuard r.inferIO r.whnf env entry us₂ = g
      cases g with
      | error _ => rfl
      | ok _ =>
        rw [← hsh]
        rfl

/-- The io body commutes with the renaming: `infer_step`'s
walk at the io grade.  Its record is the one the io body recurses over
(the knot's io view), whose `infer` slot is the io slot. -/
private theorem inferIO_step (henv : EnvWF env)
    (ih : RenClaims r) : ExprRen (inferBodyIO r env) := by
  intro ρ d dr hpd e hw
  match e with
  | .bvar i => rfl
  | .letE ty v body =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hw
    show inferBodyIO r env dr
        (.letE (ren ρ ty) (ren ρ v) (ren ρ body)) =
      (inferBodyIO r env d (.letE ty v body)).map
        (ren ρ)
    simp only [inferBodyIO]
    have h := ih.infer hpd (Sc.instantiate1_gen hw.2.1 0 hw.2.2)
    rw [ren_instantiate1_gen] at h
    exact h
  | .sort u => rfl
  | .lit (.natVal n) =>
    show inferBodyIO r env dr (.lit (.natVal n)) =
      (inferBodyIO r env d (.lit (.natVal n))).map
        (ren ρ)
    simp only [inferBodyIO]
    exact ite_rel _ (fun _ => rfl) (fun _ => rfl)
  | .lit (.strVal str) =>
    show inferBodyIO r env dr (.lit (.strVal str)) =
      (inferBodyIO r env d (.lit (.strVal str))).map
        (ren ρ)
    simp only [inferBodyIO]
    exact ite_rel _ (fun _ => rfl) (fun _ => rfl)
  | .lit (.byteArrayVal b) =>
    show inferBodyIO r env dr (.lit (.byteArrayVal b)) =
      (inferBodyIO r env d (.lit (.byteArrayVal b))).map
        (ren ρ)
    simp only [inferBodyIO]
    exact ite_rel _ (fun _ => rfl) (fun _ => rfl)
  | .fvar idx ty =>
    have hw := sc_fvar.1 hw
    rw [ren_fvar]
    simp only [inferBodyIO]
    rw [ite_eq_left hw.1.2, ite_eq_left hw.1.1]
    rfl
  | .const n us =>
    show inferBodyIO r env dr (.const n us) =
      (inferBodyIO r env d (.const n us)).map (ren ρ)
    simp only [inferBodyIO]
    cases hf : env.find? n with
    | none => rfl
    | some ci =>
      dsimp only
      refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
      have hty : (ci.toConstantVal.type.instantiateLevelParams
          ci.toConstantVal.levelParams us).hasFvar = false := by
        rw [hasFvar_instantiateLevelParams]
        exact (henv.consts _ (Env.find?_mem hf)).1
      simp only [pure, Except.pure, map_ok,
        ren_eq_self_of_not_hasFvar hty]
  | .forallE ty body =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hw
    show inferBodyIO r env dr
        (.forallE (ren ρ ty) (ren ρ body)) =
      (inferBodyIO r env d (.forallE ty body)).map
        (ren ρ)
    simp only [inferBodyIO]
    refine bind_rel _ _ (ih.infer hpd hw.1) ?_
    intro tty htty
    refine bind_rel _ _
      (ih.whnf hpd (ih.scInfer hpd htty hw.1)) ?_
    intro w _
    cases w <;> try rfl
    case sort u =>
    have hwo : Sc ρ (d + 1) (dr + 1) (body.instantiate1 (.fvar d ty)) :=
      Sc.instantiate1 hpd hw.1 0 hw.2
    have hbody := ih.infer (ρ := ρ) (d := d + 1) (dr := dr + 1) hpd.succ hwo
    rw [ren_instantiate1 hpd] at hbody
    refine bind_rel _ _ hbody ?_
    intro bt hbt
    have hwbt : Sc ρ (d + 1) (dr + 1) bt :=
      ih.scInfer hpd.succ hbt hwo
    refine bind_rel_eq _ (ensureSort_ren henv ih (ρ := ρ) (d := d + 1) (dr := dr + 1) hpd.succ hwbt) ?_
    intro v _
    rfl
  | .lam ty body =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hw
    show inferBodyIO r env dr
        (.lam (ren ρ ty) (ren ρ body)) =
      (inferBodyIO r env d (.lam ty body)).map
        (ren ρ)
    simp only [inferBodyIO]
    have hwo : Sc ρ (d + 1) (dr + 1) (body.instantiate1 (.fvar d ty)) :=
      Sc.instantiate1 hpd hw.1 0 hw.2
    have hbody := ih.infer (ρ := ρ) (d := d + 1) (dr := dr + 1) hpd.succ hwo
    rw [ren_instantiate1 hpd] at hbody
    refine bind_rel _ _ hbody ?_
    intro bt hbt
    have hwbt : Sc ρ (d + 1) (dr + 1) bt :=
      ih.scInfer hpd.succ hbt hwo
    show pure _ = Except.map _ (pure _)
    rw [← ren_abstract1 hpd]; rfl
  | .app f a =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hw
    rw [ren_app]
    simp only [inferBodyIO]
    refine bind_rel _ _ (ih.infer hpd hw.1) ?_
    intro tf htf
    refine bind_rel _ _
      (ih.whnf hpd (ih.scInfer hpd htf hw.1)) ?_
    intro w hww
    cases w <;> try rfl
    case forallE ty' body' =>
    have hwPi : Sc ρ d dr (Expr.forallE ty' body') :=
      ih.scWhnf hpd hww (ih.scInfer hpd htf hw.1)
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwPi
    dsimp only [ren]
    simp only [pure, Except.pure, map_ok]
    rw [← ren_instantiate1_gen]
  | .proj sn i pe =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hw
    show inferBodyIO r env dr
        (.proj sn i (ren ρ pe)) =
      (inferBodyIO r env d (.proj sn i pe)).map
        (ren ρ)
    simp only [inferBodyIO]
    refine bind_rel _ _ (ih.infer hpd hw) ?_
    intro te hte
    refine bind_rel _ _
      (ih.whnf hpd (ih.scInfer hpd hte hw)) ?_
    intro w hww
    rw [getAppFn_ren]
    cases hfn : w.getAppFn <;> try rfl
    case const T us₂ =>
    simp only [ren]
    cases hfp : env.findProj? T i with
    | none => rfl
    | some entry =>
      dsimp only
      simp only [getAppArgs_ren, List.length_map]
      refine ite_rel _ (fun hc => ?_) (fun _ => rfl)
      obtain ⟨-, hlen, -⟩ := hc
      have hsh := typeAt_ren (ρ := ρ) henv hfp us₂ hlen pe
      generalize checkProjGuard r.infer r.whnf env entry us₂ = g
      cases g with
      | error _ => rfl
      | ok _ =>
        rw [← hsh]
        rfl

/-- The constructor shortcut's target is read off a closed term, which
the renaming fixes. -/
private theorem ctorTarget_ren {ρ : Nat → Nat} {e : Expr} :
    ctorTarget env (ren ρ e) = ctorTarget env e := by
  unfold ctorTarget
  rw [hasFvar_ren]
  cases h : e.hasFvar
  · rw [ren_eq_self_of_not_hasFvar h]
  · rfl

private theorem ctorTargetFor_ren {ρ : Nat → Nat} {eager : Bool} {o e : Expr} :
    ctorTargetFor env eager (ren ρ o) (ren ρ e) = ctorTargetFor env eager o e := by
  unfold ctorTargetFor
  rw [hasFvar_ren, ctorTarget_ren]

/-- A head normal form's head against a constructor ignores the renaming
(the head is read only when it is a constant). -/
private theorem ctorHeadAgainst_ren {ρ : Nat → Nat} {c : Name} {w : Expr} :
    ctorHeadAgainst env c (ren ρ w) = ctorHeadAgainst env c w := by
  unfold ctorHeadAgainst
  rw [getAppFn_ren]
  generalize w.getAppFn = f
  cases f <;> try rfl

/-- A lazy-delta step's outcome under a map of its pair. -/
private def DeltaStep.mapE (σ : Expr → Expr) : DeltaStep → DeltaStep
  | .cont a b => .cont (σ a) (σ b)
  | .eq => .eq
  | .diff => .diff
  | .unknown => .unknown

/-- The lazy-delta loop's outcome under a map of its stuck pair. -/
private def LazyRes.mapE (σ : Expr → Expr) : LazyRes → LazyRes
  | .verdict v => .verdict v
  | .unknown a b => .unknown (σ a) (σ b)

private theorem headIsProj_ren {ρ : Nat → Nat} {e : Expr} :
    (ren ρ e).headIsProj = e.headIsProj := by
  unfold Expr.headIsProj
  rw [getAppFn_ren]
  cases e.getAppFn <;> first | rfl | (rw [ren_fvar]; done) | (rw [ren_fvar]; rfl)

private theorem isNatZero_ren {ρ : Nat → Nat} {e : Expr} :
    (ren ρ e).isNatZero = e.isNatZero := by
  cases e <;> first | rfl | (rw [ren_fvar]; done) | (rw [ren_fvar]; rfl)

private theorem natPred?_ren {ρ : Nat → Nat} {e : Expr} :
    (ren ρ e).natPred? = e.natPred?.map (ren ρ) := by
  match e with
  | .lit (.natVal 0) => rfl
  | .lit (.natVal (n + 1)) => rfl
  | .lit (.strVal _) | .lit (.byteArrayVal _) => rfl
  | .app (.const c []) x =>
    simp only [ren, Expr.natPred?]
    split <;> rfl
  | .app (.const c (u :: us)) x => rfl
  | .app (.fvar i t) x =>
    rfl
  | .app (.bvar _) _ | .app (.sort _) _ | .app (.app _ _) _ | .app (.lam _ _) _
  | .app (.forallE _ _) _ | .app (.letE _ _ _) _ | .app (.lit _) _
  | .app (.proj _ _ _) _ => rfl
  | .bvar _ | .sort _ | .const _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _
  | .proj _ _ _ => rfl
  | .fvar i t =>
    rfl

theorem natPred?_Sc {ρ : Nat → Nat} {d dr : Nat} {e x : Expr} (h : e.natPred? = some x)
    (hw : Sc ρ d dr e) : Sc ρ d dr x :=
  ⟨natPred?_WScoped h hw.1, natPred?_WScoped (by rw [natPred?_ren, h]; rfl) hw.2⟩

/-- The innermost level of `defeqBinders` is unchanged by the renaming. -/
private theorem defeqBindersInner_ren (_henv : EnvWF env)
    (ih : RenClaims r) (lam : Bool) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {b₁ b₂ : Expr}
    (hw₁ : Sc ρ (d + 1) (dr + 1) b₁) (hw₂ : Sc ρ (d + 1) (dr + 1) b₂) :
    defeqBindersInner mode r lam dr (ren ρ b₁)
        (ren ρ b₂) =
      defeqBindersInner mode r lam d b₁ b₂ := by
  simp only [defeqBindersInner]
  refine bind_congr_eq (ih.defeq (ρ := ρ) (d := d + 1) (dr := dr + 1) hpd.succ hw₁ hw₂) ?_
  intro bb _
  refine ite_congr' (fun _ => ?_) (fun _ => rfl)
  refine ite_congr' (fun _ => ?_) (fun _ => rfl)
  refine bind_congr _ (ih.infer (ρ := ρ) (d := d + 1) (dr := dr + 1) hpd.succ hw₁) ?_
  intro t₁ ht₁
  refine bind_congr _ (ih.infer (ρ := ρ) (d := d + 1) (dr := dr + 1) hpd.succ hw₂) ?_
  intro t₂ ht₂
  refine bind_congr_eq (ih.defeq (ρ := ρ) (d := d + 1) (dr := dr + 1) hpd.succ
    (ih.scInfer hpd.succ ht₁ hw₁) (ih.scInfer hpd.succ ht₂ hw₂)) ?_
  intro _ _
  rfl

private theorem binderPair?_ren {ρ : Nat → Nat} (lam : Bool) (B₁ B₂ : Expr) :
    Expr.binderPair? lam (ren ρ B₁) (ren ρ B₂) =
      (Expr.binderPair? lam B₁ B₂).map fun q =>
        (ren ρ q.1, ren ρ q.2.1, ren ρ q.2.2.1, ren ρ q.2.2.2) := by
  cases lam <;> cases B₁ <;> cases B₂ <;> (try rw [ren_fvar]) <;> (try rw [ren_fvar]) <;>
    simp [ren, Expr.binderPair?]

/-- A binder of either kind is well scoped iff its parts are. -/
private theorem Sc_binderOf {ρ : Nat → Nat} {d dr : Nat} {lam : Bool} {t b : Expr}
    (h : Sc ρ d dr (Expr.binderOf lam t b)) : Sc ρ d dr t ∧ Sc ρ d dr b := by
  cases lam
  · exact sc_forallE.1 h
  · exact sc_lam.1 h

/-- One level's domain comparison is unchanged by the renaming. -/
private theorem defeqDomain_ren (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr)
    {fvs : List Expr} {ty₁ ty₂ dom₂ : Expr} (hfv : ∀ v ∈ fvs, Sc ρ d dr v)
    (hwt₁ : Sc ρ d dr ty₁) (hwd : Sc ρ d dr dom₂) :
    defeqDomain r dr (fvs.map (ren ρ)) (ren ρ ty₁)
        (ren ρ ty₂) (ren ρ dom₂) =
      defeqDomain r d fvs ty₁ ty₂ dom₂ := by
  unfold defeqDomain
  rw [ren_beq hpd]
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  rw [← ren_instantiateList]
  exact ih.defeq hpd (Sc.instantiateList hfv 0 hwt₁) hwd

/-- The binder-telescope comparison is unchanged by the renaming (by induction on
its descent budget). -/
private theorem defeqBinders_ren (henv : EnvWF env)
    (ih : RenClaims r) (lam : Bool) :
    ∀ (k : Nat) {ρ : Nat → Nat} {d dr : Nat}, Good ρ d dr → ∀ {fvs : List Expr} {ty₁ body₁ ty₂ body₂ : Expr},
      (∀ v ∈ fvs, Sc ρ d dr v) →
      Sc ρ d dr ty₁ → Sc ρ d dr body₁ → Sc ρ d dr ty₂ → Sc ρ d dr body₂ →
      defeqBinders mode r lam k dr (fvs.map (ren ρ))
          (ren ρ ty₁) (ren ρ body₁) (ren ρ ty₂) (ren ρ body₂) =
        defeqBinders mode r lam k d fvs ty₁ body₁ ty₂ body₂
  | k, ρ, d, dr, hpd, fvs, ty₁, body₁, ty₂, body₂, hfv, hwt₁, hwb₁, hwt₂, hwb₂ => by
    rw [defeqBinders.eq_def, defeqBinders.eq_def]
    dsimp only
    have hD₂ : Sc ρ d dr (ty₂.instantiateList fvs) := Sc.instantiateList hfv 0 hwt₂
    rw [← ren_instantiateList, defeqDomain_ren ih hpd hfv hwt₁ hD₂]
    refine bind_congr_eq rfl ?_
    intro bb _
    refine ite_congr' (fun _ => ?_) (fun _ => rfl)
    have hfv' : ∀ v ∈ Expr.fvar d (ty₂.instantiateList fvs) :: fvs, Sc ρ (d + 1) (dr + 1) v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Sc.fresh hpd hD₂
      · exact (hfv v hv).succ
    have hmap : Expr.fvar dr (ren ρ (ty₂.instantiateList fvs)) :: fvs.map (ren ρ) =
        (Expr.fvar d (ty₂.instantiateList fvs) :: fvs).map (ren ρ) := by
      rw [List.map_cons, ren_fvar_ge hpd]
    rw [hmap, binderPair?_ren]
    cases hlp : Expr.binderPair? lam body₁ body₂ with
    | none =>
      rw [← ren_instantiateList, ← ren_instantiateList]
      cases k <;> exact defeqBindersInner_ren henv ih lam hpd
        (Sc.instantiateList hfv' 0 hwb₁.succ)
        (Sc.instantiateList hfv' 0 hwb₂.succ)
    | some q =>
      obtain ⟨t₁, b₁, t₂, b₂⟩ := q
      cases k with
      | zero =>
        rw [← ren_instantiateList, ← ren_instantiateList]
        exact defeqBindersInner_ren henv ih lam hpd
          (Sc.instantiateList hfv' 0 hwb₁.succ)
          (Sc.instantiateList hfv' 0 hwb₂.succ)
      | succ k =>
        obtain ⟨rfl, rfl⟩ := Expr.binderPair?_some hlp
        obtain ⟨h₁, h₂⟩ := Sc_binderOf hwb₁
        obtain ⟨h₃, h₄⟩ := Sc_binderOf hwb₂
        dsimp only [Option.map_some]
        exact defeqBinders_ren henv ih lam k hpd.succ hfv'
          h₁.succ h₂.succ
          h₃.succ h₄.succ

/-- The easy cases are unchanged by the renaming. -/
private theorem quickDefEq_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {a b : Expr}
    (hwa : Sc ρ d dr a) (hwb : Sc ρ d dr b) :
    quickDefEq mode r dr (ren ρ a) (ren ρ b) =
      quickDefEq mode r d a b := by
  unfold quickDefEq
  rw [ren_beq hpd]
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  cases a <;> cases b <;>
    first
    | rfl
    | (simp only [ren_fvar]; done)
    | (simp only [ren_fvar]; rfl)
    | skip
  case forallE.forallE ty₁ body₁ ty₂ body₂ =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwa hwb
    simp only [ren]
    have h := defeqBinders_ren (mode := mode) henv ih false bindersFuel hpd (fvs := []) (by simp)
      hwa.1 hwa.2 hwb.1 hwb.2
    simp only [List.map_nil] at h
    rw [h]
  case lam.lam ty₁ body₁ ty₂ body₂ =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwa hwb
    simp only [ren]
    have h := defeqBinders_ren (mode := mode) henv ih true bindersFuel hpd (fvs := []) (by simp)
      hwa.1 hwa.2 hwb.1 hwb.2
    simp only [List.map_nil] at h
    rw [h]

/-- Offsets are unchanged by the renaming. -/
private theorem defeqOffset_ren
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {a b : Expr}
    (hwa : Sc ρ d dr a) (hwb : Sc ρ d dr b) :
    defeqOffset r dr (ren ρ a) (ren ρ b) =
      defeqOffset r d a b := by
  unfold defeqOffset
  rw [isNatZero_ren, isNatZero_ren, isLit_ren, isLit_ren,
    natPred?_ren, natPred?_ren]
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  cases hx : a.natPred? <;> cases hy : b.natPred? <;> try rfl
  rename_i x y
  simp only [Option.map_some]
  refine bind_congr_eq (ih.defeq hpd (natPred?_Sc hx hwa)
    (natPred?_Sc hy hwb)) ?_
  intro v _
  rfl

private theorem tryUnfoldProjApp_ren
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {e : Expr}
    (hw : Sc ρ d dr e) :
    tryUnfoldProjApp r dr (ren ρ e) =
      (tryUnfoldProjApp r d e).map (Option.map (ren ρ)) := by
  unfold tryUnfoldProjApp
  rw [headIsProj_ren]
  refine ite_rel _ (fun _ => ?_) (fun _ => rfl)
  refine bind_rel (ren ρ) _ (ih.whnfCore hpd hw) ?_
  intro e' _
  rw [ren_beq hpd]
  exact ite_rel _ (fun _ => rfl) (fun _ => rfl)

/-- The end of a step commutes with the renaming. -/
private theorem deltaQuick_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {a b : Expr}
    (hwa : Sc ρ d dr a) (hwb : Sc ρ d dr b) :
    deltaQuick mode r dr (ren ρ a) (ren ρ b) =
      (deltaQuick mode r d a b).map (DeltaStep.mapE (ren ρ)) := by
  unfold deltaQuick
  refine bind_rel_eq _ (quickDefEq_ren henv ih hpd hwa hwb) ?_
  intro o _
  match o with
  | none => rfl
  | some true => rfl
  | some false => rfl

/-- The old rule's expansion reads the shapes the renaming keeps. -/
theorem strOfListExpand_ren {ρ : Nat → Nat} (a b : Expr) :
    strOfListExpand env (ren ρ a) (ren ρ b) = strOfListExpand env a b := by
  cases a with
  | lit l =>
    cases l with
    | strVal s =>
      cases b with
      | app f t =>
        cases f with
        | const c us => cases us <;> simp [ren, strOfListExpand]
        | fvar i ty => simp [ren, strOfListExpand]
        | _ => simp [ren, strOfListExpand]
      | fvar i ty => simp [ren, strOfListExpand]
      | _ => simp [ren, strOfListExpand]
    | _ => simp [ren, strOfListExpand]
  | fvar i ty => simp [ren, strOfListExpand]
  | _ => simp [ren, strOfListExpand]

/-- The scoping of the step's and the loop's pairs. -/
private theorem lazyDeltaStep_Sc (henv : EnvWF env) (ih : RenClaims r)
    {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {a b a' b' : Expr}
    (h : lazyDeltaStep mode r env d a b = .ok (.cont a' b'))
    (hwa : Sc ρ d dr a) (hwb : Sc ρ d dr b) : Sc ρ d dr a' ∧ Sc ρ d dr b' :=
  lazyDeltaStep_pres (Sc ρ d dr) (fun hu hx => unfoldDefinition_Sc henv hu hx)
    (fun hc hx => ih.scCore hpd hc hx)
    (fun s => Sc.of_not_hasFvar (strLitOfList_hasFvar s)) h hwa hwb

private theorem lazyDeltaReduction_Sc (henv : EnvWF env) (ih : RenClaims r)
    {ρ : Nat → Nat} {d dr n : Nat} (hpd : Good ρ d dr) {a b a₁ b₁ : Expr}
    (h : lazyDeltaReduction mode eager r env d n a b = .ok (.unknown a₁ b₁))
    (hwa : Sc ρ d dr a) (hwb : Sc ρ d dr b) : Sc ρ d dr a₁ ∧ Sc ρ d dr b₁ :=
  lazyDeltaReduction_pres (Sc ρ d dr) (fun hu hx => unfoldDefinition_Sc henv hu hx)
    (fun hc hx => ih.scCore hpd hc hx)
    (fun s => Sc.of_not_hasFvar (strLitOfList_hasFvar s)) n h hwa hwb

/-- One unfolding put through the cheap `whnfCore`, then the step's end,
commutes with the renaming. -/
private theorem unfoldQuickL_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {a b : Expr}
    (hwa : Sc ρ d dr a) (hwb : Sc ρ d dr b) :
    (match unfoldDefinition env (ren ρ a) with
      | some a₂ => do
        let a₃ ← r.whnfCore true dr a₂
        deltaQuick mode r dr a₃ (ren ρ b)
      | none => pure .unknown) =
    (match unfoldDefinition env a with
      | some a₂ => do
        let a₃ ← r.whnfCore true d a₂
        deltaQuick mode r d a₃ b
      | none => pure .unknown).map (DeltaStep.mapE (ren ρ)) := by
  rw [unfoldDefinition_ren henv]
  cases hu : unfoldDefinition env a with
  | none => rfl
  | some a₂ =>
    simp only [Option.map_some]
    have hwa₂ := unfoldDefinition_Sc henv hu hwa
    refine bind_rel (ren ρ) _ (ih.whnfCore hpd hwa₂) ?_
    intro a₃ ha₃
    exact deltaQuick_ren henv ih hpd (ih.scCore hpd ha₃ hwa₂) hwb

private theorem unfoldQuickR_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {a b : Expr}
    (hwa : Sc ρ d dr a) (hwb : Sc ρ d dr b) :
    (match unfoldDefinition env (ren ρ b) with
      | some b₂ => do
        let b₃ ← r.whnfCore true dr b₂
        deltaQuick mode r dr (ren ρ a) b₃
      | none => pure .unknown) =
    (match unfoldDefinition env b with
      | some b₂ => do
        let b₃ ← r.whnfCore true d b₂
        deltaQuick mode r d a b₃
      | none => pure .unknown).map (DeltaStep.mapE (ren ρ)) := by
  rw [unfoldDefinition_ren henv]
  cases hu : unfoldDefinition env b with
  | none => rfl
  | some b₂ =>
    simp only [Option.map_some]
    have hwb₂ := unfoldDefinition_Sc henv hu hwb
    refine bind_rel (ren ρ) _ (ih.whnfCore hpd hwb₂) ?_
    intro b₃ hb₃
    exact deltaQuick_ren henv ih hpd hwa (ih.scCore hpd hb₃ hwb₂)

/-- One lazy-delta step commutes with the renaming. -/
private theorem lazyDeltaStep_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {a b : Expr}
    (hwa : Sc ρ d dr a) (hwb : Sc ρ d dr b) :
    lazyDeltaStep mode r env dr (ren ρ a) (ren ρ b) =
      (lazyDeltaStep mode r env d a b).map
        (DeltaStep.mapE (ren ρ)) := by
  unfold lazyDeltaStep
  rw [unfoldableHead_ren, unfoldableHead_ren]
  cases hda : unfoldableHead env a <;> cases hdb : unfoldableHead env b <;> dsimp only
  · rfl
  · rw [strOfListExpand_ren]
    cases hx : strOfListExpand env a b with
    | some a₂ =>
      dsimp only
      obtain ⟨s, _, _, _, _, rfl⟩ := strOfListExpand_some hx
      have hq := deltaQuick_ren henv ih hpd (Sc.of_not_hasFvar (strLitOfList_hasFvar s)) hwb (mode := mode)
      rwa [strLitOfList_ren] at hq
    | none =>
    dsimp only
    refine bind_rel (Option.map (ren ρ)) _ (tryUnfoldProjApp_ren ih hpd hwa) ?_
    intro o ho
    cases o with
    | some a₂ =>
      simp only [Option.map_some]
      have hwa₂ : Sc ρ d dr a₂ := by
        simp only [tryUnfoldProjApp, Bind.bind, Except.bind] at ho
        split at ho
        · cases hw : r.whnfCore false d a with
          | error err => rw [hw] at ho; exact nomatch ho
          | ok x =>
          rw [hw] at ho
          dsimp only at ho
          split at ho
          · simp [pure, Except.pure] at ho
          · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at ho
            subst ho
            exact ih.scCore hpd hw hwa
        · simp [pure, Except.pure] at ho
      exact deltaQuick_ren henv ih hpd hwa₂ hwb
    | none => exact unfoldQuickR_ren henv ih hpd hwa hwb
  · rw [strOfListExpand_ren]
    cases hx : strOfListExpand env b a with
    | some b₂ =>
      dsimp only
      obtain ⟨s, _, _, _, _, rfl⟩ := strOfListExpand_some hx
      have hq := deltaQuick_ren henv ih hpd hwa (Sc.of_not_hasFvar (strLitOfList_hasFvar s)) (mode := mode)
      rwa [strLitOfList_ren] at hq
    | none =>
    dsimp only
    refine bind_rel (Option.map (ren ρ)) _ (tryUnfoldProjApp_ren ih hpd hwb) ?_
    intro o ho
    cases o with
    | some b₂ =>
      simp only [Option.map_some]
      have hwb₂ : Sc ρ d dr b₂ := by
        simp only [tryUnfoldProjApp, Bind.bind, Except.bind] at ho
        split at ho
        · cases hw : r.whnfCore false d b with
          | error err => rw [hw] at ho; exact nomatch ho
          | ok x =>
          rw [hw] at ho
          dsimp only at ho
          split at ho
          · simp [pure, Except.pure] at ho
          · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at ho
            subst ho
            exact ih.scCore hpd hw hwb
        · simp [pure, Except.pure] at ho
      exact deltaQuick_ren henv ih hpd hwa hwb₂
    | none => exact unfoldQuickL_ren henv ih hpd hwa hwb
  · rw [headHint_ren, headHint_ren]
    refine ite_rel _ (fun _ => unfoldQuickL_ren henv ih hpd hwa hwb) (fun _ => ?_)
    refine ite_rel _ (fun _ => unfoldQuickR_ren henv ih hpd hwa hwb) (fun _ => ?_)
    rw [sameConstHeads_ren]
    have hsp : ∀ g : Bool,
        (if g then defeqSpine r env dr (ren ρ a)
          (ren ρ b) else pure false) =
        (if g then defeqSpine r env d a b else pure false) := by
      intro g
      cases g
      · rfl
      · exact defeqSpine_ren henv ih hpd hwa hwb
    refine bind_rel_eq _ (hsp _) ?_
    intro bb _
    refine ite_rel _ (fun _ => rfl) (fun _ => ?_)
    rw [unfoldDefinition_ren henv, unfoldDefinition_ren henv]
    cases hua : unfoldDefinition env a <;> cases hub : unfoldDefinition env b <;>
      simp only [Option.map_some, Option.map_none] <;> try rfl
    rename_i a₂ b₂
    have hwa₂ := unfoldDefinition_Sc henv hua hwa
    have hwb₂ := unfoldDefinition_Sc henv hub hwb
    refine bind_rel (ren ρ) _ (ih.whnfCore hpd hwa₂) ?_
    intro a₃ ha₃
    refine bind_rel (ren ρ) _ (ih.whnfCore hpd hwb₂) ?_
    intro b₃ hb₃
    exact deltaQuick_ren henv ih hpd (ih.scCore hpd ha₃ hwa₂)
      (ih.scCore hpd hb₃ hwb₂)

/-- The lazy-delta loop commutes with the renaming, by induction on its
own step budget. -/
private theorem lazyDeltaReduction_ren (henv : EnvWF env)
    (ih : RenClaims r) :
    ∀ (n : Nat) {ρ : Nat → Nat} {d dr : Nat}, Good ρ d dr → ∀ {a b : Expr}, Sc ρ d dr a → Sc ρ d dr b →
      lazyDeltaReduction mode eager r env dr n (ren ρ a)
          (ren ρ b) =
        (lazyDeltaReduction mode eager r env d n a b).map
          (LazyRes.mapE (ren ρ)) := by
  intro n
  induction n with
  | zero => intro ρ d dr _ a b _ _; rfl
  | succ n ihN =>
  intro ρ d dr hpd a b hwa hwb
  simp only [lazyDeltaReduction]
  refine bind_rel_eq _ (defeqOffset_ren ih hpd hwa hwb) ?_
  intro o _
  cases o with
  | some v => rfl
  | none =>
  dsimp only
  simp only [hasFvar_ren]
  refine bind_rel (Option.map (ren ρ)) _ (reduceNatIf_ren henv ih hpd hwa _) ?_
  intro oa hoa
  cases oa with
  | some a₂ =>
    simp only [Option.map_some]
    have hwa₂ : Sc ρ d dr a₂ := by
      rcases reduceNat_inv (reduceNatIf_some hoa) with ⟨k, rfl⟩ | ⟨bn, rfl⟩ <;>
        exact Sc.of_not_hasFvar rfl
    refine bind_rel id _ ?_ (fun v _ => rfl)
    rw [ih.defeq hpd hwa₂ hwb]
    cases r.defeq d a₂ b <;> rfl
  | none =>
  dsimp only
  refine bind_rel (Option.map (ren ρ)) _ (reduceNatIf_ren henv ih hpd hwb _) ?_
  intro ob hob
  cases ob with
  | some b₂ =>
    simp only [Option.map_some]
    have hwb₂ : Sc ρ d dr b₂ := by
      rcases reduceNat_inv (reduceNatIf_some hob) with ⟨k, rfl⟩ | ⟨bn, rfl⟩ <;>
        exact Sc.of_not_hasFvar rfl
    refine bind_rel id _ ?_ (fun v _ => rfl)
    rw [ih.defeq hpd hwa hwb₂]
    cases r.defeq d a b₂ <;> rfl
  | none =>
  dsimp only
  refine bind_rel (DeltaStep.mapE (ren ρ)) _
    (lazyDeltaStep_ren henv ih hpd hwa hwb) ?_
  intro st hst
  cases st with
  | cont a' b' =>
    obtain ⟨hwa', hwb'⟩ := lazyDeltaStep_Sc henv ih hpd hst hwa hwb
    exact ihN hpd hwa' hwb'
  | eq => rfl
  | diff => rfl
  | unknown => rfl

private theorem lazyDeltaProjReduction_ren (henv : EnvWF env)
    (ih : RenClaims r) {sn : Name} {i : Nat} :
    ∀ (n : Nat) {ρ : Nat → Nat} {d dr : Nat}, Good ρ d dr → ∀ {a b : Expr}, Sc ρ d dr a → Sc ρ d dr b →
      lazyDeltaProjReduction mode r env dr sn i n
          (ren ρ a) (ren ρ b) =
        lazyDeltaProjReduction mode r env d sn i n a b := by
  intro n
  induction n with
  | zero => intro ρ d dr _ a b _ _; rfl
  | succ n ihN =>
  intro ρ d dr hpd a b hwa hwb
  simp only [lazyDeltaProjReduction]
  refine bind_congr (DeltaStep.mapE (ren ρ))
    (lazyDeltaStep_ren henv ih hpd hwa hwb) ?_
  intro st hst
  have hpc : ∀ {x : Expr}, Sc ρ d dr x → ∀ {m : Expr},
      reduceProjCore mode env sn i x = some m → Sc ρ d dr m := fun hx _ ho =>
    reduceProjCore_pres (Sc ρ d dr) (fun hx => hx.getAppArgs) (fun hl => litProj?_Sc hl)
      ho hx
  cases st
  case cont a' b' =>
    obtain ⟨hwa', hwb'⟩ := lazyDeltaStep_Sc henv ih hpd hst hwa hwb
    exact ihN hpd hwa' hwb'
  case eq => rfl
  all_goals
    simp only [DeltaStep.mapE]
    rw [reduceProjCore_ren, reduceProjCore_ren]
    cases hox : reduceProjCore mode env sn i a with
    | none => exact ih.defeq hpd hwa hwb
    | some x =>
    cases hoy : reduceProjCore mode env sn i b with
    | none => exact ih.defeq hpd hwa hwb
    | some y => exact ih.defeq hpd (hpc hwa hox) (hpc hwb hoy)

/-- The proj/proj check is unchanged by the renaming. -/
private theorem defeqProjPair_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {a b : Expr}
    (hwa : Sc ρ d dr a) (hwb : Sc ρ d dr b) :
    defeqProjPair mode r env dr (ren ρ a)
        (ren ρ b) =
      defeqProjPair mode r env d a b := by
  unfold defeqProjPair
  cases a with
  | proj s₁ i₁ e₁ =>
    cases b with
    | proj s₂ i₂ e₂ =>
      simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwa hwb
      exact ite_congr' (fun _ => lazyDeltaProjReduction_ren henv ih _ hpd hwa hwb)
        (fun _ => rfl)
    | fvar => first | rfl | (rw [ren_fvar]; try rfl)
    | _ => rfl
  | fvar => first | rfl | (rw [ren_fvar]; try rfl)
  | _ => rfl

/-- The stuck comparison is unchanged by the renaming. -/
private theorem defeqStuck_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {wa wb : Expr}
    (hwwa : Sc ρ d dr wa) (hwwb : Sc ρ d dr wb) :
    defeqStuck mode r env dr (ren ρ wa)
        (ren ρ wb) =
      defeqStuck mode r env d wa wb := by
  unfold defeqStuck
  have hstuck : stuckIrrel mode r env dr (ren ρ wa)
      (ren ρ wb) = stuckIrrel mode r env d wa wb :=
    stuckIrrel_ren henv ih hpd hwwa hwwb
  cases wa <;> cases wb <;>
    try (first
      | exact hstuck
      | (try simp only [ren_fvar] at hstuck
         simp only [ren_fvar]
         exact hstuck))
  case fvar.fvar idx₁ ty₁ idx₂ ty₂ =>
    simp only [ren_fvar] at hstuck ⊢
    rw [num_beq hpd]
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case const.const n us n' us' =>
    refine ite_congr' (fun _ => ?_) (fun _ => hstuck)
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case app.app f₁ a₁ f₂ a₂ =>
    have hwa' : Sc ρ d dr (Expr.app f₁ a₁) := hwwa
    have hwb' : Sc ρ d dr (Expr.app f₂ a₂) := hwwb
    simp only [ren_app] at hstuck ⊢
    have hargs₁ : (Expr.app (ren ρ f₁) (ren ρ a₁)).getAppArgs
        = (Expr.app f₁ a₁).getAppArgs.map (ren ρ) :=
      getAppArgs_ren (.app f₁ a₁)
    have hargs₂ : (Expr.app (ren ρ f₂) (ren ρ a₂)).getAppArgs
        = (Expr.app f₂ a₂).getAppArgs.map (ren ρ) :=
      getAppArgs_ren (.app f₂ a₂)
    have hfn₁ : (Expr.app (ren ρ f₁) (ren ρ a₁)).getAppFn
        = ren ρ (Expr.app f₁ a₁).getAppFn :=
      getAppFn_ren (.app f₁ a₁)
    have hfn₂ : (Expr.app (ren ρ f₂) (ren ρ a₂)).getAppFn
        = ren ρ (Expr.app f₂ a₂).getAppFn :=
      getAppFn_ren (.app f₂ a₂)
    rw [hargs₁, hargs₂, List.length_map, List.length_map, hfn₁, hfn₂]
    refine ite_congr' (fun _ => ?_) (fun _ => hstuck)
    refine bind_congr_eq (ih.defeq hpd hwa'.getAppFn hwb'.getAppFn) ?_
    intro b₁ _
    refine ite_congr' (fun _ => ?_) (fun _ => hstuck)
    refine bind_congr_eq
      (defEqList_ren henv ih hpd hwa'.getAppArgs hwb'.getAppArgs) ?_
    intro b₂ _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case lam.fvar ty1 body1 ix tt =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwwa
    have he := etaCert_ren (mode := mode) henv ih hpd hwwa.1 hwwa.2 hwwb
    try simp only [ren_fvar] at he
    try simp only [ren_fvar] at hstuck
    try simp only [ren_fvar]
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case lam.sort ty1 body1 u =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwwa
    have he := etaCert_ren (mode := mode) henv ih hpd hwwa.1 hwwa.2 hwwb
    try simp only [ren_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case lam.const ty1 body1 cn cus =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwwa
    have he := etaCert_ren (mode := mode) henv ih hpd hwwa.1 hwwa.2 hwwb
    try simp only [ren_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case lam.app ty1 body1 ff aa =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwwa
    have he := etaCert_ren (mode := mode) henv ih hpd hwwa.1 hwwa.2 hwwb
    try simp only [ren_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case lam.forallE ty1 body1 fty fbody =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwwa
    have he := etaCert_ren (mode := mode) henv ih hpd hwwa.1 hwwa.2 hwwb
    try simp only [ren_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case lam.lit ty1 body1 ll =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwwa
    have he := etaCert_ren (mode := mode) henv ih hpd hwwa.1 hwwa.2 hwwb
    try simp only [ren_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case lam.proj ty1 body1 ps pi2 pe2 =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwwa
    have he := etaCert_ren (mode := mode) henv ih hpd hwwa.1 hwwa.2 hwwb
    try simp only [ren_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case fvar.lam ix tt ty2 body2 =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwwb
    have he := etaCert_ren (mode := mode) henv ih hpd hwwb.1 hwwb.2 hwwa
    try simp only [ren_fvar] at he
    try simp only [ren_fvar] at hstuck
    try simp only [ren_fvar]
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case sort.lam u ty2 body2 =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwwb
    have he := etaCert_ren (mode := mode) henv ih hpd hwwb.1 hwwb.2 hwwa
    try simp only [ren_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case const.lam cn cus ty2 body2 =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwwb
    have he := etaCert_ren (mode := mode) henv ih hpd hwwb.1 hwwb.2 hwwa
    try simp only [ren_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case app.lam ff aa ty2 body2 =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwwb
    have he := etaCert_ren (mode := mode) henv ih hpd hwwb.1 hwwb.2 hwwa
    try simp only [ren_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case forallE.lam fty fbody ty2 body2 =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwwb
    have he := etaCert_ren (mode := mode) henv ih hpd hwwb.1 hwwb.2 hwwa
    try simp only [ren_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case lit.lam ll ty2 body2 =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwwb
    have he := etaCert_ren (mode := mode) henv ih hpd hwwb.1 hwwb.2 hwwa
    try simp only [ren_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)
  case proj.lam ps pi2 pe2 ty2 body2 =>
    simp only [sc_app, sc_lam, sc_forallE, sc_letE, sc_proj] at hwwb
    have he := etaCert_ren (mode := mode) henv ih hpd hwwb.1 hwwb.2 hwwa
    try simp only [ren_fvar] at he
    refine bind_congr_eq he ?_
    intro bb _
    exact ite_congr' (fun _ => rfl) (fun _ => hstuck)

/-- The lazy comparison commutes with the renaming. -/
private theorem defeqLazy_ren (henv : EnvWF env)
    (ih : RenClaims r) {ρ : Nat → Nat} {d dr : Nat} (hpd : Good ρ d dr) {a b : Expr}
    (hwa : Sc ρ d dr a) (hwb : Sc ρ d dr b) :
    defeqLazy mode eager r env dr (ren ρ a)
        (ren ρ b) =
      defeqLazy mode eager r env d a b := by
  unfold defeqLazy
  refine bind_congr_eq (quickDefEq_ren henv ih hpd hwa hwb) ?_
  intro o₀ _
  cases o₀ with
  | some v => rfl
  | none =>
  dsimp only
  refine bind_congr_eq (propIrrel_ren henv ih hpd hwa hwb) ?_
  rintro rpi -
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  refine bind_congr _ (ih.whnfCore hpd hwa) ?_
  intro wa hwa'
  refine bind_congr _ (ih.whnfCore hpd hwb) ?_
  intro wb hwb'
  have hwwa : Sc ρ d dr wa := ih.scCore hpd hwa' hwa
  have hwwb : Sc ρ d dr wb := ih.scCore hpd hwb' hwb
  refine bind_congr_eq (quickDefEq_ren henv ih hpd hwwa hwwb) ?_
  intro o _
  cases o with
  | some v => rfl
  | none =>
  dsimp only
  refine bind_congr (LazyRes.mapE (ren ρ))
    (lazyDeltaReduction_ren henv ih _ hpd hwwa hwwb) ?_
  intro lr hlr
  cases lr with
  | verdict v => rfl
  | unknown a₁ b₁ =>
  obtain ⟨hwa₁, hwb₁⟩ := lazyDeltaReduction_Sc henv ih hpd hlr hwwa hwwb
  simp only [LazyRes.mapE]
  refine bind_congr_eq (defeqProjPair_ren henv ih hpd hwa₁ hwb₁) ?_
  rintro rp -
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  rw [headIsProj_ren, headIsProj_ren]
  refine ite_congr' (fun _ => defeqStuck_ren henv ih hpd hwa₁ hwb₁) (fun _ => ?_)
  refine bind_congr _ (ih.whnfCore hpd hwa₁) ?_
  intro a₂ ha₂
  refine bind_congr _ (ih.whnfCore hpd hwb₁) ?_
  intro b₂ hb₂
  rw [ren_beq hpd, ren_beq hpd]
  exact ite_congr' (fun _ => defeqStuck_ren henv ih hpd hwa₁ hwb₁)
    (fun _ => ih.defeq hpd (ih.scCore hpd ha₂ hwa₁)
      (ih.scCore hpd hb₂ hwb₁))

private theorem defeq_step (henv : EnvWF env)
    (ih : RenClaims r) : DefEqRen (defeqBody mode eager r env) := by
  intro ρ d dr hpd a b hwa hwb
  simp only [defeqBody]
  rw [ren_beq hpd]
  refine ite_congr' (fun _ => rfl) (fun _ => ?_)
  rw [ctorTargetFor_ren, ctorTargetFor_ren]
  split
  · refine bind_congr (ren ρ) (ih.whnf hpd hwa) ?_
    intro w hw
    have hww : Sc ρ d dr w := ih.scWhnf hpd hw hwa
    rw [ctorHeadAgainst_ren]
    split
    · exact defeqLazy_ren henv ih hpd hww hwb
    · rfl
    · exact defeqLazy_ren henv ih hpd hwa hwb
  · split
    · refine bind_congr (ren ρ) (ih.whnf hpd hwb) ?_
      intro w hw
      have hww : Sc ρ d dr w := ih.scWhnf hpd hw hwb
      rw [ctorHeadAgainst_ren]
      split
      · exact defeqLazy_ren henv ih hpd hwa hww
      · rfl
      · exact defeqLazy_ren henv ih hpd hwa hwb
    · exact defeqLazy_ren henv ih hpd hwa hwb

end Helpers

/-- The claim at a term-valued slot of shape depth → term. -/
private theorem admissible_exprSlot :
    admissible (fun f : Nat → Expr → CheckM Expr => ExprRen f) :=
  admissible_pi _ fun ρ => admissible_pi _ fun d => admissible_pi _ fun dr => admissible_pi _ fun _ =>
    admissible_pi _ fun e => admissible_pi _ fun _ =>
      admissible_apply2_eq dr d (ren ρ e) e _ (CheckM.map_bot (ren ρ))

/-- The claim at `whnfCore`'s slot (argument order of the knot:
depth, term, cheap flag). -/
private theorem admissible_whnfCoreSlot :
    admissible (fun wc : Nat → Expr → Bool → CheckM Expr =>
      WhnfCoreRen (fun c d e => wc d e c)) :=
  admissible_pi _ fun c => admissible_pi _ fun ρ => admissible_pi _ fun d =>
    admissible_pi _ fun dr => admissible_pi _ fun _ => admissible_pi _ fun e => admissible_pi _ fun _ =>
      admissible_apply3_eq dr d (ren ρ e) e c c _ (CheckM.map_bot (ren ρ))

/-- The claim at a definitional-equality slot. -/
private theorem admissible_defeqSlot :
    admissible (fun f : Nat → Expr → Expr → CheckM Bool => DefEqRen f) :=
  admissible_pi _ fun ρ => admissible_pi _ fun d => admissible_pi _ fun dr => admissible_pi _ fun _ =>
    admissible_pi _ fun a => admissible_pi _ fun b => admissible_pi _ fun _ =>
      admissible_pi _ fun _ =>
        admissible_apply3_eq dr d (ren ρ a) a (ren ρ b) b id rfl

private theorem scoped_of_le {env : Env} (henv : EnvWF env) {r : CoreFns}
    (h : r ⊑ pureFns mode eager env) : CoreFns.Scoped r :=
  { wsCore := fun hx => whnfCore_WScoped henv (CheckM.ok_of_le (h.1 _ _ _) hx)
    wsWhnf := fun hx => whnf_WScoped henv (CheckM.ok_of_le (h.2.1 _ _) hx)
    wsInfer := fun hx => inferTypeCore_WScoped henv (CheckM.ok_of_le (h.2.2.1 _ _) hx)
    wsIO := fun hx => inferTypeIO_WScoped henv (CheckM.ok_of_le (h.2.2.2.2.2 _ _) hx) }

/-- The io view below the knot's io view: its `infer` slot is the io slot. -/
private theorem scoped_of_le_io {env : Env} (henv : EnvWF env) {r : CoreFns}
    (h : r.ioView ⊑ (pureFns mode eager env).ioView) : CoreFns.Scoped r.ioView :=
  { wsCore := fun hx => whnfCore_WScoped henv (CheckM.ok_of_le (h.1 _ _ _) hx)
    wsWhnf := fun hx => whnf_WScoped henv (CheckM.ok_of_le (h.2.1 _ _) hx)
    wsInfer := fun hx => inferTypeIO_WScoped henv (CheckM.ok_of_le (h.2.2.1 _ _) hx)
    wsIO := fun hx => inferTypeIO_WScoped henv (CheckM.ok_of_le (h.2.2.2.2.2 _ _) hx) }

/-- The approximation record satisfies the claims when its slots do (its
scoping from lying below the knot). -/
private theorem knotRec_claims {wc : Bool → Nat → Expr → Bool → CheckM Expr}
    {io inf wh : Bool → Nat → Expr → CheckM Expr} {dq : Bool → Nat → Expr → Expr → CheckM Bool}
    (hwc : ∀ eager, WhnfCoreRen (fun c d e => wc eager d e c))
    (hio : ∀ eager, ExprRen (io eager)) (hdq : ∀ eager, DefEqRen (dq eager))
    (hinf : ∀ eager, ExprRen (inf eager)) (hwh : ∀ eager, ExprRen (wh eager))
    (hs : CoreFns.Scoped (knotRec wc io dq inf wh eager)) :
    RenClaims (knotRec wc io dq inf wh eager) :=
  { toScoped := hs, whnfCore := hwc eager, whnf := hwh eager, infer := hinf eager,
    defeq := hdq eager, defeqE := hdq true, inferIO := hio eager }

/-- **The bisimulation**: every entry point of the knot commutes with
the fvar renaming. -/
theorem renClaims {env : Env} (henv : EnvWF env) (eager : Bool) :
    RenClaims (pureFns mode eager env) := by
  have h := knot_induct_le mode env
    (fun _ wc => WhnfCoreRen (fun c d e => wc d e c)) (fun _ f => ExprRen f)
    (fun _ f => ExprRen f) (fun _ f => ExprRen f) (fun _ dq => DefEqRen dq)
    (fun _ => admissible_whnfCoreSlot) (fun _ => admissible_exprSlot)
    (fun _ => admissible_exprSlot) (fun _ => admissible_exprSlot) (fun _ => admissible_defeqSlot)
    (fun _ _ _ _ _ hwc hio hdq hinf hwh hle eager => whnfCore_step henv
      (knotRec_claims hwc hio hdq hinf hwh (scoped_of_le henv (hle eager))))
    (fun _ _ _ _ _ hwc hio hdq hinf hwh hle eager => whnf_step henv
      (knotRec_claims hwc hio hdq hinf hwh (scoped_of_le henv (hle eager))))
    (fun _ _ _ _ _ hwc hio hdq hinf hwh hle eager => infer_step henv
      (knotRec_claims hwc hio hdq hinf hwh (scoped_of_le henv (hle eager))))
    (fun _ _ _ _ hwc hio hdq hwh hle eager => inferIO_step henv
      { toScoped := scoped_of_le_io henv (hle eager), whnfCore := hwc eager, whnf := hwh eager,
        infer := hio eager, defeq := hdq eager, defeqE := hdq true, inferIO := hio eager })
    (fun _ _ _ _ _ hwc hio hdq hinf hwh hle eager => defeq_step henv
      (knotRec_claims hwc hio hdq hinf hwh (scoped_of_le henv (hle eager))))
  exact knotRec_claims (fun e => (h e).1) (fun e => (h e).2.2.2.2) (fun e => (h e).2.2.2.1)
    (fun e => (h e).2.2.1) (fun e => (h e).2.1) (scoped_of_le henv PartialOrder.rel_refl)

end ConLecheX86.Names
