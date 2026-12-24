-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLeche.Verify.KnotInduct
public import ConLeche.Verify.BetaSpine
public import ConLeche.Verify.InstList
public import ConLecheX86.M3k.HeadForm
import ConLeche.Verify.InferLemmas

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche Lean.Order

variable {mode : CheckMode} {eager : Bool} {env : Env} {c : Bool} {d : Nat}

theorem bind_ok {α β : Type} {x : Except CheckError α} {f : α → Except CheckError β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => rw [hx] at h; exact nomatch h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

/-! ## An answer of `whnfCore` is its own answer -/

/-- The application clause of `whnfCoreBody` behind the normal form `w` of the function part, going on with `k`. -/
def appArm (mode : CheckMode) (r : CoreFns) (env : Env) (d : Nat) (k : Expr → CheckM Expr) (w a : Expr) : CheckM Expr :=
  match w with
  | .lam _ body => k (body.instantiate1 a)
  | f' => do
    match ← iotaRec mode r env d (.app f' a) with
    | some e => k e
    | none => pure (.app f' a)

/-- The application clause: the function part's normal form, then `appArm`. -/
theorem body_app (r : CoreFns) (f a : Expr) :
    whnfCoreBody mode r env c d (.app f a) = r.whnfCore c d f >>= fun w => appArm mode r env d (r.whnfCore c d) w a := rfl

/-- The app clause on a head that is no lambda and on which the recursor rule says nothing: the application itself. -/
theorem appArm_stuck {r : CoreFns} {k : Expr → CheckM Expr} {w a : Expr} (hw : ∀ ty b, w ≠ .lam ty b)
    (hι : iotaRec mode r env d (.app w a) = .ok none) : appArm mode r env d k w a = .ok (.app w a) := by
  unfold appArm
  cases w with
  | lam ty b => exact absurd rfl (hw ty b)
  | _ => simp only [hι]; rfl

/-- The app clause on a head that is no lambda and on which the recursor rule fires. -/
theorem appArm_iota {r : CoreFns} {k : Expr → CheckM Expr} {w a e : Expr} (hw : ∀ ty b, w ≠ .lam ty b)
    (hι : iotaRec mode r env d (.app w a) = .ok (some e)) : appArm mode r env d k w a = k e := by
  unfold appArm
  cases w with
  | lam ty b => exact absurd rfl (hw ty b)
  | _ => simp only [hι]; rfl

/-- What the app clause can have done. -/
theorem appArm_inv {r : CoreFns} {k : Expr → CheckM Expr} {w a v : Expr} (h : appArm mode r env d k w a = .ok v) :
    (∃ ty b, w = .lam ty b ∧ k (b.instantiate1 a) = .ok v) ∨
      ((∀ ty b, w ≠ .lam ty b) ∧ ((∃ e, iotaRec mode r env d (.app w a) = .ok (some e) ∧ k e = .ok v) ∨
        (iotaRec mode r env d (.app w a) = .ok none ∧ v = .app w a))) := by
  by_cases hl : ∃ ty b, w = .lam ty b
  · obtain ⟨ty, b, rfl⟩ := hl
    exact .inl ⟨ty, b, rfl, h⟩
  · have hw : ∀ ty b, w ≠ .lam ty b := fun ty b hh => hl ⟨ty, b, hh⟩
    refine .inr ⟨hw, ?_⟩
    cases hι : iotaRec mode r env d (.app w a) with
    | error e =>
      unfold appArm at h
      cases w with
      | lam ty b => exact absurd rfl (hw ty b)
      | _ => simp only [hι] at h; exact nomatch h
    | ok o =>
      cases o with
      | some e => rw [appArm_iota hw hι] at h; exact .inl ⟨e, rfl, h⟩
      | none => rw [appArm_stuck hw hι] at h; cases h; exact .inr ⟨rfl, rfl⟩

/-- The projection clause, its scrutinee named. -/
theorem whnfCoreBody_proj (r : CoreFns) (sn : Name) (i : Nat) (pe : Expr) :
    whnfCoreBody mode r env c d (.proj sn i pe) = (if c then r.whnfCore true d pe else r.whnf d pe) >>= fun s =>
      match reduceProjCore mode env sn i s with
      | some m => r.whnfCore c d m
      | none => pure (.proj sn i pe) := by
  cases c <;> rfl

/-- **What `whnfCore` answers, it answers again on its own answer.** -/
theorem whnfCore_idem {e v : Expr} (h : whnfCore mode eager env d e c = .ok v) :
    whnfCore mode eager env d v c = .ok v := by
  have H := knot_induct_le mode env
    (fun eager wc => ∀ d e c v, wc d e c = .ok v → whnfCore mode eager env d v c = .ok v)
    (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
    (fun eager => CheckM.admissible_runs3 (fun d _ c v => whnfCore mode eager env d v c = .ok v))
    (fun _ => admissible_const_true) (fun _ => admissible_const_true) (fun _ => admissible_const_true) (fun _ => admissible_const_true)
    (fun wc io dq inf wh hwc _ _ _ _ hle eager d e c v h => by
      cases e with
      | bvar i => exact nomatch h
      | app f a =>
        simp only [body_app] at h
        obtain ⟨w, hw, h⟩ := bind_ok h
        have hw' : whnfCore mode eager env d w c = .ok w := hwc eager d f c w hw
        rcases appArm_inv h with ⟨ty, b, rfl, hk⟩ | ⟨hl, ⟨e', -, hk⟩ | ⟨hι, rfl⟩⟩
        · exact hwc eager d _ c v hk
        · exact hwc eager d _ c v hk
        · have hι' : iotaRec mode (pureFns mode eager env) env d (.app w a) = .ok none :=
            CheckM.ok_of_le (iotaRec.record_monotone _ mode id monotone_id env d (.app w a) _ _ (hle eager)) hι
          rw [whnfCore_unfold, body_app]
          show (whnfCore mode eager env d w c >>= _) = _
          rw [hw']
          exact appArm_stuck hl hι'
      | proj sn i pe =>
        simp only [whnfCoreBody_proj] at h
        obtain ⟨s, hs, h⟩ := bind_ok h
        cases hr : reduceProjCore mode env sn i s with
        | some m => rw [hr] at h; exact hwc eager d m c v h
        | none =>
          rw [hr] at h
          cases h
          have hs' : (if c then whnfCore mode eager env d pe true else whnf mode eager env d pe) = .ok s := by
            cases c
            · exact CheckM.ok_of_le ((hle eager).2.1 d pe) hs
            · exact CheckM.ok_of_le ((hle eager).1 true d pe) hs
          rw [whnfCore_unfold, whnfCoreBody_proj]
          show ((if c then whnfCore mode eager env d pe true else whnf mode eager env d pe) >>= _) = _
          rw [hs']
          show (match reduceProjCore mode env sn i s with
            | some m => _
            | none => _) = _
          rw [hr]; rfl
      | letE t x b => exact hwc eager d _ c v h
      | _ => cases h; rw [whnfCore_unfold]; rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) eager
  exact H.1 d e c v h

/-! ## The relation of a step -/

/-- `whnfCore` answers the same on `X'` and on `X`: what it answers on one it answers on the other. (Where it gives an error on both, the two errors may differ.) -/
def Up (mode : CheckMode) (eager : Bool) (env : Env) (c : Bool) (d : Nat) (X' X : Expr) : Prop :=
  ∀ v, whnfCore mode eager env d X' c = .ok v ↔ whnfCore mode eager env d X c = .ok v

theorem Up.refl (X : Expr) : Up mode eager env c d X X := fun _ => Iff.rfl

theorem Up.trans {X'' X' X : Expr} (h₁ : Up mode eager env c d X'' X') (h₂ : Up mode eager env c d X' X) :
    Up mode eager env c d X'' X := fun v => (h₁ v).trans (h₂ v)

theorem Up.of_eq {X' X : Expr} (h : whnfCore mode eager env d X c = whnfCore mode eager env d X' c) : Up mode eager env c d X' X := fun v => by rw [h]

/-- An answer stands for the term it answers. -/
theorem Up.of_ok {W X : Expr} (h : whnfCore mode eager env d X c = .ok W) : Up mode eager env c d W X := .of_eq (by rw [h, whnfCore_idem h])

/-- **A step at the head is a step under one more argument.** -/
theorem Up.app {X' X : Expr} (h : Up mode eager env c d X' X) (a : Expr) :
    Up mode eager env c d (.app X' a) (.app X a) := fun v => by
  rw [whnfCore_unfold, body_app, whnfCore_unfold, body_app]
  show (whnfCore mode eager env d X' c >>= _) = _ ↔ (whnfCore mode eager env d X c >>= _) = _
  constructor
  · intro hv
    obtain ⟨w, hw, hs⟩ := bind_ok hv
    rw [(h w).mp hw]
    exact hs
  · intro hv
    obtain ⟨w, hw, hs⟩ := bind_ok hv
    rw [(h w).mpr hw]
    exact hs

/-- **A step at the head is a step under the whole stack of arguments.** -/
theorem Up.mkAppN {X' X : Expr} (h : Up mode eager env c d X' X) :
    ∀ S : List Expr, Up mode eager env c d (Expr.mkAppN X' S) (Expr.mkAppN X S) := fun S => by
  induction S generalizing X' X with
  | nil => exact h
  | cons a S ih => exact ih (h.app a)

/-! ## The steps at the head -/

/-- One binder takes one argument, under an environment. -/
theorem Up.lam (t b a : Expr) (V : List Expr) :
    Up mode eager env c d (b.instantiateList (a :: V)) (.app ((Expr.lam t b).instantiateList V) a) := .of_eq (by
  rw [instList_lam, whnfCore_unfold, body_app]
  show (whnfCore mode eager env d _ c >>= _) = _
  rw [whnfCore_lam, instList_cons0]
  rfl)

/-- A `let` puts its value into the environment. -/
theorem Up.letE (t x b : Expr) (V : List Expr) :
    Up mode eager env c d (b.instantiateList (x.instantiateList V :: V)) ((Expr.letE t x b).instantiateList V) := .of_eq (by
  have e : (Expr.letE t x b).instantiateList V =
      .letE (t.instantiateList V) (x.instantiateList V) (b.instantiateList V 1) := by simp [Expr.instantiateList]
  rw [e, whnfCore_unfold, instList_cons0]
  rfl)

/-- A projection whose structure has its weak head normal form and gives its field. -/
theorem Up.proj {sn : Name} {i : Nat} {pe s m : Expr}
    (hs : (if c then whnfCore mode eager env d pe true else whnf mode eager env d pe) = .ok s)
    (hr : reduceProjCore mode env sn i s = some m) : Up mode eager env c d m (.proj sn i pe) := .of_eq (by
  rw [whnfCore_unfold, whnfCoreBody_proj]
  show ((if c then whnfCore mode eager env d pe true else whnf mode eager env d pe) >>= _) = _
  rw [hs]
  show (match reduceProjCore mode env sn i s with
    | some m => _
    | none => _) = _
  rw [hr]; rfl)

/-! ## Constants at the head -/

theorem mkAppN_snoc (f : Expr) (xs : List Expr) (a : Expr) : Expr.mkAppN f (xs ++ [a]) = .app (Expr.mkAppN f xs) a := by
  induction xs generalizing f with
  | nil => rfl
  | cons b xs ih => exact ih (.app f b)

theorem mkAppN_append (f : Expr) (xs ys : List Expr) : Expr.mkAppN f (xs ++ ys) = Expr.mkAppN (Expr.mkAppN f xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons b xs ih => exact ih (.app f b)

/-- A constant applied to arguments is no lambda. -/
theorem const_spine_ne_lam {K : Name} {us : List Level} (xs : List Expr) (ty b : Expr) :
    Expr.mkAppN (.const K us) xs ≠ .lam ty b := fun h => by
  have := congrArg Expr.getAppFn h
  rw [Expr.getAppFn_mkAppN] at this
  exact nomatch this

/-- The recursor rule says nothing about a constant that is no recursor, or a recursor with another number of arguments than its major premise wants. -/
theorem iotaRec_none_of {r : CoreFns} {K : Name} {us : List Level} {xs : List Expr}
    (h : ∀ cv mI rP isK rules, env.find? K = some (.recInfo cv mI rP isK rules) → xs.length ≠ mI + 1) :
    iotaRec mode r env d (Expr.mkAppN (.const K us) xs) = .ok none := by
  have hfn : (Expr.mkAppN (.const K us) xs).getAppFn = .const K us := by rw [Expr.getAppFn_mkAppN]; rfl
  have hargs : (Expr.mkAppN (.const K us) xs).getAppArgs = xs := by rw [Expr.getAppArgs_mkAppN]; simp [Expr.getAppArgs]
  unfold iotaRec
  rw [hfn]
  simp only
  cases hf : env.find? K with
  | none => rfl
  | some ci =>
    cases ci with
    | recInfo cv mI rP isK rules =>
      simp only [hargs, h _ _ _ _ _ hf, false_and, ↓reduceIte]; rfl
    | _ => rfl

/-- **A constant's application on whose every beginning the recursor rule says nothing is its own answer.** -/
theorem whnfCore_const_stuck {K : Name} {us : List Level} (xs : List Expr)
    (h : ∀ ys zs, ys ≠ [] → ys ++ zs = xs → iotaRec mode (pureFns mode eager env) env d (Expr.mkAppN (.const K us) ys) = .ok none) :
    whnfCore mode eager env d (Expr.mkAppN (.const K us) xs) c = .ok (Expr.mkAppN (.const K us) xs) := by
  match hx : xs with
  | [] => rw [Expr.mkAppN, whnfCore_unfold]; rfl
  | b :: bs =>
    obtain ⟨as, a, ha⟩ : ∃ as a, xs = as ++ [a] :=
      ⟨xs.dropLast, xs.getLast (by rw [hx]; simp), (List.dropLast_concat_getLast _).symm⟩
    rw [← hx, ha] at h ⊢
    have ih := whnfCore_const_stuck as (fun ys zs hy hz => h ys (zs ++ [a]) hy (by rw [← List.append_assoc, hz]))
    rw [mkAppN_snoc, whnfCore_unfold, body_app]
    show (whnfCore mode eager env d _ c >>= _) = _
    rw [ih]
    refine appArm_stuck (const_spine_ne_lam as) ?_
    rw [← mkAppN_snoc]
    exact h _ [] (by simp) (by simp)
termination_by xs.length
decreasing_by rw [← hx, ha]; simp

/-- A constant that is no recursor, applied to any arguments, is its own answer. -/
theorem whnfCore_const {K : Name} {us : List Level} (xs : List Expr)
    (hK : ∀ cv mI rP isK rules, env.find? K ≠ some (.recInfo cv mI rP isK rules)) :
    whnfCore mode eager env d (Expr.mkAppN (.const K us) xs) c = .ok (Expr.mkAppN (.const K us) xs) :=
  whnfCore_const_stuck xs fun _ _ _ _ => iotaRec_none_of fun _ _ _ _ _ hf => absurd hf (hK _ _ _ _ _)

/-- **A recursor with its major premise on which the rule fires goes on with the rule's term.** -/
theorem Up.iota {K : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule} {xs : List Expr} {e : Expr}
    (hf : env.find? K = some (.recInfo cv mI rP isK rules)) (hl : xs.length = mI + 1)
    (hι : iotaRec mode (pureFns mode eager env) env d (Expr.mkAppN (.const K us) xs) = .ok (some e)) :
    Up mode eager env c d e (Expr.mkAppN (.const K us) xs) := .of_eq (by
  obtain ⟨ys, a, rfl⟩ : ∃ ys a, xs = ys ++ [a] := by
    refine ⟨xs.dropLast, xs.getLast (by intro h; rw [h] at hl; simp at hl), ?_⟩
    exact (List.dropLast_concat_getLast _).symm
  have h0 : whnfCore mode eager env d (Expr.mkAppN (.const K us) ys) c = .ok (Expr.mkAppN (.const K us) ys) :=
    whnfCore_const_stuck ys fun zs ws _ hz => iotaRec_none_of fun _ _ _ _ _ hf' => by
      rw [hf] at hf'; cases hf'
      have := congrArg List.length hz
      simp only [List.length_append, List.length_cons, List.length_nil] at this hl
      omega
  rw [mkAppN_snoc] at hι ⊢
  rw [whnfCore_unfold, body_app]
  show (whnfCore mode eager env d _ c >>= _) = _
  rw [h0]
  exact appArm_iota (const_spine_ne_lam ys) hι)

/-- A recursor whose rule does not fire at its major premise is its own answer, with any further arguments. -/
theorem whnfCore_rec_stuck {K : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule} (xs : List Expr)
    (hf : env.find? K = some (.recInfo cv mI rP isK rules))
    (hι : ∀ ys zs, ys ++ zs = xs → ys.length = mI + 1 →
      iotaRec mode (pureFns mode eager env) env d (Expr.mkAppN (.const K us) ys) = .ok none) :
    whnfCore mode eager env d (Expr.mkAppN (.const K us) xs) c = .ok (Expr.mkAppN (.const K us) xs) :=
  whnfCore_const_stuck xs fun ys zs _ hz => by
    by_cases hl : ys.length = mI + 1
    · exact hι ys zs hz hl
    · exact iotaRec_none_of fun _ _ _ _ _ hf' => by rw [hf] at hf'; cases hf'; exact hl

/-! ## The loop of `whnf` -/

theorem LUp.refl (X : Expr) : LUp mode eager env d 0 X X := fun _ _ => Iff.rfl

theorem LUp.trans {k₁ k₂ : Nat} {X'' X' X : Expr} (h₁ : LUp mode eager env d k₁ X'' X') (h₂ : LUp mode eager env d k₂ X' X) :
    LUp mode eager env d (k₁ + k₂) X'' X := fun n v => by
  rw [← Nat.add_assoc]; exact (h₁ n v).trans (h₂ (n + k₁) v)

/-- One round of the loop, the answer of `whnfCore` given. -/
theorem loop_step {n : Nat} {E E₁ : Expr} (h1 : whnfCore mode eager env d E false = .ok E₁) :
    whnfLoop (pureFns mode eager env) env d (n + 1) E = (do
      match ← reduceNat (pureFns mode eager env) env d E₁ with
      | some e₂ => if e₂.isLit then pure e₂ else whnfLoop (pureFns mode eager env) env d n e₂
      | none =>
        match unfoldDefinition env E₁ with
        | some e₂ => whnfLoop (pureFns mode eager env) env d n e₂
        | none => pure E₁) := by
  have h1' : (pureFns mode eager env).whnfCore false d E = .ok E₁ := h1
  simp only [whnfLoop, whnfStep, h1']; rfl

/-- **A step of `whnfCore` is a step of the loop that takes no round.** -/
theorem Up.loop {X' X : Expr} (h : Up mode eager env false d X' X) : LUp mode eager env d 0 X' X := fun n v => by
  rw [Nat.add_zero]
  cases n with
  | zero => simp only [whnfLoop]
  | succ n =>
    have err : ∀ {Y : Expr} {x : CheckError}, whnfCore mode eager env d Y false = .error x →
        ∀ v, whnfLoop (pureFns mode eager env) env d (n + 1) Y ≠ .ok v := fun {Y x} hc v hl => by
      have hc' : (pureFns mode eager env).whnfCore false d Y = .error x := hc
      simp only [whnfLoop, whnfStep, hc', bind, Except.bind] at hl; cases hl
    cases hc : whnfCore mode eager env d X' false with
    | error x =>
      cases hc₀ : whnfCore mode eager env d X false with
      | error x₀ => exact ⟨fun hl => absurd hl (err hc v), fun hl => absurd hl (err hc₀ v)⟩
      | ok W => rw [(h W).mpr hc₀] at hc; cases hc
    | ok W => rw [loop_step hc, loop_step ((h W).mp hc)]

/-- **An unfolded definition is one round of the loop.** -/
theorem LUp.delta {X X₂ : Expr} (h1 : whnfCore mode eager env d X false = .ok X)
    (hn : reduceNat (pureFns mode eager env) env d X = .ok none) (hu : unfoldDefinition env X = some X₂) :
    LUp mode eager env d 1 X₂ X := fun n v => by
  rw [loop_step h1, hn]; simp only [bind, Except.bind, hu]

/-- **Where the loop ends.** -/
theorem loop_stop {n : Nat} {X : Expr} (h1 : whnfCore mode eager env d X false = .ok X)
    (hn : reduceNat (pureFns mode eager env) env d X = .ok none) (hu : unfoldDefinition env X = none) :
    whnfLoop (pureFns mode eager env) env d (n + 1) X = .ok X := by
  rw [loop_step h1, hn]; simp only [bind, Except.bind, hu]; rfl

/-- **A run of steps that ends at `W` answers `whnf`**, when its rounds are fewer than the loop's. -/
theorem whnf_of_steps {k : Nat} {X W : Expr} (h : LUp mode eager env d k W X) (hk : k < whnfLoopFuel)
    (hW : ∀ n, whnfLoop (pureFns mode eager env) env d (n + 1) W = .ok W) : whnf mode eager env d X = .ok W := by
  rw [whnf_unfold]
  show whnfLoop (pureFns mode eager env) env d whnfLoopFuel X = _
  have := (h (whnfLoopFuel - k - 1 + 1) W).mp (hW _)
  rwa [show whnfLoopFuel - k - 1 + 1 + k = whnfLoopFuel by omega] at this

end ConLecheX86.Link.Head
