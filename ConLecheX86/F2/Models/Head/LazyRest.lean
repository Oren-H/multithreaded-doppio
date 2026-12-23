module

public import ConLecheX86.F2.Models.Head.Lazy
public import ConLecheX86.F2.Models.Head.Sim

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche

variable {mode : CheckMode} {eager : Bool} {env : Env} {d : Nat}

variable (mode eager env d) in
/-- The operations of the literals say nothing about the pair, where con-leche asks them. -/
def FoldNone (a b : Expr) : Prop :=
  (eager || (!a.hasFvar && !b.hasFvar)) = true →
    reduceNat (pureFns mode eager env) env d a = .ok none ∧ reduceNat (pureFns mode eager env) env d b = .ok none

/-- **One round of the loop** where the offsets and the operations say nothing. -/
theorem lazyTurn {n : Nat} {a b : Expr} (ho : defeqOffset (pureFns mode eager env) d a b = .ok none) (hf : FoldNone mode eager env d a b) :
    lazyDeltaReduction mode eager (pureFns mode eager env) env d (n + 1) a b = (do
      match ← lazyDeltaStep mode (pureFns mode eager env) env d a b with
      | .cont a' b' => lazyDeltaReduction mode eager (pureFns mode eager env) env d n a' b'
      | .eq => pure (.verdict true)
      | .diff => pure (.verdict false)
      | .unknown => pure (.unknown a b)) := by
  rw [lazyDeltaReduction]
  by_cases hc : (eager || (!a.hasFvar && !b.hasFvar)) = true
  · obtain ⟨hna, hnb⟩ := hf hc
    simp only [hc, ↓reduceIte, bind, Except.bind, ho, hna, hnb]
    rfl
  · simp only [hc, bind, Except.bind, ho, pure, Except.pure]
    rfl

/-- A round that ends in the quick test of a new pair. -/
theorem lazyTurn_quick {n : Nat} {a b a₃ b₃ : Expr} (ho : defeqOffset (pureFns mode eager env) d a b = .ok none) (hf : FoldNone mode eager env d a b)
    (hs : lazyDeltaStep mode (pureFns mode eager env) env d a b = deltaQuick mode (pureFns mode eager env) d a₃ b₃) :
    rest mode eager env d (n + 1) a b = quickRest mode eager env d n a₃ b₃ := by
  unfold rest quickRest
  rw [lazyTurn ho hf, hs]
  unfold deltaQuick
  cases hq : quickDefEq mode (pureFns mode eager env) d a₃ b₃ with
  | error e => rfl
  | ok o =>
    cases o with
    | none => rfl
    | some v => cases v <;> rfl

/-- A round in which neither side unfolds. -/
theorem lazyTurn_unknown {n : Nat} {a b : Expr} (ho : defeqOffset (pureFns mode eager env) d a b = .ok none) (hf : FoldNone mode eager env d a b)
    (hs : lazyDeltaStep mode (pureFns mode eager env) env d a b = .ok .unknown) :
    rest mode eager env d (n + 1) a b = tail mode eager env d a b := by
  unfold rest; rw [lazyTurn ho hf, hs]; rfl

/-- A round that says yes: the spines. -/
theorem lazyTurn_eq {n : Nat} {a b : Expr} (ho : defeqOffset (pureFns mode eager env) d a b = .ok none) (hf : FoldNone mode eager env d a b)
    (hs : lazyDeltaStep mode (pureFns mode eager env) env d a b = .ok .eq) : rest mode eager env d (n + 1) a b = .ok true := by
  unfold rest; rw [lazyTurn ho hf, hs]; rfl

/-! ## Both sides unfolded at one definition -/

variable (mode eager env d) in
/-- **What the loop has found before it unfolds both sides**, the two heads being definitions with the hint `hint`: the offsets and the operations say nothing, and
the spines are not asked or say no. -/
structure Asked (hint : ReducibilityHint) (a b : Expr) : Prop where
  offset : defeqOffset (pureFns mode eager env) d a b = .ok none
  nat : FoldNone mode eager env d a b
  spine : (if (ReducibilityHint.sameRegular hint hint && sameConstHeads a b) = true then defeqSpine (pureFns mode eager env) env d a b else pure false) = .ok false

/-- Two applications of one definition are both unfolded. -/
theorem Asked.unfold {n : Nat} {K : Name} {us : List Level} {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint} {xs ys : List Expr} {a b : Expr}
    (hq : Asked mode eager env d hint (Expr.mkAppN (.const K us) xs) (Expr.mkAppN (.const K us) ys)) (hf : env.find? K = some (.defnInfo cv v hint))
    (hl : us.length = cv.levelParams.length) (h1 : whnfCore mode eager env d (Expr.mkAppN (v.instantiateLevelParams cv.levelParams us) xs) true = .ok a)
    (h2 : whnfCore mode eager env d (Expr.mkAppN (v.instantiateLevelParams cv.levelParams us) ys) true = .ok b) :
    rest mode eager env d (n + 1) (Expr.mkAppN (.const K us) xs) (Expr.mkAppN (.const K us) ys) = quickRest mode eager env d n a b := by
  have h1' : (pureFns mode eager env).whnfCore true d (Expr.mkAppN (v.instantiateLevelParams cv.levelParams us) xs) = .ok a := h1
  have h2' : (pureFns mode eager env).whnfCore true d (Expr.mkAppN (v.instantiateLevelParams cv.levelParams us) ys) = .ok b := h2
  refine lazyTurn_quick hq.offset hq.nat ?_
  unfold lazyDeltaStep
  rw [unfoldable_defn hf hl xs, unfoldable_defn hf hl ys]
  simp only [headHint_defn hf, hint_lt_self, Bool.false_eq_true, ↓reduceIte]
  rw [hq.spine]
  simp only [bind, Except.bind, Bool.false_eq_true, ↓reduceIte, unfold_defn hf hl, h1', h2']

/-! ## The other side while one side is unfolded -/

/-- **The side that waits**: an application that answers none of the questions between two unfoldings: no projection that still reduces at its head, no name of
an operation, no successor. -/
structure Waits (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (b : Expr) : Prop where
  app : IsApp b
  proj : tryUnfoldProjApp (pureFns mode eager env) d b = .ok none
  head : ∀ K us, b.getAppFn = .const K us → us = [] → K ≠ natSuccName
  noNat : reduceNat (pureFns mode eager env) env d b = .ok none

/-- **A definition that the loop unfolds again**: an application headed by a definition with its number of levels, no operation of the literals, its hint above the other
side's when that side unfolds too. -/
def Again (env : Env) (b x : Expr) : Prop :=
  ∃ K us cv v hint xs, x = Expr.mkAppN (.const K us) xs ∧ xs ≠ [] ∧ env.find? K = some (.defnInfo cv v hint) ∧ us.length = cv.levelParams.length ∧ NoOp K ∧
    (unfoldableHead env b = true → ReducibilityHint.lt (headHint env b) hint = true)

theorem isApp_not_str {b x : Expr} (hb : IsApp b) : strOfListExpand env b x = none := by
  obtain ⟨f, y, rfl⟩ := hb
  unfold strOfListExpand
  rfl

/-- The hint test cannot hold both ways. -/
theorem hint_lt_asymm {h h' : ReducibilityHint} (hl : ReducibilityHint.lt h h' = true) : ReducibilityHint.lt h' h = false := by
  cases h <;> cases h' <;> simp_all [ReducibilityHint.lt] <;> omega

/-- The step unfolds the first side again. -/
theorem step_againA {b x X₂ W : Expr} (hb : Waits mode eager env d b) (hx : Again env b x) (hu : unfoldDefinition env x = some X₂)
    (hW : whnfCore mode eager env d X₂ true = .ok W) :
    lazyDeltaStep mode (pureFns mode eager env) env d x b = deltaQuick mode (pureFns mode eager env) d W b := by
  obtain ⟨K, us, cv, v, hint, xs, rfl, -, hK, hl, -, hr⟩ := hx
  have hW' : (pureFns mode eager env).whnfCore true d X₂ = .ok W := hW
  unfold lazyDeltaStep
  rw [unfoldable_defn hK hl xs]
  cases hub : unfoldableHead env b with
  | false => simp only [isApp_not_str hb.app, hb.proj, bind, Except.bind, hu, hW']
  | true => simp only [headHint_defn hK xs, hr hub, ↓reduceIte, hu, bind, Except.bind, hW']

theorem step_againB {a x X₂ W : Expr} (ha : Waits mode eager env d a) (hx : Again env a x) (hu : unfoldDefinition env x = some X₂)
    (hW : whnfCore mode eager env d X₂ true = .ok W) :
    lazyDeltaStep mode (pureFns mode eager env) env d a x = deltaQuick mode (pureFns mode eager env) d a W := by
  obtain ⟨K, us, cv, v, hint, xs, rfl, -, hK, hl, -, hr⟩ := hx
  have hW' : (pureFns mode eager env).whnfCore true d X₂ = .ok W := hW
  unfold lazyDeltaStep
  rw [unfoldable_defn hK hl xs]
  cases hua : unfoldableHead env a with
  | false => simp only [isApp_not_str ha.app, ha.proj, bind, Except.bind, hu, hW']
  | true => simp only [headHint_defn hK xs, hr hua, hint_lt_asymm (hr hua), Bool.false_eq_true, ↓reduceIte, hu, bind, Except.bind, hW']

/-- Between two unfoldings the quick test, the offsets and the operations say nothing. -/
theorem again_quiet {b x : Expr} (hb : Waits mode eager env d b) (hx : Again env b x) :
    IsApp x ∧ defeqOffset (pureFns mode eager env) d x b = .ok none ∧ defeqOffset (pureFns mode eager env) d b x = .ok none ∧
      FoldNone mode eager env d x b ∧ FoldNone mode eager env d b x := by
  obtain ⟨K, us, cv, v, hint, xs, rfl, hxs, hK, hl, hN, -⟩ := hx
  have hax : IsApp (Expr.mkAppN (.const K us) xs) := isApp_mkAppN hxs
  have hnx := reduceNat_const (r := pureFns mode eager env) (env := env) (d := d) (us := us) hN.1 hN.2.1 hN.2.2 xs
  refine ⟨hax, offset_none (fun K' y h => ?_) hax hb.app, offset_none (fun K' y h => ?_) hb.app hax, fun _ => ⟨hnx, hb.noNat⟩, fun _ => ⟨hb.noNat, hnx⟩⟩
  · have := congrArg Expr.getAppFn h
    rw [getAppFn_const] at this; cases this; exact hN.1
  · exact hb.head K' [] (by rw [h]; rfl) rfl

/-- **The first side is unfolded several times**: `X₂` is the unfolded first side, `W` its normal form behind `j` more unfoldings. The first round is given by its step. -/
theorem rest_chainA {b : Expr} (hb : Waits mode eager env d b) : ∀ {j : Nat} {X₂ W : Expr}, CoreChain mode eager env true d (Again env b) j X₂ W →
    ∀ (n : Nat) {a : Expr}, defeqOffset (pureFns mode eager env) d a b = .ok none → FoldNone mode eager env d a b →
      (∀ W₁, whnfCore mode eager env d X₂ true = .ok W₁ → lazyDeltaStep mode (pureFns mode eager env) env d a b = deltaQuick mode (pureFns mode eager env) d W₁ b) →
      rest mode eager env d (n + 1 + j) a b = quickRest mode eager env d n W b
  | _, _, _, .done h, n, a, ho, hf, hs => lazyTurn_quick ho hf (hs _ h)
  | _, _, _, .next (k := j) (W := W₁) h hP hd hc, n, a, ho, hf, hs => by
    obtain ⟨hax, ho', -, hf', -⟩ := again_quiet hb hP
    have h1 := lazyTurn_quick (n := n + 1 + j) ho hf (hs _ h)
    rw [show n + 1 + (j + 1) = n + 1 + j + 1 by omega, h1]
    have ih := rest_chainA hb hc n ho' hf' (fun W₂ hW₂ => step_againA hb hP hd hW₂)
    unfold quickRest
    by_cases hne : W₁ = b
    ·
      subst hne
      exfalso
      obtain ⟨K, us, cv, v, hint, xs, rfl, -, hK, hl, -, hr⟩ := hP
      have := hr (unfoldable_defn hK hl xs)
      rw [headHint_defn hK xs, hint_lt_self] at this; cases this
    · rw [quick_app hax hb.app hne]
      simp only [bind, Except.bind]
      rw [ih]; rfl

/-- **The second side is unfolded several times.** -/
theorem rest_chainB {a : Expr} (ha : Waits mode eager env d a) : ∀ {j : Nat} {X₂ W : Expr}, CoreChain mode eager env true d (Again env a) j X₂ W →
    ∀ (n : Nat) {b : Expr}, defeqOffset (pureFns mode eager env) d a b = .ok none → FoldNone mode eager env d a b →
      (∀ W₁, whnfCore mode eager env d X₂ true = .ok W₁ → lazyDeltaStep mode (pureFns mode eager env) env d a b = deltaQuick mode (pureFns mode eager env) d a W₁) →
      rest mode eager env d (n + 1 + j) a b = quickRest mode eager env d n a W
  | _, _, _, .done h, n, b, ho, hf, hs => lazyTurn_quick ho hf (hs _ h)
  | _, _, _, .next (k := j) (W := W₁) h hP hd hc, n, b, ho, hf, hs => by
    obtain ⟨hax, -, ho', -, hf'⟩ := again_quiet ha hP
    have h1 := lazyTurn_quick (n := n + 1 + j) ho hf (hs _ h)
    rw [show n + 1 + (j + 1) = n + 1 + j + 1 by omega, h1]
    have ih := rest_chainB ha hc n ho' hf' (fun W₂ hW₂ => step_againB ha hP hd hW₂)
    unfold quickRest
    by_cases hne : a = W₁
    · subst hne
      exfalso
      obtain ⟨K, us, cv, v, hint, xs, rfl, -, hK, hl, -, hr⟩ := hP
      have := hr (unfoldable_defn hK hl xs)
      rw [headHint_defn hK xs, hint_lt_self] at this; cases this
    · rw [quick_app ha.app hax hne]
      simp only [bind, Except.bind]
      rw [ih]; rfl

end ConLecheX86.Link.Head
