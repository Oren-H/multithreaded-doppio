-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLeche.Kernel.TypeChecker
public import ConLeche.Verify.Shift
public import ConLeche.Verify.EnvWF
public import ConLeche.Verify.Deep
import all ConLeche.Verify.Deep

@[expose] public section

namespace ConLecheX86.Link.UnitBudget

open ConLeche ConLeche.Expr

variable {mode : CheckMode} {eager : Bool} {env : Env}

/-- The answer at the budget `g` of a term that needs `o` (`none`: no budget is enough). -/
def ansB (o : Option Nat) (g : Nat) : Bool := match o with | none => false | some m => decide (m ≤ g)

/-- **All answers of the unit-like test for `E` at the depth `d`.** -/
def AnsAt (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (E : Expr) (o : Option Nat) : Prop :=
  ∀ g, unitLikeLoop (pureFns mode eager env) env g d E = .ok (ansB o g)

/-- **All answers of the field loop** for the `n` fields of `t`. -/
def FAns (mode : CheckMode) (eager : Bool) (env : Env) (n d : Nat) (t : Expr) (o : Option Nat) : Prop :=
  ∀ g, unitLikeFields (pureFns mode eager env) (unitLikeLoop (pureFns mode eager env) env g) n d t = .ok (ansB o g)

theorem ansB_succ (o : Option Nat) (g : Nat) : ansB (o.map (· + 1)) (g + 1) = ansB o g := by
  cases o with
  | none => rfl
  | some m => simp [ansB]

theorem ansB_succ_zero (o : Option Nat) : ansB (o.map (· + 1)) 0 = false := by
  cases o with
  | none => rfl
  | some m => simp [ansB]

/-- The least budget is one number. -/
theorem AnsAt.unique {d : Nat} {E : Expr} {m m' : Nat} (h : AnsAt mode eager env d E (some m)) (h' : AnsAt mode eager env d E (some m')) : m = m' := by
  have h1 := (h m).symm.trans (h' m)
  have h2 := (h m').symm.trans (h' m')
  simp only [ansB, Nat.le_refl, decide_true, Except.ok.injEq] at h1 h2
  have h3 : m' ≤ m := of_decide_eq_true h1.symm
  have h4 : m ≤ m' := of_decide_eq_true h2
  omega

/-- **The answer at a budget that is enough.** -/
theorem AnsAt.full {d : Nat} {E : Expr} {o : Option Nat} (h : AnsAt mode eager env d E o) {G : Nat} (hG : ∀ m, o = some m → m ≤ G) :
    unitLikeLoop (pureFns mode eager env) env G d E = .ok o.isSome := by
  rw [h G]
  cases o with
  | none => rfl
  | some m => simp [ansB, hG m rfl]

/-! ## The depth -/

theorem loop_depth_succ (henv : EnvWF env) {g d : Nat} {E : Expr} (hw : WScoped d E) :
    unitLikeLoop (pureFns mode eager env) env g (d + 1) E = unitLikeLoop (pureFns mode eager env) env g d E := by
  have h := unitLikeLoop_shift henv (shiftClaims (mode := mode) henv eager) (p := d) g d (Nat.le_refl d) hw
  rwa [shiftFrom_eq_self hw.fvarsBelow] at h

theorem loop_depth_le (henv : EnvWF env) {g d₁ d₂ : Nat} (hle : d₁ ≤ d₂) {E : Expr} (hw : WScoped d₁ E) :
    unitLikeLoop (pureFns mode eager env) env g d₂ E = unitLikeLoop (pureFns mode eager env) env g d₁ E := by
  obtain ⟨k, rfl⟩ : ∃ k, d₂ = d₁ + k := ⟨d₂ - d₁, by omega⟩
  clear hle
  induction k with
  | zero => rfl
  | succ k ih => rw [show d₁ + (k + 1) = (d₁ + k) + 1 from rfl, loop_depth_succ henv (hw.mono (by omega)), ih]

/-- **The answers do not depend on the depth.** -/
theorem ansAt_depth (henv : EnvWF env) {d₁ d₂ : Nat} {E : Expr} {o : Option Nat} (h₁ : WScoped d₁ E) (h₂ : WScoped d₂ E)
    (h : AnsAt mode eager env d₁ E o) : AnsAt mode eager env d₂ E o := fun g => by
  rcases Nat.le_total d₁ d₂ with hle | hle
  · rw [loop_depth_le henv hle h₁]; exact h g
  · rw [← loop_depth_le henv hle h₂]; exact h g

/-! ## The steps -/

/-- A `∀`: one step more than its opened body. -/
theorem ans_pi {d : Nat} {E dom body : Expr} {o : Option Nat} (hw : (pureFns mode eager env).whnf d E = .ok (.forallE dom body))
    (h : AnsAt mode eager env (d + 1) (body.instantiate1 (.fvar d dom)) o) : AnsAt mode eager env d E (o.map (· + 1)) := by
  intro g
  cases g with
  | zero => rw [ansB_succ_zero]; rfl
  | succ g =>
    simp only [unitLikeLoop, hw, bind, Except.bind]
    rw [ansB_succ]; exact h g

/-- Any other normal form: one step more than the structure's test. -/
theorem ans_struct {d : Nat} {E w : Expr} {o : Option Nat} (hw : (pureFns mode eager env).whnf d E = .ok w) (hn : ∀ a b, w ≠ .forallE a b)
    (h : ∀ g, unitLikeStruct (pureFns mode eager env) (unitLikeLoop (pureFns mode eager env) env g) env d w = .ok (ansB o g)) :
    AnsAt mode eager env d E (o.map (· + 1)) := by
  intro g
  cases g with
  | zero => rw [ansB_succ_zero]; rfl
  | succ g =>
    simp only [unitLikeLoop, hw, bind, Except.bind]
    rw [ansB_succ]
    cases w <;> first | exact absurd rfl (hn _ _) | exact h g

theorem struct_none {d : Nat} {w : Expr} (h : unitLikeShape env w = none) (g : Nat) :
    unitLikeStruct (pureFns mode eager env) (unitLikeLoop (pureFns mode eager env) env g) env d w = .ok (ansB none g) := by
  unfold unitLikeStruct; rw [h]; rfl

theorem struct_some {d n : Nat} {w tele : Expr} {o : Option Nat} (h : unitLikeShape env w = some (tele, n)) (hf : FAns mode eager env n d tele o) (g : Nat) :
    unitLikeStruct (pureFns mode eager env) (unitLikeLoop (pureFns mode eager env) env g) env d w = .ok (ansB o g) := by
  unfold unitLikeStruct; rw [h]; exact hf g

/-! ## The fields -/

theorem fans_zero {d : Nat} {t : Expr} : FAns mode eager env 0 d t (some 0) := fun g => by simp [unitLikeFields, ansB]; rfl

theorem fans_stop {n d : Nat} {t : Expr} (hn : ∀ a b, t ≠ .forallE a b) : FAns mode eager env (n + 1) d t none := fun g => by
  cases t <;> first | exact absurd rfl (hn _ _) | rfl

/-- A field whose type is a proposition asks nothing more. -/
theorem fans_prop {n d : Nat} {dom body : Expr} {o : Option Nat} (hp : isPropType (pureFns mode eager env) d dom = .ok true)
    (h : FAns mode eager env n (d + 1) (body.instantiate1 (.fvar d dom)) o) : FAns mode eager env (n + 1) d (.forallE dom body) o := fun g => by
  simp only [unitLikeFields, hp, bind, Except.bind, ite_true]; exact h g

/-- A field whose type is not unit-like: no. -/
theorem fans_no {n d : Nat} {dom body : Expr} (hp : isPropType (pureFns mode eager env) d dom = .ok false)
    (hu : AnsAt mode eager env d dom none) : FAns mode eager env (n + 1) d (.forallE dom body) none := fun g => by
  simp only [unitLikeFields, hp, hu g, ansB, bind, Except.bind, Bool.false_eq_true, ite_false]; rfl

/-- The most of two needs. -/
def maxO (m : Nat) : Option Nat → Option Nat | none => none | some k => some (max m k)

/-- A field whose type is unit-like, and the rest. -/
theorem fans_yes {n d m : Nat} {dom body : Expr} {o : Option Nat} (hp : isPropType (pureFns mode eager env) d dom = .ok false)
    (hu : AnsAt mode eager env d dom (some m)) (h : FAns mode eager env n (d + 1) (body.instantiate1 (.fvar d dom)) o) :
    FAns mode eager env (n + 1) d (.forallE dom body) (maxO m o) := fun g => by
  simp only [unitLikeFields, hp, hu g, bind, Except.bind, Bool.false_eq_true, ite_false]
  by_cases hg : m ≤ g
  · rw [show ansB (some m) g = true by simp [ansB, hg]]
    simp only [ite_true]
    rw [h g]
    cases o with
    | none => rfl
    | some k => simp only [ansB, maxO, Nat.max_le, hg, true_and]
  · rw [show ansB (some m) g = false by simp [ansB, hg]]
    cases o with
    | none => rfl
    | some k =>
      have : ¬ max m k ≤ g := by omega
      simp only [ansB, maxO, this, decide_false, Bool.false_eq_true, ite_false]; rfl

/-! ## The count -/

/-- An injection of the first `m` numbers below `N`. -/
theorem inj_le : ∀ (N m : Nat) (f : Nat → Nat), (∀ i, i < m → f i < N) → (∀ i j, i < m → j < m → f i = f j → i = j) → m ≤ N := by
  intro N
  induction N with
  | zero =>
    intro m f h _
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · omega
    · exact absurd (h 0 h0) (Nat.not_lt_zero _)
  | succ N ih =>
    intro m f h hinj
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · omega
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hle : m' ≤ N := by
        refine ih m' (fun i => if f i = N then f m' else f i) (fun i hi => ?_) (fun i j hi hj hij => ?_)
        · have h1 := h i (by omega)
          have h2 := h m' (by omega)
          by_cases hN : f i = N
          · have h3 : f m' ≠ N := fun h' => absurd (hinj i m' (by omega) (by omega) (hN.trans h'.symm)) (by omega)
            simp only [hN, ite_true]; omega
          · simp only [hN, ite_false]; omega
        · by_cases hN : f i = N <;> by_cases hN' : f j = N <;> simp only [hN, hN', ite_true, ite_false] at hij
          · exact hinj i j (by omega) (by omega) (hN.trans hN'.symm)
          · exact absurd (hinj m' j (by omega) (by omega) hij) (by omega)
          · exact absurd (hinj i m' (by omega) (by omega) hij) (by omega)
          · exact hinj i j (by omega) (by omega) hij
      omega

/-- **Every number from 1 to `m` is the least budget of a term that stands** (`W h E`: the term `E` stands at the node `h`). -/
def Dense (mode : CheckMode) (eager : Bool) (env : Env) (W : Nat → Expr → Prop) (m : Nat) : Prop :=
  ∀ k, 1 ≤ k → k ≤ m → ∃ h E d, W h E ∧ WScoped d E ∧ AnsAt mode eager env d E (some k)

theorem Dense.zero {W : Nat → Expr → Prop} : Dense mode eager env W 0 := fun k h1 h2 => by omega

theorem Dense.mono {W W' : Nat → Expr → Prop} (hW : ∀ h E, W h E → W' h E) {m : Nat} (h : Dense mode eager env W m) : Dense mode eager env W' m :=
  fun k h1 h2 => let ⟨a, E, d, hw, hs, ha⟩ := h k h1 h2; ⟨a, E, d, hW a E hw, hs, ha⟩

theorem Dense.max {W : Nat → Expr → Prop} {m k : Nat} (h : Dense mode eager env W m) (h' : Dense mode eager env W k) : Dense mode eager env W (max m k) :=
  fun i h1 h2 => by
    by_cases hi : i ≤ m
    · exact h i h1 hi
    · exact h' i h1 (by omega)

/-- The term that needs one step more than what stands. -/
theorem Dense.succ {W : Nat → Expr → Prop} {m : Nat} (h : Dense mode eager env W m) {a d : Nat} {E : Expr} (hw : W a E) (hs : WScoped d E)
    (ha : AnsAt mode eager env d E (some (m + 1))) : Dense mode eager env W (m + 1) := fun k h1 h2 => by
  by_cases hk : k ≤ m
  · exact h k h1 hk
  · obtain rfl : k = m + 1 := by omega
    exact ⟨a, E, d, hw, hs, ha⟩

/-- **A least budget is at most the number of nodes**, where one node has one least budget. -/
theorem Dense.le {W : Nat → Expr → Prop} {m N : Nat} (h : Dense mode eager env W m)
    (hf : ∀ a E E' d d' k k', W a E → W a E' → WScoped d E → WScoped d' E' → AnsAt mode eager env d E (some k) → AnsAt mode eager env d' E' (some k') → k = k')
    (hN : ∀ a E, W a E → a < N) : m ≤ N := by
  have hc : ∀ i : Nat, ∃ a : Nat, i < m → ∃ E d, W a E ∧ WScoped d E ∧ AnsAt mode eager env d E (some (i + 1)) := fun i => by
    by_cases hi : i < m
    · obtain ⟨a, E, d, hw, hs, ha⟩ := h (i + 1) (by omega) (by omega)
      exact ⟨a, fun _ => ⟨E, d, hw, hs, ha⟩⟩
    · exact ⟨0, fun h' => absurd h' hi⟩
  obtain ⟨f, hfs⟩ := Classical.axiomOfChoice hc
  refine inj_le N m f (fun i hi => ?_) (fun i j hi hj hij => ?_)
  · obtain ⟨E, d, hw, -, -⟩ := hfs i hi; exact hN _ E hw
  · obtain ⟨E, d, hw, hs, ha⟩ := hfs i hi
    obtain ⟨E', d', hw', hs', ha'⟩ := hfs j hj
    rw [← hij] at hw'
    have := hf _ _ _ _ _ _ _ hw hw' hs hs' ha ha'
    omega

end ConLecheX86.Link.UnitBudget
