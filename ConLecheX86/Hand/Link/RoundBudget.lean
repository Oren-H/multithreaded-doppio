-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLeche.Kernel.TypeChecker
public import ConLeche.Verify.Shift
public import ConLeche.Verify.EnvWF
public import ConLeche.Verify.Deep
public import ConLecheX86.Hand.Link.UnitBudget
public import ConLecheX86.M3k.OwnRounds
import all ConLeche.Verify.Deep

@[expose] public section

namespace ConLecheX86.Link.RoundBudget

open ConLeche ConLeche.Expr ConLecheX86.Link.UnitBudget

variable {mode : CheckMode} {eager : Bool} {env : Env}

/-- con-leche's loop at the budget `n`. -/
abbrev loopAt (mode : CheckMode) (eager : Bool) (env : Env) (n d : Nat) (E : Expr) : CheckM Expr := whnfLoop (pureFns mode eager env) env d n E

/-- The rounds that lie before a kept answer is met. -/
def hitRounds : Nat := 65537

/-- **`n` is the least number of rounds with which the loop answers for `E` at the depth `d`.** -/
def Rounds (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (E : Expr) (n : Nat) : Prop :=
  (∃ w, loopAt mode eager env n d E = .ok w) ∧ ∀ m, m < n → ¬ ∃ w, loopAt mode eager env m d E = .ok w

/-! ## More rounds -/

theorem loop_succ {r : CoreFns} : ∀ (n : Nat) {d : Nat} {E w : Expr}, whnfLoop r env d n E = .ok w → whnfLoop r env d (n + 1) E = .ok w := by
  intro n
  induction n with
  | zero => intro d E w h; exact nomatch h
  | succ n ih =>
    intro d E w h
    rw [whnfLoop] at h ⊢
    unfold whnfStep at h ⊢
    cases h1 : r.whnfCore false d E with
    | error e => rw [h1] at h; exact nomatch h
    | ok E₁ =>
      rw [h1] at h
      simp only [bind, Except.bind] at h ⊢
      cases h2 : reduceNat r env d E₁ with
      | error e => rw [h2] at h; exact nomatch h
      | ok o =>
        rw [h2] at h
        simp only at h ⊢
        cases o with
        | some E₂ =>
          simp only at h ⊢
          split at h
          · rename_i hl; rw [ite_eq_left hl]; exact h
          · rename_i hl; rw [ite_eq_right hl]; exact ih h
        | none =>
          simp only at h ⊢
          cases h3 : unfoldDefinition env E₁ with
          | none => rw [h3] at h; exact h
          | some E₂ => rw [h3] at h; exact ih h

/-- **An answer stays with more rounds.** -/
theorem loop_mono {r : CoreFns} {n n' : Nat} (hle : n ≤ n') {d : Nat} {E w : Expr} (h : whnfLoop r env d n E = .ok w) : whnfLoop r env d n' E = .ok w := by
  induction hle with
  | refl => exact h
  | step _ ih => exact loop_succ _ ih

/-- Two answers of one term are one answer, whatever the rounds. -/
theorem loop_det {r : CoreFns} {n n' d : Nat} {E w w' : Expr} (h : whnfLoop r env d n E = .ok w) (h' : whnfLoop r env d n' E = .ok w') : w = w' :=
  Except.ok.inj ((loop_mono (Nat.le_max_left n n') h).symm.trans (loop_mono (Nat.le_max_right n n') h'))

/-! ## The least number -/

theorem Rounds.unique {d : Nat} {E : Expr} {n n' : Nat} (h : Rounds mode eager env d E n) (h' : Rounds mode eager env d E n') : n = n' := by
  rcases Nat.lt_trichotomy n n' with h1 | h1 | h1
  · exact absurd h.1 (h'.2 n h1)
  · exact h1
  · exact absurd h'.1 (h.2 n' h1)

/-- A term that is answered has a least number. -/
theorem rounds_of_ok {d : Nat} {E : Expr} : ∀ {m : Nat} {w : Expr}, loopAt mode eager env m d E = .ok w → ∃ n, n ≤ m ∧ Rounds mode eager env d E n := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro w h
    by_cases hex : ∃ k, k < m ∧ ∃ w, loopAt mode eager env k d E = .ok w
    · obtain ⟨k, hk, w', hw'⟩ := hex
      obtain ⟨n, h1, h2⟩ := ih k hk hw'
      exact ⟨n, by omega, h2⟩
    · exact ⟨m, Nat.le_refl m, ⟨w, h⟩, fun k hk h' => hex ⟨k, hk, h'⟩⟩

/-- **con-leche's own answer**, where the least number is inside its budget. -/
theorem Rounds.whnf {d : Nat} {E : Expr} {n m : Nat} (h : Rounds mode eager env d E n) (hn : n ≤ whnfLoopFuel) {w : Expr}
    (hw : loopAt mode eager env m d E = .ok w) : loopAt mode eager env whnfLoopFuel d E = .ok w := by
  obtain ⟨w', hw'⟩ := h.1
  rw [loop_det hw hw']; exact loop_mono hn hw'

/-- Two terms that are answered by the same budgets have the same least number. -/
theorem rounds_congr {env' : Env} {d d' : Nat} {E E' : Expr}
    (h : ∀ n, (∃ w, loopAt mode eager env n d E = .ok w) ↔ ∃ w, loopAt mode eager env' n d' E' = .ok w) {n : Nat} :
    Rounds mode eager env d E n ↔ Rounds mode eager env' d' E' n :=
  ⟨fun h' => ⟨(h n).mp h'.1, fun m hm hw => h'.2 m hm ((h m).mpr hw)⟩, fun h' => ⟨(h n).mpr h'.1, fun m hm hw => h'.2 m hm ((h m).mp hw)⟩⟩

/-! ## The depth -/

theorem ok_map {x : CheckM Expr} {f : Expr → Expr} : (∃ w, x.map f = .ok w) ↔ ∃ w, x = .ok w := by
  cases x with
  | error e => exact ⟨fun ⟨_, h⟩ => (nomatch h), fun ⟨_, h⟩ => (nomatch h)⟩
  | ok v => exact ⟨fun _ => ⟨v, rfl⟩, fun _ => ⟨f v, rfl⟩⟩

theorem ok_depth_succ (henv : EnvWF env) {n d : Nat} {E : Expr} (hw : WScoped d E) :
    (∃ w, loopAt mode eager env n (d + 1) E = .ok w) ↔ ∃ w, loopAt mode eager env n d E = .ok w := by
  have h := whnfLoop_shift henv (shiftClaims (mode := mode) henv eager) n (Nat.le_refl d) hw
  rw [shiftFrom_eq_self hw.fvarsBelow] at h
  rw [show loopAt mode eager env n (d + 1) E = _ from h]; exact ok_map

theorem ok_depth_le (henv : EnvWF env) {n d₁ d₂ : Nat} (hle : d₁ ≤ d₂) {E : Expr} (hw : WScoped d₁ E) :
    (∃ w, loopAt mode eager env n d₂ E = .ok w) ↔ ∃ w, loopAt mode eager env n d₁ E = .ok w := by
  obtain ⟨k, rfl⟩ : ∃ k, d₂ = d₁ + k := ⟨d₂ - d₁, by omega⟩
  clear hle
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => exact (ok_depth_succ henv (hw.mono (Nat.le_add_right d₁ k))).trans ih

/-- **The least number does not depend on the depth.** -/
theorem rounds_depth (henv : EnvWF env) {d₁ d₂ : Nat} {E : Expr} {n : Nat} (h₁ : WScoped d₁ E) (h₂ : WScoped d₂ E)
    (h : Rounds mode eager env d₁ E n) : Rounds mode eager env d₂ E n := by
  refine (rounds_congr fun m => ?_).mp h
  rcases Nat.le_total d₁ d₂ with hle | hle
  · exact (ok_depth_le henv hle h₁).symm
  · exact ok_depth_le henv hle h₂

/-! ## No gap -/

/-- **Above `ownRounds`, no `hitRounds` numbers below `n` without the least number of a term that stands** (`W h E`: the term `E` stands at the node `h`). -/
def NoGap (mode : CheckMode) (eager : Bool) (env : Env) (W : Nat → Expr → Prop) (n : Nat) : Prop :=
  ∀ y, ownRounds ≤ y → y < n → ∃ h E d m, W h E ∧ WScoped d E ∧ Rounds mode eager env d E m ∧ y < m ∧ m ≤ y + hitRounds

theorem NoGap.own {W : Nat → Expr → Prop} {n : Nat} (h : n ≤ ownRounds) : NoGap mode eager env W n := fun y h1 h2 => by omega

theorem NoGap.mono {W W' : Nat → Expr → Prop} (hW : ∀ h E, W h E → W' h E) {n : Nat} (h : NoGap mode eager env W n) : NoGap mode eager env W' n :=
  fun y h1 h2 => let ⟨a, E, d, m, hw, hr⟩ := h y h1 h2; ⟨a, E, d, m, hW a E hw, hr⟩

/-- **A term that is answered through one that has no gap has none.** -/
theorem NoGap.hit {W : Nat → Expr → Prop} {n m : Nat} (h : NoGap mode eager env W n) {a d : Nat} {E : Expr} (hw : W a E) (hs : WScoped d E)
    (hr : Rounds mode eager env d E m) (hm : m ≤ n + hitRounds) : NoGap mode eager env W m := fun y h1 h2 => by
  rcases Nat.lt_or_ge y n with h3 | h3
  · exact h y h1 h3
  · exact ⟨a, E, d, m, hw, hs, hr, h2, by omega⟩

/-- **Without a gap the number is bounded by the nodes**, where one node has one least number. -/
theorem NoGap.le {W : Nat → Expr → Prop} {n N : Nat} (h : NoGap mode eager env W n)
    (hf : ∀ a E E' d d' k k', W a E → W a E' → WScoped d E → WScoped d' E' → Rounds mode eager env d E k → Rounds mode eager env d' E' k' → k = k')
    (hN : ∀ a E, W a E → a < N) : n ≤ ownRounds + hitRounds * N := by
  rcases Nat.lt_or_ge (ownRounds + hitRounds * N) n with hlt | hge
  · exfalso
    have hc : ∀ i : Nat, ∃ a : Nat, i < N + 1 → ∃ E d m, W a E ∧ WScoped d E ∧ Rounds mode eager env d E m ∧ ownRounds + hitRounds * i < m ∧
        m ≤ ownRounds + hitRounds * i + hitRounds := fun i => by
      by_cases hi : i < N + 1
      · have h1 : hitRounds * i ≤ hitRounds * N := Nat.mul_le_mul_left _ (by omega)
        obtain ⟨a, E, d, m, hw⟩ := h (ownRounds + hitRounds * i) (Nat.le_add_right _ _) (by omega)
        exact ⟨a, fun _ => ⟨E, d, m, hw⟩⟩
      · exact ⟨0, fun h' => absurd h' hi⟩
    obtain ⟨f, hfs⟩ := Classical.axiomOfChoice hc
    have := inj_le N (N + 1) f (fun i hi => let ⟨E, _, _, hw, _⟩ := hfs i hi; hN _ E hw) (fun i j hi hj hij => by
      obtain ⟨E, d, m, hw, hs, hr, h1, h2⟩ := hfs i hi
      obtain ⟨E', d', m', hw', hs', hr', h1', h2'⟩ := hfs j hj
      rw [← hij] at hw'
      have hmm := hf _ _ _ _ _ _ _ hw hw' hs hs' hr hr'
      rcases Nat.lt_trichotomy i j with h3 | h3 | h3
      · have h4 : hitRounds * i + hitRounds ≤ hitRounds * j := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h3
        omega
      · exact h3
      · have h4 : hitRounds * j + hitRounds ≤ hitRounds * i := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h3
        omega)
    omega
  · exact hge

end ConLecheX86.Link.RoundBudget
