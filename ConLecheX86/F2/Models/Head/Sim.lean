-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.F2.Models.Head.Ends
import ConLeche.Verify.Level

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche

variable (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat)

/-- **Con-leche's comparison answers yes.** -/
def E (a b : Expr) : Prop := isDefEqCore mode eager env d a b = .ok true

/-- The two heads' records say the same about 'is it a proof', and they say it. -/
def Known (a b : Expr) : Prop := ∃ pw, proofPW env.find? env.findTable? a = some pw ∧ proofPW env.find? env.findTable? b = some pw

/-- An application. -/
def IsApp (a : Expr) : Prop := ∃ f x, a = .app f x

/-- No operation of con-leche's literals, and not `Nat.succ`. -/
def NoOp (K : Name) : Prop := K ≠ natSuccName ∧ K ≠ byteArraySizeName ∧ K ∉ natBinNames

mutual
/-- **A new comparison of two terms in step.** -/
inductive Ask : Expr → Expr → Prop
  | same (a : Expr) : Ask a a
  | yes {a b : Expr} : E mode eager env d a b → Ask a b
  | new {a b a' b' : Expr} {k : Nat} : IsApp a → IsApp b → Known env a b → ctorTarget env a = none → ctorTarget env b = none →
      whnfCore mode eager env d a true = .ok a' → whnfCore mode eager env d b true = .ok b' → k < defeqLoopFuel → Loop k a' b' → Ask a b
  | ctor {K : Name} {us : List Level} {cv : ConstantVal} {nP nF : Nat} {T : Name} {xs ys : List Expr} : env.find? K = some (.ctorInfo cv nP nF T) →
      NoOp K → Known env (Expr.mkAppN (.const K us) xs) (Expr.mkAppN (.const K us) ys) → Asks xs ys →
      Ask (Expr.mkAppN (.const K us) xs) (Expr.mkAppN (.const K us) ys)
  | succ {us : List Level} {cv : ConstantVal} {nP nF : Nat} {xs ys : List Expr} : env.find? natSuccName = some (.ctorInfo cv nP nF natName) →
      Known env (Expr.mkAppN (.const natSuccName us) xs) (Expr.mkAppN (.const natSuccName us) ys) → Asks xs ys →
      Ask (Expr.mkAppN (.const natSuccName us) xs) (Expr.mkAppN (.const natSuccName us) ys)
/-- The arguments in pairs. -/
inductive Asks : List Expr → List Expr → Prop
  | nil : Asks [] []
  | cons {a b : Expr} {as bs : List Expr} : Ask a b → Asks as bs → Asks (a :: as) (b :: bs)
/-- **Two terms in step in the loop of the lazy unfoldings**, before its quick test. -/
inductive Loop : Nat → Expr → Expr → Prop
  | same (a : Expr) : Loop 0 a a
  | inert {K : Name} {us : List Level} {xs ys : List Expr} : (∀ cv v h, env.find? K ≠ some (.defnInfo cv v h)) → NoOp K → Asks xs ys →
      Loop 0 (Expr.mkAppN (.const K us) xs) (Expr.mkAppN (.const K us) ys)
  | succ {us : List Level} {xs ys : List Expr} : (∀ cv v h, env.find? natSuccName ≠ some (.defnInfo cv v h)) → Asks xs ys →
      Loop 0 (Expr.mkAppN (.const natSuccName us) xs) (Expr.mkAppN (.const natSuccName us) ys)
  | stuck {H : Expr} {xs ys : List Expr} : (∀ K us, H.getAppFn ≠ .const K us) → (∀ t b, H ≠ .lam t b) → (∀ f x, H ≠ .app f x) →
      whnfCore mode eager env d H false = .ok H → Asks xs ys → Loop 0 (Expr.mkAppN H xs) (Expr.mkAppN H ys)
  | regular {K : Name} {us : List Level} {cv : ConstantVal} {v : Expr} {h : Nat} {xs ys : List Expr} : env.find? K = some (.defnInfo cv v (.regular h)) →
      us.length = cv.levelParams.length → NoOp K → Asks xs ys → Loop 0 (Expr.mkAppN (.const K us) xs) (Expr.mkAppN (.const K us) ys)
  | unfold {K : Name} {us : List Level} {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint} {xs ys : List Expr} {a b : Expr} {k : Nat} :
      env.find? K = some (.defnInfo cv v hint) → us.length = cv.levelParams.length → (∀ h, hint ≠ .regular h) → NoOp K → xs.length = ys.length →
      whnfCore mode eager env d (Expr.mkAppN (v.instantiateLevelParams cv.levelParams us) xs) true = .ok a →
      whnfCore mode eager env d (Expr.mkAppN (v.instantiateLevelParams cv.levelParams us) ys) true = .ok b →
      Loop k a b → Loop (k + 1) (Expr.mkAppN (.const K us) xs) (Expr.mkAppN (.const K us) ys)
  | field {sn sn' : Name} {i i' : Nat} {S S' a b : Expr} {xs ys : List Expr} : xs ≠ [] → ys ≠ [] →
      whnfCore mode eager env d (Expr.mkAppN (.proj sn i S) xs) false = .ok a → whnfCore mode eager env d (Expr.mkAppN (.proj sn' i' S') ys) false = .ok b →
      ¬(a = Expr.mkAppN (.proj sn i S) xs ∧ b = Expr.mkAppN (.proj sn' i' S') ys) → Ask a b →
      Loop 0 (Expr.mkAppN (.proj sn i S) xs) (Expr.mkAppN (.proj sn' i' S') ys)
end

variable {mode eager env d}

/-! ## Small facts -/

theorem isEquivList_refl : ∀ us : List Level, Level.isEquivList us us = true
  | [] => rfl
  | u :: us => by
    simp only [Level.isEquivList, Bool.and_eq_true]
    exact ⟨Level.isEquiv_of_beq (beq_self_eq_true u), isEquivList_refl us⟩

theorem isApp_mkAppN {H : Expr} {xs : List Expr} (h : xs ≠ []) : IsApp (Expr.mkAppN H xs) := by
  obtain ⟨as, a, rfl⟩ : ∃ as a, xs = as ++ [a] := ⟨xs.dropLast, xs.getLast h, (List.dropLast_concat_getLast _).symm⟩
  exact ⟨Expr.mkAppN H as, a, mkAppN_snoc H as a⟩

theorem getAppFn_const (K : Name) (us : List Level) (xs : List Expr) : (Expr.mkAppN (.const K us) xs).getAppFn = .const K us := by
  rw [Expr.getAppFn_mkAppN]; rfl

theorem getAppArgs_mk {H : Expr} (hH : ∀ f x, H ≠ .app f x) (xs : List Expr) : (Expr.mkAppN H xs).getAppArgs = xs := by
  rw [Expr.getAppArgs_mkAppN]
  cases H with
  | app f x => exact absurd rfl (hH f x)
  | _ => simp [Expr.getAppArgs]

theorem getAppFn_mk {H : Expr} (hH : ∀ f x, H ≠ .app f x) (xs : List Expr) : (Expr.mkAppN H xs).getAppFn = H := by
  rw [Expr.getAppFn_mkAppN]
  cases H with
  | app f x => exact absurd rfl (hH f x)
  | _ => rfl

/-- The quick test on two applications. -/
theorem quick_app {r : CoreFns} {a b : Expr} (ha : IsApp a) (hb : IsApp b) (h : a ≠ b) : quickDefEq mode r d a b = .ok none := by
  obtain ⟨f, x, rfl⟩ := ha
  obtain ⟨g, y, rfl⟩ := hb
  unfold quickDefEq
  rw [ite_eq_right (by simpa using h)]; rfl

theorem quick_same {r : CoreFns} (a : Expr) : quickDefEq mode r d a a = .ok (some true) := by
  unfold quickDefEq
  rw [ite_eq_left (beq_self_eq_true a)]; rfl

theorem defeq_same (a : Expr) : E mode eager env d a a := by
  unfold E
  rw [isDefEqCore_unfold]
  unfold defeqBody
  simp only [beq_self_eq_true, ↓reduceIte]; rfl

/-- The proof question where the records answer. -/
theorem propIrrel_known {r : CoreFns} {a b : Expr} (h : Known env a b) : ∃ v, propIrrel r env d a b = .ok v := by
  obtain ⟨pw, ha, hb⟩ := h
  unfold propIrrel
  simp only [notProofFast, isProofFast, ha, hb]
  cases pw.isProp
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-! ## The loop, named -/

variable (mode eager env d) in
/-- The comparison behind the loop. -/
def tail (a b : Expr) : CheckM Bool := do
  if ← defeqProjPair mode (pureFns mode eager env) env d a b then pure true else
  if !a.headIsProj && !b.headIsProj then defeqStuck mode (pureFns mode eager env) env d a b else
  let a₂ ← whnfCore mode eager env d a false
  let b₂ ← whnfCore mode eager env d b false
  if a₂ == a && b₂ == b then defeqStuck mode (pureFns mode eager env) env d a b
  else isDefEqCore mode eager env d a₂ b₂

variable (mode eager env d) in
/-- The loop with `n` unfoldings left, and what stands behind it. -/
def rest (n : Nat) (a b : Expr) : CheckM Bool := do
  match ← lazyDeltaReduction mode eager (pureFns mode eager env) env d n a b with
  | .verdict v => pure v
  | .unknown a₁ b₁ => tail mode eager env d a₁ b₁

variable (mode eager env d) in
/-- The quick test, then the loop. -/
def quickRest (n : Nat) (a b : Expr) : CheckM Bool := do
  match ← quickDefEq mode (pureFns mode eager env) d a b with
  | some v => pure v
  | none => rest mode eager env d n a b

/-- `defeqLazy` in these names. -/
theorem defeqLazy_eq (a b : Expr) : defeqLazy mode eager (pureFns mode eager env) env d a b = (do
    match ← quickDefEq mode (pureFns mode eager env) d a b with
    | some v => pure v
    | none =>
      if ← propIrrel (pureFns mode eager env) env d a b then pure true else
      let a' ← whnfCore mode eager env d a true
      let b' ← whnfCore mode eager env d b true
      quickRest mode eager env d defeqLoopFuel a' b') := rfl

/-- Two applications with known records, their cheap normal forms and a loop that says yes. -/
theorem defeqLazy_yes {a b a' b' : Expr} (ha : IsApp a) (hb : IsApp b) (hk : Known env a b) (h1 : whnfCore mode eager env d a true = .ok a')
    (h2 : whnfCore mode eager env d b true = .ok b') (hl : quickRest mode eager env d defeqLoopFuel a' b' = .ok true) :
    defeqLazy mode eager (pureFns mode eager env) env d a b = .ok true := by
  rw [defeqLazy_eq]
  by_cases hab : a = b
  · subst hab; rw [quick_same]; rfl
  · rw [quick_app ha hb hab]
    obtain ⟨v, hv⟩ := propIrrel_known (r := pureFns mode eager env) (d := d) hk
    simp only [bind, Except.bind, hv, h1, h2]
    cases v
    · exact hl
    · rfl

/-- **One turn of the loop** where the offsets and the operations say nothing. -/
theorem turn {n : Nat} {a b : Expr} (ho : defeqOffset (pureFns mode eager env) d a b = .ok none)
    (hna : reduceNat (pureFns mode eager env) env d a = .ok none) (hnb : reduceNat (pureFns mode eager env) env d b = .ok none) :
    lazyDeltaReduction mode eager (pureFns mode eager env) env d (n + 1) a b = (do
      match ← lazyDeltaStep mode (pureFns mode eager env) env d a b with
      | .cont a' b' => lazyDeltaReduction mode eager (pureFns mode eager env) env d n a' b'
      | .eq => pure (.verdict true)
      | .diff => pure (.verdict false)
      | .unknown => pure (.unknown a b)) := by
  rw [lazyDeltaReduction]
  by_cases hc : (eager || (!a.hasFvar && !b.hasFvar)) = true
  · simp only [hc, ↓reduceIte, bind, Except.bind, ho, hna, hnb]
    rfl
  · simp only [hc, bind, Except.bind, ho, pure, Except.pure]
    rfl

/-- A turn that ends in the quick test of a new pair. -/
theorem rest_step {n : Nat} {a b a₃ b₃ : Expr} (ho : defeqOffset (pureFns mode eager env) d a b = .ok none)
    (hna : reduceNat (pureFns mode eager env) env d a = .ok none) (hnb : reduceNat (pureFns mode eager env) env d b = .ok none)
    (hs : lazyDeltaStep mode (pureFns mode eager env) env d a b = deltaQuick mode (pureFns mode eager env) d a₃ b₃) :
    rest mode eager env d (n + 1) a b = quickRest mode eager env d n a₃ b₃ := by
  unfold rest quickRest
  rw [turn ho hna hnb, hs]
  unfold deltaQuick
  cases hq : quickDefEq mode (pureFns mode eager env) d a₃ b₃ with
  | error e => rfl
  | ok o =>
    cases o with
    | none => rfl
    | some v => cases v <;> rfl

/-- A turn that leaves the loop. -/
theorem rest_unknown {n : Nat} {a b : Expr} (ho : defeqOffset (pureFns mode eager env) d a b = .ok none)
    (hna : reduceNat (pureFns mode eager env) env d a = .ok none) (hnb : reduceNat (pureFns mode eager env) env d b = .ok none)
    (hs : lazyDeltaStep mode (pureFns mode eager env) env d a b = .ok .unknown) :
    rest mode eager env d (n + 1) a b = tail mode eager env d a b := by
  unfold rest
  rw [turn ho hna hnb, hs]
  rfl

/-- A turn that says yes. -/
theorem rest_eq {n : Nat} {a b : Expr} (ho : defeqOffset (pureFns mode eager env) d a b = .ok none)
    (hna : reduceNat (pureFns mode eager env) env d a = .ok none) (hnb : reduceNat (pureFns mode eager env) env d b = .ok none)
    (hs : lazyDeltaStep mode (pureFns mode eager env) env d a b = .ok .eq) : rest mode eager env d (n + 1) a b = .ok true := by
  unfold rest
  rw [turn ho hna hnb, hs]
  rfl

/-- Two applications in front of the quick test. -/
theorem quickRest_app {n : Nat} {a b : Expr} (ha : IsApp a) (hb : IsApp b) (h : a ≠ b → rest mode eager env d n a b = .ok true) :
    quickRest mode eager env d n a b = .ok true := by
  unfold quickRest
  by_cases hab : a = b
  · subst hab; rw [quick_same]; rfl
  · rw [quick_app ha hb hab]; exact h hab

theorem quickRest_same (n : Nat) (a : Expr) : quickRest mode eager env d n a a = .ok true := by
  unfold quickRest; rw [quick_same]; rfl

/-! ## The clauses, one by one -/

/-- The offsets say nothing about two applications of a constant that is not `Nat.succ`, or of a head that is no constant. -/
theorem offset_none {r : CoreFns} {a b : Expr} (h : ∀ K x, a = .app (.const K []) x → K ≠ natSuccName) (ha : IsApp a) (hb : IsApp b) :
    defeqOffset r d a b = .ok none := by
  obtain ⟨f, x, rfl⟩ := ha
  obtain ⟨g, y, rfl⟩ := hb
  have hz : (Expr.app f x).isNatZero = false := rfl
  have hp : (Expr.app f x).natPred? = none := by
    unfold Expr.natPred?
    split
    · rename_i heq; cases heq
    · rename_i c x' heq; cases heq; rw [ite_eq_right (h _ _ rfl)]
    · rfl
  unfold defeqOffset
  simp only [hz, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hp]
  rfl

theorem offset_const {r : CoreFns} {K : Name} {us : List Level} {xs ys : List Expr} (hK : NoOp K) (hx : xs ≠ []) (hy : ys ≠ []) :
    defeqOffset r d (Expr.mkAppN (.const K us) xs) (Expr.mkAppN (.const K us) ys) = .ok none :=
  offset_none (fun K' x h => by have := getAppFn_const K us xs; rw [h] at this; cases this; exact hK.1) (isApp_mkAppN hx) (isApp_mkAppN hy)

theorem unfoldableHead_const {K : Name} {us : List Level} (xs : List Expr) : unfoldableHead env (Expr.mkAppN (.const K us) xs) =
    unfoldableHead env (.const K us) := by
  unfold unfoldableHead; rw [getAppFn_const]; rfl

variable (mode eager env d) in
/-- The arguments in pairs, each answered yes. -/
def Es : List Expr → List Expr → Prop
  | [], [] => True
  | x :: xs, y :: ys => E mode eager env d x y ∧ Es xs ys
  | _, _ => False

theorem Es.length : ∀ {xs ys : List Expr}, Es mode eager env d xs ys → xs.length = ys.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [Es.length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem Es.snoc : ∀ {xs ys : List Expr} {x y : Expr}, Es mode eager env d xs ys → E mode eager env d x y → Es mode eager env d (xs ++ [x]) (ys ++ [y])
  | [], [], _, _, _, h => ⟨h, trivial⟩
  | _ :: _, _ :: _, _, _, h, h' => ⟨h.1, Es.snoc h.2 h'⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem Es.reverse : ∀ {xs ys : List Expr}, Es mode eager env d xs ys → Es mode eager env d xs.reverse ys.reverse
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => by simp only [List.reverse_cons]; exact (Es.reverse h.2).snoc h.1
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem Es.defEqList : ∀ {xs ys : List Expr}, Es mode eager env d xs ys → defEqList (pureFns mode eager env) env d xs ys = .ok true
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    have h1 : (pureFns mode eager env).defeq d x y = .ok true := h.1
    simp only [ConLeche.defEqList, bind, Except.bind, h1, ↓reduceIte, Es.defEqList h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem Es.nil_iff {xs ys : List Expr} (h : Es mode eager env d xs ys) : xs = [] ↔ ys = [] := by
  rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, h.length]

/-- **The stuck comparison of one head with arguments in pairs.** -/
theorem defeqStuck_spine {H : Expr} {xs ys : List Expr} (hH : ∀ f x, H ≠ .app f x) (hx : xs ≠ []) (hy : ys ≠ [])
    (h : Es mode eager env d xs ys) :
    defeqStuck mode (pureFns mode eager env) env d (Expr.mkAppN H xs) (Expr.mkAppN H ys) = .ok true := by
  obtain ⟨f, x, hfx⟩ := isApp_mkAppN (H := H) hx
  obtain ⟨g, y, hgy⟩ := isApp_mkAppN (H := H) hy
  have ha := getAppArgs_mk hH xs
  have hb := getAppArgs_mk hH ys
  have hf := getAppFn_mk hH xs
  have hg := getAppFn_mk hH ys
  rw [hfx] at ha hf
  rw [hgy] at hb hg
  rw [hfx, hgy]
  unfold defeqStuck
  have hh : (pureFns mode eager env).defeq d H H = .ok true := defeq_same H
  simp only [ha, hb, hf, hg, h.length, ↓reduceIte, bind, Except.bind, hh, h.defEqList]
  rfl

theorem projPair_app {r : CoreFns} {a b : Expr} (ha : IsApp a) : defeqProjPair mode r env d a b = .ok false := by
  obtain ⟨f, x, rfl⟩ := ha
  rfl

/-- Two sides that do not unfold leave the loop. -/
theorem step_unknown {r : CoreFns} {a b : Expr} (ha : unfoldableHead env a = false) (hb : unfoldableHead env b = false) :
    lazyDeltaStep mode r env d a b = .ok .unknown := by
  unfold lazyDeltaStep; rw [ha, hb]; rfl

theorem unfoldable_none {K : Name} {us : List Level} (h : ∀ cv v hint, env.find? K ≠ some (.defnInfo cv v hint)) (xs : List Expr) :
    unfoldableHead env (Expr.mkAppN (.const K us) xs) = false := by
  unfold unfoldableHead
  rw [getAppFn_const]
  simp only

theorem unfoldable_head {H : Expr} (h : ∀ K us, H.getAppFn ≠ .const K us) (xs : List Expr) : unfoldableHead env (Expr.mkAppN H xs) = false := by
  unfold unfoldableHead
  rw [show (Expr.mkAppN H xs).getAppFn = H.getAppFn from Expr.getAppFn_mkAppN ..]
  cases hx : H.getAppFn with
  | const K us => exact absurd hx (h K us)
  | _ => rfl

theorem unfoldable_defn {K : Name} {us : List Level} {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint}
    (h : env.find? K = some (.defnInfo cv v hint)) (hl : us.length = cv.levelParams.length) (xs : List Expr) :
    unfoldableHead env (Expr.mkAppN (.const K us) xs) = true := by
  unfold unfoldableHead
  rw [getAppFn_const]
  simp only [h, hl, beq_self_eq_true]

theorem unfold_defn {K : Name} {us : List Level} {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint}
    (h : env.find? K = some (.defnInfo cv v hint)) (hl : us.length = cv.levelParams.length) (xs : List Expr) :
    unfoldDefinition env (Expr.mkAppN (.const K us) xs) = some (Expr.mkAppN (v.instantiateLevelParams cv.levelParams us) xs) := by
  unfold unfoldDefinition
  rw [getAppFn_const]
  simp only [h, hl, ↓reduceIte, getAppArgs_mk (H := .const K us) (fun _ _ h => nomatch h) xs]

theorem headHint_defn {K : Name} {us : List Level} {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint}
    (h : env.find? K = some (.defnInfo cv v hint)) (xs : List Expr) : headHint env (Expr.mkAppN (.const K us) xs) = hint := by
  unfold headHint
  rw [getAppFn_const]
  simp only [h]

theorem hint_lt_self (h : ReducibilityHint) : ReducibilityHint.lt h h = false := by
  cases h <;> simp [ReducibilityHint.lt]

theorem sameConstHeads_mk {K : Name} {us : List Level} {xs ys : List Expr} (hx : xs ≠ []) (hy : ys ≠ []) :
    sameConstHeads (Expr.mkAppN (.const K us) xs) (Expr.mkAppN (.const K us) ys) = true := by
  obtain ⟨f, x, hfx⟩ := isApp_mkAppN (H := .const K us) hx
  obtain ⟨g, y, hgy⟩ := isApp_mkAppN (H := .const K us) hy
  have h1 := getAppFn_const K us xs
  have h2 := getAppFn_const K us ys
  rw [hfx] at h1 ⊢
  rw [hgy] at h2 ⊢
  have h1' : f.getAppFn = .const K us := h1
  have h2' : g.getAppFn = .const K us := h2
  simp only [sameConstHeads, h1', h2', beq_self_eq_true]

theorem headIsProj_mk {H : Expr} (hH : ∀ f x, H ≠ .app f x) (xs : List Expr) : (Expr.mkAppN H xs).headIsProj = H.headIsProj := by
  unfold Expr.headIsProj
  rw [getAppFn_mk hH xs]
  have := getAppFn_mk hH []
  rw [show Expr.mkAppN H [] = H from rfl] at this
  rw [this]

theorem proj_head (sn : Name) (i : Nat) (S : Expr) : ∀ K us, (Expr.proj sn i S).getAppFn ≠ .const K us := fun _ _ h => nomatch h
theorem proj_ne_app (sn : Name) (i : Nat) (S : Expr) : ∀ f x, Expr.proj sn i S ≠ .app f x := fun _ _ h => nomatch h

/-- **Two projections with arguments behind leave the loop, and what `whnfCore` makes of each side is compared anew**, yes or no. -/
theorem rest_field {n : Nat} {sn sn' : Name} {i i' : Nat} {S S' a b : Expr} {xs ys : List Expr} (hx : xs ≠ []) (hy : ys ≠ [])
    (h1 : whnfCore mode eager env d (Expr.mkAppN (.proj sn i S) xs) false = .ok a)
    (h2 : whnfCore mode eager env d (Expr.mkAppN (.proj sn' i' S') ys) false = .ok b)
    (hne : ¬(a = Expr.mkAppN (.proj sn i S) xs ∧ b = Expr.mkAppN (.proj sn' i' S') ys)) :
    rest mode eager env d (n + 1) (Expr.mkAppN (.proj sn i S) xs) (Expr.mkAppN (.proj sn' i' S') ys) = isDefEqCore mode eager env d a b := by
  refine (rest_unknown (offset_none (fun K x h => ?_) (isApp_mkAppN hx) (isApp_mkAppN hy)) (reduceNat_head (proj_head sn i S) xs)
    (reduceNat_head (proj_head sn' i' S') ys) (step_unknown (unfoldable_head (proj_head sn i S) xs) (unfoldable_head (proj_head sn' i' S') ys))).trans ?_
  · have := getAppFn_mk (proj_ne_app sn i S) xs
    rw [h] at this
    exact nomatch this
  · unfold tail
    rw [projPair_app (isApp_mkAppN hx)]
    have hp1 := headIsProj_mk (proj_ne_app sn i S) xs
    have hp : (Expr.proj sn i S).headIsProj = true := rfl
    simp only [bind, Except.bind, hp1, hp, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h1, h2]
    rw [ite_eq_right]
    simpa only [Bool.and_eq_true, beq_iff_eq] using hne

/-- **Two applications of one definition are both unfolded**, yes or no, when its hint is not regular, or when it is and the comparison of the arguments
has answered no. -/
theorem rest_unfold {n : Nat} {K : Name} {us : List Level} {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint} {xs ys : List Expr} {a b : Expr}
    (hf : env.find? K = some (.defnInfo cv v hint)) (hl : us.length = cv.levelParams.length)
    (hh : (∀ h, hint ≠ .regular h) ∨
      defeqSpine (pureFns mode eager env) env d (Expr.mkAppN (.const K us) xs) (Expr.mkAppN (.const K us) ys) = .ok false) (hK : NoOp K)
    (hx : xs ≠ []) (hy : ys ≠ []) (h1 : whnfCore mode eager env d (Expr.mkAppN (v.instantiateLevelParams cv.levelParams us) xs) true = .ok a)
    (h2 : whnfCore mode eager env d (Expr.mkAppN (v.instantiateLevelParams cv.levelParams us) ys) true = .ok b) :
    rest mode eager env d (n + 1) (Expr.mkAppN (.const K us) xs) (Expr.mkAppN (.const K us) ys) = quickRest mode eager env d n a b := by
  have hnx : ∀ zs : List Expr, reduceNat (pureFns mode eager env) env d (Expr.mkAppN (.const K us) zs) = .ok none :=
    fun zs => reduceNat_const hK.1 hK.2.1 hK.2.2 zs
  have hsr : (if (ReducibilityHint.sameRegular hint hint && sameConstHeads (Expr.mkAppN (.const K us) xs) (Expr.mkAppN (.const K us) ys)) = true then
      defeqSpine (pureFns mode eager env) env d (Expr.mkAppN (.const K us) xs) (Expr.mkAppN (.const K us) ys) else pure false) = .ok false := by
    rcases hh with hh | hh
    · have : ReducibilityHint.sameRegular hint hint = false := by
        cases hint with
        | regular h => exact absurd rfl (hh h)
        | _ => rfl
      rw [this]; rfl
    · split
      · exact hh
      · rfl
  have h1' : (pureFns mode eager env).whnfCore true d (Expr.mkAppN (v.instantiateLevelParams cv.levelParams us) xs) = .ok a := h1
  have h2' : (pureFns mode eager env).whnfCore true d (Expr.mkAppN (v.instantiateLevelParams cv.levelParams us) ys) = .ok b := h2
  refine rest_step (offset_const hK hx hy) (hnx xs) (hnx ys) ?_
  unfold lazyDeltaStep
  rw [unfoldable_defn hf hl xs, unfoldable_defn hf hl ys]
  simp only [headHint_defn hf, hint_lt_self, Bool.false_eq_true, ↓reduceIte]
  rw [hsr]
  simp only [bind, Except.bind, Bool.false_eq_true, ↓reduceIte, unfold_defn hf hl, h1', h2']

theorem tail_spine {H : Expr} {xs ys : List Expr} (hH : ∀ f x, H ≠ .app f x) (hx : xs ≠ []) (hy : ys ≠ [])
    (hs : H.headIsProj = true → whnfCore mode eager env d (Expr.mkAppN H xs) false = .ok (Expr.mkAppN H xs) ∧
      whnfCore mode eager env d (Expr.mkAppN H ys) false = .ok (Expr.mkAppN H ys)) (h : Es mode eager env d xs ys) :
    tail mode eager env d (Expr.mkAppN H xs) (Expr.mkAppN H ys) = .ok true := by
  have hst := defeqStuck_spine hH hx hy h
  unfold tail
  rw [projPair_app (isApp_mkAppN hx)]
  cases hp : H.headIsProj
  · simp only [bind, Except.bind, headIsProj_mk hH, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_self, hst]
  · simp only [bind, Except.bind, headIsProj_mk hH, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_self, (hs hp).1, (hs hp).2,
      beq_self_eq_true, hst]

/-- A turn that the offsets answer. -/
theorem rest_offset {n : Nat} {a b : Expr} {v : Bool} (ho : defeqOffset (pureFns mode eager env) d a b = .ok (some v)) :
    rest mode eager env d (n + 1) a b = .ok v := by
  unfold rest
  rw [lazyDeltaReduction]
  simp only [bind, Except.bind, ho]
  rfl

/-- **Two applications of `Nat.succ` in the loop**, their arguments in pairs. -/
theorem rest_succ {n : Nat} {us : List Level} {xs ys : List Expr} (hnd : ∀ cv v h, env.find? natSuccName ≠ some (.defnInfo cv v h)) (hx : xs ≠ [])
    (hy : ys ≠ []) (hes : Es mode eager env d xs ys) :
    rest mode eager env d (n + 1) (Expr.mkAppN (.const natSuccName us) xs) (Expr.mkAppN (.const natSuccName us) ys) = .ok true := by
  by_cases h1 : us = [] ∧ xs.length = 1
  · obtain ⟨rfl, h1⟩ := h1
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h1
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (hes.length ▸ h1)
    refine rest_offset ?_
    have hE : (pureFns mode eager env).defeq d x y = .ok true := hes.1
    have hp : ∀ z : Expr, (Expr.mkAppN (.const natSuccName []) [z]).natPred? = some z := fun z => by
      show (if natSuccName = natSuccName then some z else none) = some z
      rw [ite_eq_left rfl]
    have hz : ∀ z : Expr, (Expr.mkAppN (.const natSuccName []) [z]).isNatZero = false := fun _ => rfl
    unfold defeqOffset
    simp only [hz, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hp, bind, Except.bind, hE]
    rfl
  · have hq : ∀ (zs : List Expr) (z : Expr), zs.length = xs.length → Expr.mkAppN (.const natSuccName us) zs ≠ .app (.const natSuccName []) z :=
      fun zs z hz he => by
        have hf := getAppFn_const natSuccName us zs
        have ha := getAppArgs_mk (H := .const natSuccName us) (fun _ _ h => nomatch h) zs
        rw [he] at hf ha
        cases hf
        have ha' : [z] = zs := ha
        exact h1 ⟨rfl, by rw [← hz, ← ha']; rfl⟩
    have hrn : ∀ zs : List Expr, zs.length = xs.length → reduceNat (pureFns mode eager env) env d (Expr.mkAppN (.const natSuccName us) zs) = .ok none :=
      fun zs hz => reduceNat_none
        (fun K a h => by
          have hf := getAppFn_const natSuccName us zs
          have hK : K = natSuccName := by rw [h] at hf; cases hf; rfl
          subst hK
          exact absurd h (hq zs a hz))
        (fun K a b h => by
          have hf := getAppFn_const natSuccName us zs
          rw [h] at hf
          cases hf
          decide)
    exact (rest_unknown (offset_none (fun K x h => by
        have hf := getAppFn_const natSuccName us xs
        intro hK
        subst hK
        exact hq xs x rfl h) (isApp_mkAppN hx) (isApp_mkAppN hy)) (hrn xs rfl) (hrn ys hes.length.symm)
      (step_unknown (unfoldable_none hnd xs) (unfoldable_none hnd ys))).trans
      (tail_spine (fun _ _ h => nomatch h) hx hy (fun h => nomatch h) hes)

/-! ## What is listed is con-leche's yes -/

theorem ctorTarget_const {K c : Name} {us : List Level} {xs : List Expr} (h : ctorTarget env (Expr.mkAppN (.const K us) xs) = some c) : c = K := by
  unfold ctorTarget at h
  split at h
  · cases h
  rw [getAppFn_const] at h
  simp only at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; rfl
        · cases h
      · cases h
    · cases h
  · cases h

mutual
/-- **A new comparison in step is con-leche's yes.** -/
theorem Ask.yes_of : ∀ {a b : Expr}, Ask mode eager env d a b → E mode eager env d a b
  | _, _, .same a => defeq_same a
  | _, _, .yes h => h
  | a, b, .new ha hb hk ta tb h1 h2 hn hl => by
    have hz := defeqLazy_yes ha hb hk h1 h2 (Loop.run hl _ hn)
    unfold E
    rw [isDefEqCore_unfold]
    unfold defeqBody
    have fa : ctorTargetFor env eager a b = none := by unfold ctorTargetFor; split <;> simp [tb]
    have fb : ctorTargetFor env eager b a = none := by unfold ctorTargetFor; split <;> simp [ta]
    by_cases hab : a = b
    · subst hab; simp only [beq_self_eq_true, ↓reduceIte]; rfl
    · simp only [beq_eq_false_iff_ne.mpr hab, Bool.false_eq_true, ↓reduceIte, fa, fb]
      exact hz
  | _, _, .ctor (K := K) (us := us) (xs := xs) (ys := ys) hf hK hk h => by
    have hes := Asks.run h
    by_cases hx : xs = []
    · have hy := hes.nil_iff.mp hx
      subst hx; subst hy; exact defeq_same _
    have hy : ys ≠ [] := fun h => hx (hes.nil_iff.mpr h)
    have hnd : ∀ cv v hint, env.find? K ≠ some (.defnInfo cv v hint) := fun _ _ _ h => by rw [hf] at h; cases h
    have hnr : ∀ cv mI rP isK rules, env.find? K ≠ some (.recInfo cv mI rP isK rules) := fun _ _ _ _ _ h => by rw [hf] at h; cases h
    have hwc : ∀ zs : List Expr, whnfCore mode eager env d (Expr.mkAppN (.const K us) zs) true = .ok (Expr.mkAppN (.const K us) zs) :=
      fun zs => whnfCore_const zs hnr
    have hw : ∀ zs : List Expr, whnf mode eager env d (Expr.mkAppN (.const K us) zs) = .ok (Expr.mkAppN (.const K us) zs) :=
      fun zs => Ends.whnf (Ends.const hnr (fun _ _ _ h => absurd h (hnd _ _ _)) (fun _ => ⟨hK.1, hK.2.1⟩) (fun _ => hK.2.2))
    have hr : rest mode eager env d defeqLoopFuel (Expr.mkAppN (.const K us) xs) (Expr.mkAppN (.const K us) ys) = .ok true := by
      have hp : defeqLoopFuel = defeqLoopFuel - 1 + 1 := by unfold defeqLoopFuel; decide
      rw [hp]
      exact (rest_unknown (offset_const hK hx hy) (reduceNat_const hK.1 hK.2.1 hK.2.2 xs) (reduceNat_const hK.1 hK.2.1 hK.2.2 ys)
        (step_unknown (unfoldable_none hnd xs) (unfoldable_none hnd ys))).trans
        (tail_spine (fun _ _ h => nomatch h) hx hy (fun h => nomatch h) hes)
    have hz := defeqLazy_yes (isApp_mkAppN hx) (isApp_mkAppN hy) hk (hwc xs) (hwc ys)
      (quickRest_app (isApp_mkAppN hx) (isApp_mkAppN hy) (fun _ => hr))
    have hh : ∀ zs : List Expr, ctorHeadAgainst env K (Expr.mkAppN (.const K us) zs) = some true := fun zs => by
      unfold ctorHeadAgainst; rw [getAppFn_const]; simp only [beq_self_eq_true, ↓reduceIte]
    unfold E
    rw [isDefEqCore_unfold]
    unfold defeqBody
    by_cases hab : Expr.mkAppN (.const K us) xs = Expr.mkAppN (.const K us) ys
    · rw [hab]; simp only [beq_self_eq_true, ↓reduceIte]; rfl
    simp only [beq_eq_false_iff_ne.mpr hab, Bool.false_eq_true, ↓reduceIte]
    have hw1 : (pureFns mode eager env).whnf d (Expr.mkAppN (.const K us) xs) = .ok (Expr.mkAppN (.const K us) xs) := hw xs
    have hw2 : (pureFns mode eager env).whnf d (Expr.mkAppN (.const K us) ys) = .ok (Expr.mkAppN (.const K us) ys) := hw ys
    cases h1 : ctorTargetFor env eager (Expr.mkAppN (.const K us) xs) (Expr.mkAppN (.const K us) ys) with
    | some c =>
      have hc : c = K := by
        unfold ctorTargetFor at h1
        split at h1
        · exact ctorTarget_const h1
        · cases h1
      subst hc
      simp only [bind, Except.bind, hw1, hh, hz]
    | none =>
      cases h2 : ctorTargetFor env eager (Expr.mkAppN (.const K us) ys) (Expr.mkAppN (.const K us) xs) with
      | some c =>
        have hc : c = K := by
          unfold ctorTargetFor at h2
          split at h2
          · exact ctorTarget_const h2
          · cases h2
        subst hc
        simp only [bind, Except.bind, hw2, hh, hz]
      | none => exact hz
  | _, _, .succ (us := us) (xs := xs) (ys := ys) hf hk h => by
    have hes := Asks.run h
    by_cases hx : xs = []
    · have hy := hes.nil_iff.mp hx
      subst hx; subst hy; exact defeq_same _
    have hy : ys ≠ [] := fun h => hx (hes.nil_iff.mpr h)
    have hnd : ∀ cv v hint, env.find? natSuccName ≠ some (.defnInfo cv v hint) := fun _ _ _ h => by rw [hf] at h; cases h
    have hnr : ∀ cv mI rP isK rules, env.find? natSuccName ≠ some (.recInfo cv mI rP isK rules) := fun _ _ _ _ _ h => by rw [hf] at h; cases h
    have ht : ∀ zs : List Expr, ctorTarget env (Expr.mkAppN (.const natSuccName us) zs) = none := fun zs => by
      unfold ctorTarget
      split
      · rfl
      rw [getAppFn_const]
      simp only [hf, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hr : rest mode eager env d defeqLoopFuel (Expr.mkAppN (.const natSuccName us) xs) (Expr.mkAppN (.const natSuccName us) ys) = .ok true := by
      have hp : defeqLoopFuel = defeqLoopFuel - 1 + 1 := by unfold defeqLoopFuel; decide
      rw [hp]
      exact rest_succ hnd hx hy hes
    have hz := defeqLazy_yes (isApp_mkAppN hx) (isApp_mkAppN hy) hk (whnfCore_const xs hnr) (whnfCore_const ys hnr)
      (quickRest_app (isApp_mkAppN hx) (isApp_mkAppN hy) (fun _ => hr))
    unfold E
    rw [isDefEqCore_unfold]
    unfold defeqBody
    have fa : ∀ zs ws : List Expr, ctorTargetFor env eager (Expr.mkAppN (.const natSuccName us) zs) (Expr.mkAppN (.const natSuccName us) ws) = none :=
      fun zs ws => by unfold ctorTargetFor; split <;> simp [ht ws]
    by_cases hab : Expr.mkAppN (.const natSuccName us) xs = Expr.mkAppN (.const natSuccName us) ys
    · rw [hab]; simp only [beq_self_eq_true, ↓reduceIte]; rfl
    · simp only [beq_eq_false_iff_ne.mpr hab, Bool.false_eq_true, ↓reduceIte, fa xs ys, fa ys xs]
      exact hz
theorem Asks.run : ∀ {xs ys : List Expr}, Asks mode eager env d xs ys → Es mode eager env d xs ys
  | _, _, .nil => trivial
  | _, _, .cons h hs => ⟨Ask.yes_of h, Asks.run hs⟩
/-- **Two terms in step in the loop**: with more unfoldings left than the way has, the loop says yes. -/
theorem Loop.run : ∀ {k : Nat} {a b : Expr}, Loop mode eager env d k a b → ∀ n, k < n → quickRest mode eager env d n a b = .ok true
  | _, _, _, .same a, n, _ => quickRest_same n a
  | _, _, _, .inert (K := K) (us := us) (xs := xs) (ys := ys) hnd hK h, n + 1, _ => by
    have hes := Asks.run h
    by_cases hx : xs = []
    · have hy := hes.nil_iff.mp hx
      subst hx; subst hy; exact quickRest_same _ _
    have hy : ys ≠ [] := fun h => hx (hes.nil_iff.mpr h)
    exact quickRest_app (isApp_mkAppN hx) (isApp_mkAppN hy) fun _ =>
      (rest_unknown (offset_const hK hx hy) (reduceNat_const hK.1 hK.2.1 hK.2.2 xs) (reduceNat_const hK.1 hK.2.1 hK.2.2 ys)
        (step_unknown (unfoldable_none hnd xs) (unfoldable_none hnd ys))).trans
        (tail_spine (fun _ _ h => nomatch h) hx hy (fun h => nomatch h) hes)
  | _, _, _, .succ (us := us) (xs := xs) (ys := ys) hnd h, n + 1, _ => by
    have hes := Asks.run h
    by_cases hx : xs = []
    · have hy := hes.nil_iff.mp hx
      subst hx; subst hy; exact quickRest_same _ _
    have hy : ys ≠ [] := fun h => hx (hes.nil_iff.mpr h)
    exact quickRest_app (isApp_mkAppN hx) (isApp_mkAppN hy) fun _ => rest_succ hnd hx hy hes
  | _, _, _, .stuck (H := H) (xs := xs) (ys := ys) hc hl hH hw h, n + 1, _ => by
    have hes := Asks.run h
    by_cases hx : xs = []
    · have hy := hes.nil_iff.mp hx
      subst hx; subst hy; exact quickRest_same _ _
    have hy : ys ≠ [] := fun h => hx (hes.nil_iff.mpr h)
    refine quickRest_app (isApp_mkAppN hx) (isApp_mkAppN hy) fun _ =>
      (rest_unknown (offset_none (fun K x h => ?_) (isApp_mkAppN hx) (isApp_mkAppN hy)) (reduceNat_head hc xs) (reduceNat_head hc ys)
        (step_unknown (unfoldable_head hc xs) (unfoldable_head hc ys))).trans
        (tail_spine hH hx hy (fun _ => ⟨whnfCore_stuck_head hw hl hc xs, whnfCore_stuck_head hw hl hc ys⟩) hes)
    have := getAppFn_mk hH xs
    rw [h] at this
    exact absurd (by rw [← this]; rfl) (hc K [])
  | _, _, _, .regular (K := K) (us := us) (xs := xs) (ys := ys) hf hl hK h, n + 1, _ => by
    have hes := Asks.run h
    by_cases hx : xs = []
    · have hy := hes.nil_iff.mp hx
      subst hx; subst hy; exact quickRest_same _ _
    have hy : ys ≠ [] := fun h => hx (hes.nil_iff.mpr h)
    refine quickRest_app (isApp_mkAppN hx) (isApp_mkAppN hy) fun _ =>
      rest_eq (offset_const hK hx hy) (reduceNat_const hK.1 hK.2.1 hK.2.2 xs) (reduceNat_const hK.1 hK.2.1 hK.2.2 ys) ?_
    have hsp : defeqSpine (pureFns mode eager env) env d (Expr.mkAppN (.const K us) xs) (Expr.mkAppN (.const K us) ys) = .ok true := by
      unfold defeqSpine
      rw [getAppFn_const, getAppFn_const]
      simp only [getAppArgs_mk (H := .const K us) (fun _ _ h => nomatch h), hes.length, and_self, ↓reduceIte, isEquivList_refl, hes.reverse.defEqList]
    unfold lazyDeltaStep
    rw [unfoldable_defn hf hl xs, unfoldable_defn hf hl ys]
    simp only [headHint_defn hf, hint_lt_self, Bool.false_eq_true, ↓reduceIte, ReducibilityHint.sameRegular, beq_self_eq_true, sameConstHeads_mk hx hy,
      Bool.and_self, hsp, bind, Except.bind]
    rfl
  | _, _, _, .unfold (K := K) (us := us) (xs := xs) (ys := ys) (hint := hint) (cv := cv) (v := v) (a := a) (b := b) hf hl hh hK hlen h1 h2 hr, n + 1, hn => by
    have ih := Loop.run hr n (by omega)
    by_cases hx : xs = []
    · have hy : ys = [] := List.length_eq_zero_iff.mp (by rw [← hlen, hx]; rfl)
      subst hx; subst hy; exact quickRest_same _ _
    have hy : ys ≠ [] := fun h => hx (List.length_eq_zero_iff.mp (by rw [hlen, h]; rfl))
    exact quickRest_app (isApp_mkAppN hx) (isApp_mkAppN hy) fun _ => (rest_unfold hf hl (.inl hh) hK hx hy h1 h2).trans ih
  | _, _, _, .field hx hy h1 h2 hne h, n + 1, _ =>
    quickRest_app (isApp_mkAppN hx) (isApp_mkAppN hy) fun _ => (rest_field hx hy h1 h2 hne).trans (Ask.yes_of h)
end

end ConLecheX86.Link.Head
