module

public import ConLeche.Verify.Knot
public import ConLecheX86.M2.Defs

public section

namespace ConLecheX86.Link.ProofSkip

open ConLeche ConLecheX86.Model.ProofSkip

theorem quickDefEq_none {mode : CheckMode} {r : CoreFns} {d : Nat} {a b : Expr}
    (hne : (a == b) = false) (hs : quickShape a b = false) :
    quickDefEq mode r d a b = .ok none := by
  unfold quickDefEq
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  cases a <;> cases b <;> simp_all [quickShape] <;> rfl

/-- The fast "yes" arm of `propIrrel`: both head-symbol readers say "a proof", neither says
"not a proof". No inference runs. -/
theorem propIrrel_fast {r : CoreFns} {env : Env} {d : Nat} {a b : Expr}
    (hna : notProofFast env.find? env.findTable? a = false)
    (hnb : notProofFast env.find? env.findTable? b = false)
    (hya : isProofFast env.find? env.findTable? a = true)
    (hyb : isProofFast env.find? env.findTable? b = true) :
    propIrrel r env d a b = .ok true := by
  unfold propIrrel
  simp only [hna, hnb, hya, hyb, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.and_self]
  rfl

/-- **Con-leche's own route to `true` through proof irrelevance**: not syntactically equal, no
constructor target either way, not a shape `quickDefEq` decides, and proof irrelevance on the
unreduced sides says yes. -/
theorem defeqBody_of_irrel {mode : CheckMode} {eager : Bool} {r : CoreFns} {env : Env} {d : Nat}
    {a b : Expr} (hne : (a == b) = false) (hs : quickShape a b = false)
    (hc₁ : ctorTargetFor env eager a b = none) (hc₂ : ctorTargetFor env eager b a = none)
    (hp : propIrrel r env d a b = .ok true) :
    defeqBody mode eager r env d a b = .ok true := by
  unfold defeqBody
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hc₁, hc₂]
  unfold defeqLazy
  rw [quickDefEq_none hne hs]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [hp]
  rfl

theorem isDefEqCore_of_irrel {mode : CheckMode} {eager : Bool} {env : Env} {d : Nat} {a b : Expr}
    (hne : (a == b) = false) (hs : quickShape a b = false)
    (hc₁ : ctorTargetFor env eager a b = none) (hc₂ : ctorTargetFor env eager b a = none)
    (hp : propIrrel (pureFns mode eager env) env d a b = .ok true) :
    isDefEqCore mode eager env d a b = .ok true := by
  rw [isDefEqCore_unfold]; exact defeqBody_of_irrel hne hs hc₁ hc₂ hp

/-- **Question 2, positive**: on a pair passing `cheapSkip`, con-leche's pure equality test
answers `true`, at any mode, eager flag and depth. -/
theorem isDefEqCore_of_cheapSkip {mode : CheckMode} {eager : Bool} {env : Env} {d : Nat}
    {a b : Expr} (h : cheapSkip env eager a b = true) :
    isDefEqCore mode eager env d a b = .ok true := by
  simp only [cheapSkip, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hne, hs⟩, hc₁⟩, hc₂⟩, hna⟩, hnb⟩, hya⟩, hyb⟩ := h
  exact isDefEqCore_of_irrel hne hs hc₁ hc₂ (propIrrel_fast hna hnb hya hyb)

/-- **Skipping changes nothing** when every pair the predicate passes is equal to con-leche. -/
theorem defEqListSkip_eq {p : Expr → Expr → Bool} {r : CoreFns} {env : Env} {d : Nat}
    (hp : ∀ a b, p a b = true → r.defeq d a b = .ok true) :
    ∀ as bs, defEqListSkip p r env d as bs = defEqList r env d as bs
  | [], [] => by simp [defEqListSkip, defEqList]
  | [], _ :: _ => by simp [defEqListSkip, defEqList]
  | _ :: _, [] => by simp [defEqListSkip, defEqList]
  | a :: as, b :: bs => by
    unfold defEqListSkip defEqList
    cases hpab : p a b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hd : r.defeq d a b with
      | error e => rfl
      | ok v =>
        cases v
        · rfl
        · simp only [bind, Except.bind, ↓reduceIte]; exact defEqListSkip_eq hp as bs
    · simp only [↓reduceIte, hp a b hpab, bind, Except.bind]
      exact defEqListSkip_eq hp as bs

/-- **The skipping argument comparison of the pure knot equals con-leche's.** -/
theorem defEqList_cheapSkip (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat)
    (as bs : List Expr) :
    defEqListSkip (cheapSkip env eager) (pureFns mode eager env) env d as bs =
      defEqList (pureFns mode eager env) env d as bs :=
  defEqListSkip_eq (fun _ _ h => isDefEqCore_of_cheapSkip h) as bs

end ConLecheX86.Link.ProofSkip
