-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module

public import ConLecheX86.M3b.Hyp
public import ConLeche.Verify.BetaSpine
public import ConLecheX86.M1.LinkHC

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV} {k : KnotH} {r : CoreFns}

/-! ## Store and run facts -/

/-- A stop followed by anything never succeeds. -/
theorem failE_bind_not_ok {α β : Type} {e : CheckError} {f : α → RM β} {s s' : RState} {x : β} :
    ¬ ((failE e : RM α) >>= f) s = .ok (x, s') := by
  intro h
  obtain ⟨_, _, h1, _⟩ := RM.bind_ok.mp h
  exact RM.failE_ok h1

/-- `if b then c else d` where `d` never succeeds: only the `c` branch has runs. -/
theorem Runs.if_stop {α : Type} {s₀ : RState} {b : Bool} {c d : RM α} {Q : Store → α → Prop}
    (hd : ∀ x s', ¬ d s₀ = .ok (x, s')) (hc : b = true → Runs P env fe s₀ c Q) :
    Runs P env fe s₀ (if b = true then c else d) Q := by
  intro x s' h
  split at h
  · rename_i hb; exact hc hb x s' h
  · exact absurd h (hd x s')

/-! ## Scope and instantiation -/

theorem wscoped_forallE_iff {d : Nat} {ty body : Expr} :
    Expr.WScoped d (.forallE ty body) = (Expr.WScoped d ty ∧ Expr.WScoped d body) := by
  rw [Expr.WScoped]

theorem instList_forallE {ty body : Expr} {ws : List Expr} :
    (Expr.forallE ty body).instantiateList ws
      = .forallE (ty.instantiateList ws) (body.instantiateList ws 1) := by
  simp [Expr.instantiateList]

/-! ## The pure mirror's steps, over any pure record -/

theorem inferSpine_pi_step' {d : Nat} {dom body x ta : Expr} {ws xs : List Expr}
    (hi : r.infer d x = .ok ta) (hd : defeqArg r d x ta (dom.instantiateList ws) = .ok true) :
    inferSpine r d (.forallE dom body) ws (x :: xs) = inferSpine r d body (x :: ws) xs := by
  rw [inferSpine_pi]
  unfold inferSpinePi
  simp [hi, hd, bind, Except.bind]

theorem inferSpine_whnf_step' {d : Nat} {ty dom body x ta : Expr} {ws xs : List Expr}
    (hne : ∀ p q, ty ≠ .forallE p q)
    (hw : r.whnf d (ty.instantiateList ws) = .ok (.forallE dom body))
    (hi : r.infer d x = .ok ta) (hd : defeqArg r d x ta dom = .ok true) :
    inferSpine r d ty ws (x :: xs) = inferSpine r d body [x] xs := by
  rw [inferSpine_ne_pi _ _ hne]
  unfold inferSpineWhnf
  simp [hw, hi, hd, bind, Except.bind]

theorem inferSpineIO_whnf_step' {d : Nat} {ty dom body x : Expr} {ws xs : List Expr}
    (hne : ∀ p q, ty ≠ .forallE p q)
    (hw : r.whnf d (ty.instantiateList ws) = .ok (.forallE dom body)) :
    inferSpineIO r d ty ws (x :: xs) = inferSpineIO r d body [x] xs := by
  rw [inferSpineIO_ne_pi _ _ hne]
  unfold inferSpineIOWhnf
  simp [hw, bind, Except.bind]

/-! ## The argument test -/

theorem isEagerReduce_false {A : Expr} (h : ∀ c us y x, A ≠ .app (.app (.const c us) y) x) :
    A.isEagerReduce = false := by
  unfold Expr.isEagerReduce
  split
  · exact absurd rfl (h _ _ _ _)
  · rfl

/-- **`isEagerReduceH` is `Expr.isEagerReduce` on the decode**: the views of the
spine `a = (g y) x` decode the term's two applications and its head constant; the head's name handle
against the well-known handle (`IfaceOK.nameEagerReduce`) is the name compare (L-HC `beq_decodeN`). -/
theorem isEagerReduceH_runs (hI : IfaceOK P env fe) {s₀ : RState} {a : H} {A : Expr}
    (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A) :
    Runs P env fe s₀ (isEagerReduceH fe a) (fun _ b => b = A.isEagerReduce) := by
  unfold isEagerReduceH
  refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
  intro v hv0
  have hv := (viewE_ok.mp hv0).1
  clear hv0
  split
  · rename_i f x
    have hd := decodeE_of_view hs.wf hv
    simp only at hd
    rw [ha] at hd
    obtain ⟨F, X, hF, hX, hA⟩ := opt2_eq_some.mp hd.symm
    subst hA
    refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
    intro v2 hv20
    have hv2 := (viewE_ok.mp hv20).1
    clear hv20
    split
    · rename_i g y
      have hd2 := decodeE_of_view hs.wf hv2
      simp only at hd2
      rw [hF] at hd2
      obtain ⟨G, Y, hG, hY, hF'⟩ := opt2_eq_some.mp hd2.symm
      subst hF'
      refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
      intro v3 hv30
      have hv3 := (viewE_ok.mp hv30).1
      clear hv30
      split
      · rename_i c us
        have hd3 := decodeE_of_view hs.wf hv3
        simp only at hd3
        rw [hG] at hd3
        obtain ⟨C, Us, hC, hUs, hG'⟩ := opt2_eq_some.mp hd3.symm
        subst hG'
        refine Runs.bind (nameEagerReduce_runs hs) ?_
        intro er s₁ _ hs₁ hx₁ her
        refine Runs.pure' hs₁ ?_
        simp only [Expr.isEagerReduce]
        exact (beq_decodeN hs₁.wf (decodeN_ext hx₁ hC) her).symm
      · rename_i hne
        refine Runs.pure' hs (isEagerReduce_false ?_).symm
        rintro c us y' x' heq
        injection heq with heq _
        injection heq with heq _
        subst heq
        obtain ⟨_, _, hv', _⟩ := decodeE_const_inv hG
        rw [hv3] at hv'
        cases hv'
        exact hne _ _ rfl
    · rename_i hne
      refine Runs.pure' hs (isEagerReduce_false ?_).symm
      rintro c us y' x' heq
      injection heq with heq _
      subst heq
      obtain ⟨_, _, hv', _⟩ := decodeE_app_inv hF
      rw [hv2] at hv'
      cases hv'
      exact hne _ _ rfl
  · rename_i hne
    refine Runs.pure' hs (isEagerReduce_false ?_).symm
    rintro c us y' x' rfl
    obtain ⟨_, _, hv', _⟩ := decodeE_app_inv ha
    rw [hv] at hv'
    cases hv'
    exact hne _ _ rfl

/-- **`defeqArgH` simulates con-leche's `defeqArg`** over a record simulating
`r`: the eager test on the argument's decode picks the slot, the slot's run answers the pure field. -/
theorem defeqArgH_runs (hI : IfaceOK P env fe) (hk : RecSpec P env fe k r) {s₀ : RState} {d : Nat}
    {a ta ty : H} {A TA TY : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hta : s₀.store.decodeE ta = some TA) (hty : s₀.store.decodeE ty = some TY)
    (hwta : Expr.WScoped d TA) (hwty : Expr.WScoped d TY) :
    Runs P env fe s₀ (defeqArgH k fe d a ta ty) (fun _ x => defeqArg r d A TA TY = .ok x) := by
  unfold defeqArgH
  refine Runs.bind (isEagerReduceH_runs hI hs ha) ?_
  intro b s₁ _ hs₁ hx₁ hb
  subst hb
  unfold defeqArg
  cases h : A.isEagerReduce
  · simp only [Bool.false_eq_true, ite_false]
    exact (hk.defeq s₁ d ta ty TA TY hs₁ (decodeE_ext hx₁ hta) (decodeE_ext hx₁ hty) hwta hwty).mono
      (fun _ _ _ hq => hq)
  · simp only [ite_true]
    exact (hk.defeqE s₁ d ta ty TA TY hs₁ (decodeE_ext hx₁ hta) (decodeE_ext hx₁ hty) hwta hwty).mono
      (fun _ _ _ hq => hq)

end ConLecheX86.Link
