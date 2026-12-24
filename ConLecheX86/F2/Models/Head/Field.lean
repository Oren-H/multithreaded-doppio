module

public import ConLecheX86.F2.Models.Head.Sim

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche Lean.Order

variable {mode : CheckMode} {eager : Bool} {env : Env} {c : Bool} {d : Nat}

/-! ## The head of an answer -/

/-- **What `whnfCore` answers has an answer as its function part.** -/
theorem answer_fun {e w a : Expr} (h : whnfCore mode eager env d e c = .ok (.app w a)) : whnfCore mode eager env d w c = .ok w := by
  have H := knot_induct_le mode env
    (fun eager wc => ∀ d e c v, wc d e c = .ok v → ∀ w a : Expr, v = Expr.app w a → whnfCore mode eager env d w c = .ok w)
    (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
    (fun eager => CheckM.admissible_runs3 (fun d _ c (v : Expr) => ∀ w a : Expr, v = Expr.app w a → whnfCore mode eager env d w c = .ok w))
    (fun _ => admissible_const_true) (fun _ => admissible_const_true) (fun _ => admissible_const_true) (fun _ => admissible_const_true)
    (fun wc io dq inf wh hwc _ _ _ _ hle eager d e c v h w a hv => by
      cases e with
      | bvar i => exact nomatch h
      | app f x =>
        simp only [body_app] at h
        obtain ⟨u, hu, h⟩ := bind_ok h
        rcases appArm_inv h with ⟨ty, b, rfl, hk⟩ | ⟨_, ⟨e', -, hk⟩ | ⟨_, rfl⟩⟩
        · exact hwc eager d _ c v hk w a hv
        · exact hwc eager d _ c v hk w a hv
        · cases hv
          exact whnfCore_idem (CheckM.ok_of_le ((hle eager).1 c d f) hu)
      | proj sn i pe =>
        simp only [whnfCoreBody_proj] at h
        obtain ⟨s, hs, h⟩ := bind_ok h
        cases hr : reduceProjCore mode env sn i s with
        | some m => rw [hr] at h; exact hwc eager d m c v h w a hv
        | none => rw [hr] at h; cases h; cases hv
      | letE t x b => exact hwc eager d _ c v h w a hv
      | _ => cases h; cases hv)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) eager
  exact H.1 d e c _ h w a rfl

/-- **The head of an answer is an answer.** -/
theorem answer_head {e H : Expr} : ∀ {xs : List Expr}, whnfCore mode eager env d e c = .ok (Expr.mkAppN H xs) → whnfCore mode eager env d H c = .ok H := by
  intro xs
  induction h : xs.length generalizing xs e with
  | zero => intro he; rw [List.length_eq_zero_iff.mp h] at he; exact whnfCore_idem he
  | succ n ih =>
    intro he
    have hx : xs ≠ [] := fun hx => by rw [hx] at h; cases h
    obtain ⟨as, a, rfl⟩ : ∃ as a, xs = as ++ [a] := ⟨xs.dropLast, xs.getLast hx, (List.dropLast_concat_getLast _).symm⟩
    rw [mkAppN_snoc] at he
    exact ih (by simpa using h) (answer_fun he)

/-! ## The projection function -/

/-- A projection whose structure's cheap normal form gives no field is its own cheap normal form. -/
theorem whnfCore_proj_none {sn : Name} {i : Nat} {pe s : Expr}
    (hs : (if c then whnfCore mode eager env d pe true else whnf mode eager env d pe) = .ok s) (hr : reduceProjCore mode env sn i s = none) :
    whnfCore mode eager env d (.proj sn i pe) c = .ok (.proj sn i pe) := by
  rw [whnfCore_unfold, whnfCoreBody_proj]
  show ((if c then whnfCore mode eager env d pe true else whnf mode eager env d pe) >>= _) = _
  rw [hs]
  show (match reduceProjCore mode env sn i s with
    | some m => _
    | none => _) = _
  rw [hr]; rfl

/-- **What the unfolded projection function comes to**: the projection of the structure, with the arguments behind it. -/
theorem cheap_projFn {sn : Name} {k : Nat} {ts ps xs : List Expr} {f f' : Expr} (hts : ts.length = ps.length + 1)
    (hf : whnfCore mode eager env d f true = .ok f') (hr : reduceProjCore mode env sn k f' = none) :
    whnfCore mode eager env d (Expr.mkAppN (lams ts (.proj sn k (.bvar 0))) (ps ++ f :: xs)) true = .ok (Expr.mkAppN (.proj sn k f) xs) := by
  have hst : whnfCore mode eager env d (Expr.mkAppN (.proj sn k f) xs) true = .ok (Expr.mkAppN (.proj sn k f) xs) :=
    whnfCore_stuck_head (whnfCore_proj_none (by simpa using hf) hr) (fun _ _ h => nomatch h) (proj_head sn k f) xs
  have hu := (CRun.lams (mode := mode) (eager := eager) (env := env) (c := true) (d := d) ts (.proj sn k (.bvar 0)) (ps ++ [f]) [] xs (by simp [hts])).up
  have e1 : TState.term ⟨lams ts (.proj sn k (.bvar 0)), [], (ps ++ [f]) ++ xs⟩ = Expr.mkAppN (lams ts (.proj sn k (.bvar 0))) (ps ++ f :: xs) := by
    simp [TState.term, Expr.instantiateList_nil]
  have e2 : TState.term ⟨.proj sn k (.bvar 0), (ps ++ [f]).reverse ++ [], xs⟩ = Expr.mkAppN (.proj sn k f) xs := by
    simp [TState.term, inst_proj, Expr.instantiateList, Expr.instantiateList_nil]
  rw [e1, e2] at hu
  exact (hu _).mp hst

section Kept

variable {sn : Name} {k : Nat} {K : Name} {us : List Level} {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint} {ts ps qs xs ys : List Expr}
  {f g f' g' W W' a b : Expr}

/-- **THE KEPT FIELD.** The loop's answer on `pf .. f x..` against `pf .. g y..`, yes or no, is the answer of the new comparison of what `whnfCore` makes
of `W x..` and `W' y..`, `W` and `W'` being its answers on the two fields alone, not both the projection itself. -/
theorem rest_keptField {n : Nat} (hK : env.find? K = some (.defnInfo cv v hint)) (hl : us.length = cv.levelParams.length)
    (hh : (∀ h, hint ≠ .regular h) ∨ defeqSpine (pureFns mode eager env) env d (Expr.mkAppN (.const K us) (ps ++ f :: xs))
      (Expr.mkAppN (.const K us) (qs ++ g :: ys)) = .ok false)
    (hN : NoOp K) (hv : v.instantiateLevelParams cv.levelParams us = lams ts (.proj sn k (.bvar 0))) (hp : ts.length = ps.length + 1)
    (hq : ts.length = qs.length + 1) (hx : xs ≠ []) (hy : ys ≠ [])
    (hf : whnfCore mode eager env d f true = .ok f') (hf' : reduceProjCore mode env sn k f' = none)
    (hg : whnfCore mode eager env d g true = .ok g') (hg' : reduceProjCore mode env sn k g' = none)
    (hW : whnfCore mode eager env d (.proj sn k f) false = .ok W) (hW' : whnfCore mode eager env d (.proj sn k g) false = .ok W')
    (hne : ¬(W = .proj sn k f ∧ W' = .proj sn k g))
    (ha : whnfCore mode eager env d (Expr.mkAppN W xs) false = .ok a) (hb : whnfCore mode eager env d (Expr.mkAppN W' ys) false = .ok b) :
    rest mode eager env d (n + 2) (Expr.mkAppN (.const K us) (ps ++ f :: xs)) (Expr.mkAppN (.const K us) (qs ++ g :: ys)) =
      isDefEqCore mode eager env d a b := by
  have h1 := cheap_projFn (xs := xs) hp hf hf'
  have h2 := cheap_projFn (xs := ys) hq hg hg'
  rw [← hv] at h1 h2
  have ha' : whnfCore mode eager env d (Expr.mkAppN (.proj sn k f) xs) false = .ok a := (Up.of_ok hW).mkAppN xs a |>.mp ha
  have hb' : whnfCore mode eager env d (Expr.mkAppN (.proj sn k g) ys) false = .ok b := (Up.of_ok hW').mkAppN ys b |>.mp hb
  rw [rest_unfold (n := n + 1) hK hl hh hN (by simp) (by simp) h1 h2]
  unfold quickRest
  by_cases he : Expr.mkAppN (.proj sn k f) xs = Expr.mkAppN (.proj sn k g) ys
  · rw [← he, quick_same]
    rw [← he, ha'] at hb'
    cases hb'
    exact (defeq_same a).symm
  · rw [quick_app (isApp_mkAppN hx) (isApp_mkAppN hy) he]
    refine rest_field hx hy ha' hb' ?_
    rintro ⟨rfl, rfl⟩
    refine hne ⟨?_, ?_⟩
    · have := answer_head ha'; rw [hW] at this; cases this; rfl
    · have := answer_head hb'; rw [hW'] at this; cases this; rfl

/-- **No field is taken**, one structure on both sides: every argument behind it is asked. -/
theorem loop_noField (hK : env.find? K = some (.defnInfo cv v hint)) (hl : us.length = cv.levelParams.length) (hh : ∀ h, hint ≠ .regular h)
    (hN : NoOp K) (hv : v.instantiateLevelParams cv.levelParams us = lams ts (.proj sn k (.bvar 0))) (hp : ts.length = ps.length + 1)
    (hq : ts.length = qs.length + 1) (hf : whnfCore mode eager env d f true = .ok f') (hf' : reduceProjCore mode env sn k f' = none)
    (hW : whnfCore mode eager env d (.proj sn k f) false = .ok (.proj sn k f)) (h : Asks mode eager env d xs ys) :
    Loop mode eager env d 1 (Expr.mkAppN (.const K us) (ps ++ f :: xs)) (Expr.mkAppN (.const K us) (qs ++ f :: ys)) := by
  have h1 := cheap_projFn (xs := xs) hp hf hf'
  have h2 := cheap_projFn (xs := ys) hq hf hf'
  rw [← hv] at h1 h2
  have hlen : xs.length = ys.length := (Asks.run h).length
  exact .unfold hK hl hh hN (by simp [hlen]; omega) h1 h2 (.stuck (proj_head sn k f) (fun _ _ h => nomatch h) (proj_ne_app sn k f) hW h)

end Kept

end ConLecheX86.Link.Head
