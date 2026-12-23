module

public import ConLecheX86.F2.Models.Head.State
import ConLeche.Verify.IotaReduct
import ConLeche.Verify.Cached.OpsC

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche

variable {mode : CheckMode} {eager : Bool} {env : Env} {c : Bool} {d : Nat}

/-! ## The state -/

/-- The head's term, the values of its loose variables, the arguments. -/
structure TState where
  T : Expr
  V : List Expr
  A : List Expr

namespace TState

/-- **The term a state stands for.** -/
def term (s : TState) : Expr := Expr.mkAppN (s.T.instantiateList s.V) s.A

/-- The head's loose variables have values; values and arguments are closed; free variables lie below `d`. -/
structure OK (d : Nat) (s : TState) : Prop where
  head : Good d s.V.length s.T
  env : ∀ v ∈ s.V, Good d 0 v
  args : ∀ a ∈ s.A, Good d 0 a

theorem OK.term {s : TState} (h : s.OK d) : Good d 0 s.term := Good.mkAppN.mpr ⟨Good.inst0 h.env h.head, h.args⟩

/-- A closed term without arguments, under any closed environment. -/
theorem OK.start {T : Expr} (h : Good d 0 T) {V : List Expr} (hV : ∀ v ∈ V, Good d 0 v) : OK d ⟨T, V, []⟩ :=
  ⟨h.mono (Nat.zero_le _), hV, by simp⟩

theorem term_start {T : Expr} (h : Good d 0 T) (V : List Expr) : term ⟨T, V, []⟩ = T := h.closed V

/-! ### Two states that stand for one term -/

/-- An application's argument goes to the stack, as it stands for under the environment. -/
theorem term_app (F B : Expr) (V A : List Expr) : term ⟨F, V, B.instantiateList V :: A⟩ = term ⟨.app F B, V, A⟩ := by
  simp only [term]
  have e : (Expr.app F B).instantiateList V = .app (F.instantiateList V) (B.instantiateList V) := by simp [Expr.instantiateList]
  rw [e]; rfl

theorem OK.app {F B : Expr} {V A : List Expr} (h : OK d ⟨.app F B, V, A⟩) : OK d ⟨F, V, B.instantiateList V :: A⟩ :=
  ⟨(Good.app.mp h.head).1, h.env, fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Good.inst0 h.env (Good.app.mp h.head).2
    · exact h.args a ha⟩

/-- A variable at the head: its value, itself a term under an environment. -/
theorem term_bvar {j : Nat} {V : List Expr} {T : Expr} {W : List Expr} (hV : ∀ v ∈ V, Good d 0 v) (hj : V[j]? = some (T.instantiateList W))
    (A : List Expr) : term ⟨T, W, A⟩ = term ⟨.bvar j, V, A⟩ := by
  simp only [term]
  rw [inst_bvar hj (hV _ (List.mem_of_getElem? hj)).bound]

/-- A closed head keeps nothing of the environment. -/
theorem term_closed {T : Expr} (h : Good d 0 T) (V W A : List Expr) : term ⟨T, W, A⟩ = term ⟨T, V, A⟩ := by
  simp only [term]; rw [h.closed, h.closed]

/-- **Only the first values are read**, as many as the head has loose variables. -/
theorem term_env {T : Expr} {n : Nat} (h : Good d n T) {V : List Expr} (hn : n ≤ V.length) (A : List Expr) :
    term ⟨T, V.take n, A⟩ = term ⟨T, V, A⟩ := by
  simp only [term]
  congr 1
  have e := Expr.instantiateList_append_of_bounded (vs := V.take n) (ws := V.drop n) (L := n) (by simp; omega) T 0
    (by rw [Nat.zero_add]; exact h.bound)
  rw [List.take_append_drop] at e
  exact e.symm

theorem OK.env_take {T : Expr} {n : Nat} {V A : List Expr} (h : OK d ⟨T, V, A⟩) (hT : Good d n T) (hn : n ≤ V.length) : OK d ⟨T, V.take n, A⟩ :=
  ⟨by simpa [Nat.min_eq_left hn] using hT, fun v hv => h.env v (List.mem_of_mem_take hv), h.args⟩

end TState

/-! ## The steps of `whnfCore` -/

/-- **One step** of `whnfCore` with the flag `c`. -/
inductive CStep (mode : CheckMode) (eager : Bool) (env : Env) (c : Bool) (d : Nat) : TState → TState → Prop
  /-- Another state for the same term: an argument put on the stack, a variable followed, an environment changed. -/
  | same {s s' : TState} : s'.term = s.term → s'.OK d → CStep mode eager env c d s s'
  /-- A binder takes the first argument. -/
  | lam {t b a : Expr} {V A : List Expr} : CStep mode eager env c d ⟨.lam t b, V, a :: A⟩ ⟨b, a :: V, A⟩
  /-- A `let` puts its value into the environment. -/
  | letE {t x b : Expr} {V A : List Expr} : CStep mode eager env c d ⟨.letE t x b, V, A⟩ ⟨b, x.instantiateList V :: V, A⟩
  /-- `whnfCore` is asked for the head alone and answers. -/
  | ask {s s' : TState} {W : Expr} : whnfCore mode eager env d (s.T.instantiateList s.V) c = .ok W → s'.term = Expr.mkAppN W s.A → s'.OK d →
      CStep mode eager env c d s s'
  /-- A projection whose structure has its normal form and gives its field. -/
  | proj {sn : Name} {i : Nat} {pe S m : Expr} {V A : List Expr} {s' : TState} :
      (if c then whnfCore mode eager env d (pe.instantiateList V) true else whnf mode eager env d (pe.instantiateList V)) = .ok S →
      reduceProjCore mode env sn i S = some m → s'.term = Expr.mkAppN m A → s'.OK d → CStep mode eager env c d ⟨.proj sn i pe, V, A⟩ s'
  /-- A recursor with its major premise on which the rule fires. -/
  | iota {K : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule} {xs V A : List Expr} {e : Expr} {s' : TState} :
      env.find? K = some (.recInfo cv mI rP isK rules) → xs.length = mI + 1 →
      iotaRec mode (pureFns mode eager env) env d (Expr.mkAppN (.const K us) xs) = .ok (some e) →
      s'.term = Expr.mkAppN e A → s'.OK d → CStep mode eager env c d ⟨.const K us, V, xs ++ A⟩ s'

theorem inst_const (K : Name) (us : List Level) (V : List Expr) : (Expr.const K us).instantiateList V = .const K us := by simp [Expr.instantiateList]

theorem inst_proj (sn : Name) (i : Nat) (pe : Expr) (V : List Expr) :
    (Expr.proj sn i pe).instantiateList V = .proj sn i (pe.instantiateList V) := by simp [Expr.instantiateList]

/-- **What `whnfCore` answers behind a step it answers before it.** -/
theorem CStep.up {s s' : TState} (h : CStep mode eager env c d s s') : Up mode eager env c d s'.term s.term := by
  cases h with
  | same e _ => rw [e]; exact Up.refl _
  | lam => exact (Up.lam _ _ _ _).mkAppN _
  | letE => exact (Up.letE _ _ _ _).mkAppN _
  | ask hW e _ => rw [e]; exact (Up.of_ok hW).mkAppN _
  | proj hS hr e _ => rw [e]; simp only [TState.term, inst_proj]; exact (Up.proj hS hr).mkAppN _
  | iota hf hl hι e _ => rw [e]; simp only [TState.term, inst_const, mkAppN_append]; exact (Up.iota hf hl hι).mkAppN _

theorem CStep.ok {s s' : TState} (h : CStep mode eager env c d s s') (hs : s.OK d) : s'.OK d := by
  cases h with
  | same _ h => exact h
  | lam =>
    refine ⟨hs.head.lam, fun v hv => ?_, fun a ha => hs.args a (List.mem_cons_of_mem _ ha)⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hs.args _ (by simp)
    · exact hs.env v hv
  | letE =>
    refine ⟨hs.head.letE.2, fun v hv => ?_, hs.args⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Good.inst0 hs.env hs.head.letE.1
    · exact hs.env v hv
  | ask _ _ h => exact h
  | proj _ _ _ h => exact h
  | iota _ _ _ _ h => exact h

/-- A run of `whnfCore`'s steps. -/
inductive CRun (mode : CheckMode) (eager : Bool) (env : Env) (c : Bool) (d : Nat) : TState → TState → Prop
  | refl (s : TState) : CRun mode eager env c d s s
  | tail {s s' s'' : TState} : CRun mode eager env c d s s' → CStep mode eager env c d s' s'' → CRun mode eager env c d s s''

theorem CRun.up {s s' : TState} (h : CRun mode eager env c d s s') : Up mode eager env c d s'.term s.term := by
  induction h with
  | refl => exact Up.refl _
  | tail _ h ih => exact h.up.trans ih

theorem CRun.ok {s s' : TState} (h : CRun mode eager env c d s s') (hs : s.OK d) : s'.OK d := by
  induction h with
  | refl => exact hs
  | tail _ h ih => exact h.ok ih

theorem CRun.trans {s s' s'' : TState} (h₁ : CRun mode eager env c d s s') (h₂ : CRun mode eager env c d s' s'') : CRun mode eager env c d s s'' := by
  induction h₂ with
  | refl => exact h₁
  | tail _ h ih => exact ih.tail h

theorem CStep.run {s s' : TState} (h : CStep mode eager env c d s s') : CRun mode eager env c d s s' := (CRun.refl s).tail h

/-- `n` binders around a body, the outermost first. -/
def lams (ts : List Expr) (b : Expr) : Expr := ts.foldr .lam b

/-- **The bulk step**: as many binders as arguments are taken at once, and the arguments taken stand in front of the environment, the last one first. -/
theorem CRun.lams : ∀ (ts : List Expr) (b : Expr) (as V A : List Expr), ts.length = as.length →
    CRun mode eager env c d ⟨lams ts b, V, as ++ A⟩ ⟨b, as.reverse ++ V, A⟩
  | [], b, [], V, A, _ => CRun.refl _
  | t :: ts, b, a :: as, V, A, h => by
    have ih : CRun mode eager env c d _ _ := CRun.lams ts b as (a :: V) A (by simpa using h)
    have e : as.reverse ++ a :: V = (a :: as).reverse ++ V := by simp
    rw [e] at ih
    exact (CStep.lam (t := t) (b := Head.lams ts b) (a := a) (V := V) (A := as ++ A)).run.trans ih
  | [], _, _ :: _, _, _, h => by simp at h
  | _ :: _, _, [], _, _, h => by simp at h

/-- **The rule's term as a state**: the body under its binders with the values as its environment, the last one first. -/
theorem term_iotaReduct (rl : RecRule) (lps : List Name) (us : List Level) (rP : Nat) (vals A : List Expr) :
    TState.term ⟨(rl.rhs.lamBody (rP + rl.nfields)).instantiateLevelParams lps us, vals.reverse, A⟩ = Expr.mkAppN (rl.iotaReduct lps us rP vals) A := rfl

/-! ## Where `whnfCore` ends -/

/-- A head that is no constant has no recursor rule. -/
theorem iotaRec_none_head {r : CoreFns} {H : Expr} (hH : ∀ K us, H.getAppFn ≠ .const K us) (xs : List Expr) :
    iotaRec mode r env d (Expr.mkAppN H xs) = .ok none := by
  have hfn : (Expr.mkAppN H xs).getAppFn = H.getAppFn := Expr.getAppFn_mkAppN ..
  unfold iotaRec
  rw [hfn]
  cases hx : H.getAppFn with
  | const K us => exact absurd hx (hH K us)
  | _ => rfl

/-- An application is a lambda only where there is no argument. -/
theorem mkAppN_ne_lam {H : Expr} (hl : ∀ t b, H ≠ .lam t b) : ∀ (xs : List Expr) (t b : Expr), Expr.mkAppN H xs ≠ .lam t b
  | [], t, b => hl t b
  | x :: xs, t, b => mkAppN_ne_lam (H := .app H x) (fun _ _ h => nomatch h) xs t b

/-- **A head that `whnfCore` leaves as it is stands with all its arguments**, when it is no lambda and no recursor rule fires on the way. -/
theorem whnfCore_stuck {H : Expr} (hH : whnfCore mode eager env d H c = .ok H) (hl : ∀ t b, H ≠ .lam t b) (xs : List Expr)
    (h : ∀ ys zs, ys ≠ [] → ys ++ zs = xs → iotaRec mode (pureFns mode eager env) env d (Expr.mkAppN H ys) = .ok none) :
    whnfCore mode eager env d (Expr.mkAppN H xs) c = .ok (Expr.mkAppN H xs) := by
  match hx : xs with
  | [] => exact hH
  | b :: bs =>
    obtain ⟨as, a, ha⟩ : ∃ as a, xs = as ++ [a] :=
      ⟨xs.dropLast, xs.getLast (by rw [hx]; simp), (List.dropLast_concat_getLast _).symm⟩
    rw [← hx, ha] at h ⊢
    have ih := whnfCore_stuck hH hl as (fun ys zs hy hz => h ys (zs ++ [a]) hy (by rw [← List.append_assoc, hz]))
    rw [mkAppN_snoc, whnfCore_unfold, body_app]
    show (whnfCore mode eager env d _ c >>= _) = _
    rw [ih]
    refine appArm_stuck (mkAppN_ne_lam hl as) ?_
    rw [← mkAppN_snoc]
    exact h _ [] (by simp) (by simp)
termination_by xs.length
decreasing_by rw [← hx, ha]; simp

/-- The same for a head that is no constant: no rule to ask. -/
theorem whnfCore_stuck_head {H : Expr} (hH : whnfCore mode eager env d H c = .ok H) (hl : ∀ t b, H ≠ .lam t b) (hc : ∀ K us, H.getAppFn ≠ .const K us)
    (xs : List Expr) : whnfCore mode eager env d (Expr.mkAppN H xs) c = .ok (Expr.mkAppN H xs) :=
  whnfCore_stuck hH hl xs fun ys _ _ _ => iotaRec_none_head hc ys

theorem whnfCore_sort (u : Level) : whnfCore mode eager env d (.sort u) c = .ok (.sort u) := by rw [whnfCore_unfold]; rfl
theorem whnfCore_forallE (t b : Expr) : whnfCore mode eager env d (.forallE t b) c = .ok (.forallE t b) := by rw [whnfCore_unfold]; rfl
theorem whnfCore_lit (l : Literal) : whnfCore mode eager env d (.lit l) c = .ok (.lit l) := by rw [whnfCore_unfold]; rfl
theorem whnfCore_fvar (i : Nat) (t : Expr) : whnfCore mode eager env d (.fvar i t) c = .ok (.fvar i t) := by rw [whnfCore_unfold]; rfl

/-! ## The loop of `whnf` -/

/-- One round that unfolds a definition behind `whnfCore`'s answer. -/
theorem LUp.round {X W X₂ : Expr} (h1 : whnfCore mode eager env d X false = .ok W)
    (hn : reduceNat (pureFns mode eager env) env d W = .ok none) (hu : unfoldDefinition env W = some X₂) :
    LUp mode eager env d 1 X₂ X := fun n v hl => by
  rw [loop_step h1, hn]; simp only [bind, Except.bind, hu]; exact hl

/-- One round that takes the answer of a `Nat` operation, no literal. -/
theorem LUp.nat {X W X₂ : Expr} (h1 : whnfCore mode eager env d X false = .ok W)
    (hn : reduceNat (pureFns mode eager env) env d W = .ok (some X₂)) (hl : X₂.isLit = false) : LUp mode eager env d 1 X₂ X := fun n v h => by
  rw [loop_step h1, hn]; simp only [bind, Except.bind, hl, Bool.false_eq_true, ↓reduceIte]; exact h

/-- **A run of the loop** with `k` rounds. -/
inductive TRun (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) : Nat → TState → TState → Prop
  | refl (s : TState) : TRun mode eager env d 0 s s
  /-- A step of `whnfCore`: no round. -/
  | core {k : Nat} {s s' s'' : TState} : TRun mode eager env d k s s' → CStep mode eager env false d s' s'' → TRun mode eager env d k s s''
  /-- A definition is unfolded behind `whnfCore`'s answer: one round. -/
  | delta {k : Nat} {s s' s'' : TState} {W X₂ : Expr} : TRun mode eager env d k s s' → whnfCore mode eager env d s'.term false = .ok W →
      reduceNat (pureFns mode eager env) env d W = .ok none → unfoldDefinition env W = some X₂ → s''.term = X₂ → s''.OK d →
      TRun mode eager env d (k + 1) s s''
  /-- A `Nat` operation answers with a term that is no literal: one round. -/
  | nat {k : Nat} {s s' s'' : TState} {W X₂ : Expr} : TRun mode eager env d k s s' → whnfCore mode eager env d s'.term false = .ok W →
      reduceNat (pureFns mode eager env) env d W = .ok (some X₂) → X₂.isLit = false → s''.term = X₂ → s''.OK d →
      TRun mode eager env d (k + 1) s s''

theorem TRun.lup {k : Nat} {s s' : TState} (h : TRun mode eager env d k s s') : LUp mode eager env d k s'.term s.term := by
  induction h with
  | refl => exact LUp.refl _
  | core _ h ih => simpa using h.up.loop.trans ih
  | delta _ h1 hn hu e _ ih => rw [e, Nat.add_comm]; exact (LUp.round h1 hn hu).trans ih
  | nat _ h1 hn hl e _ ih => rw [e, Nat.add_comm]; exact (LUp.nat h1 hn hl).trans ih

theorem TRun.ok {k : Nat} {s s' : TState} (h : TRun mode eager env d k s s') (hs : s.OK d) : s'.OK d := by
  induction h with
  | refl => exact hs
  | core _ h ih => exact h.ok (ih hs)
  | delta _ _ _ _ _ h _ => exact h
  | nat _ _ _ _ _ h _ => exact h

theorem TRun.cores {k : Nat} {s s' s'' : TState} (h : TRun mode eager env d k s s') (h' : CRun mode eager env false d s' s'') :
    TRun mode eager env d k s s'' := by
  induction h' with
  | refl => exact h
  | tail _ h' ih => exact ih.core h'

/-- **The definition at the head**: a constant that `whnfCore` leaves as it is with its arguments, whose value goes on under any environment. -/
theorem TRun.unfold {k : Nat} {s : TState} {K : Name} {us : List Level} {V W A : List Expr} {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint}
    (h : TRun mode eager env d k s ⟨.const K us, V, A⟩) (hf : env.find? K = some (.defnInfo cv value hint)) (hl : us.length = cv.levelParams.length)
    (hn : reduceNat (pureFns mode eager env) env d (Expr.mkAppN (.const K us) A) = .ok none)
    (hv : Good d 0 (value.instantiateLevelParams cv.levelParams us)) (hW : ∀ w ∈ W, Good d 0 w) (hA : ∀ a ∈ A, Good d 0 a) :
    TRun mode eager env d (k + 1) s ⟨value.instantiateLevelParams cv.levelParams us, W, A⟩ := by
  have e : TState.term ⟨.const K us, V, A⟩ = Expr.mkAppN (.const K us) A := by simp only [TState.term, inst_const]
  have h1 : whnfCore mode eager env d (TState.term ⟨.const K us, V, A⟩) false = .ok (Expr.mkAppN (.const K us) A) := by
    rw [e]; exact whnfCore_const A fun _ _ _ _ _ h => by rw [hf] at h; cases h
  refine h.delta h1 hn (X₂ := Expr.mkAppN (value.instantiateLevelParams cv.levelParams us) A) ?_ ?_ ⟨hv.mono (Nat.zero_le _), hW, hA⟩
  · have hfn : (Expr.mkAppN (.const K us) A).getAppFn = .const K us := by rw [Expr.getAppFn_mkAppN]; rfl
    have hargs : (Expr.mkAppN (.const K us) A).getAppArgs = A := by rw [Expr.getAppArgs_mkAppN]; simp [Expr.getAppArgs]
    unfold unfoldDefinition
    rw [hfn]
    simp only [hf, hl, ↓reduceIte, hargs]
  · simp only [TState.term]; rw [hv.closed]

/-- Where the loop ends at once, with its answer. -/
def Ends (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (X W : Expr) : Prop :=
  ∀ n, whnfLoop (pureFns mode eager env) env d (n + 1) X = .ok W

/-- `whnfCore`'s answer, on which no `Nat` operation answers and which has no definition at its head. -/
theorem Ends.stop {X W : Expr} (h1 : whnfCore mode eager env d X false = .ok W) (hn : reduceNat (pureFns mode eager env) env d W = .ok none)
    (hu : unfoldDefinition env W = none) : Ends mode eager env d X W := fun n => by
  rw [loop_step h1, hn]; simp only [bind, Except.bind, hu]; rfl

/-- A `Nat` operation's literal. -/
theorem Ends.lit {X W L : Expr} (h1 : whnfCore mode eager env d X false = .ok W) (hn : reduceNat (pureFns mode eager env) env d W = .ok (some L))
    (hL : L.isLit = true) : Ends mode eager env d X L := fun n => by
  rw [loop_step h1, hn]; simp only [bind, Except.bind, hL, ↓reduceIte]; rfl

/-- **A run that ends where the loop ends gives the answer of con-leche's `whnf`**, when its rounds are fewer than the loop's. -/
theorem TRun.whnf {k : Nat} {s s' : TState} {W : Expr} (h : TRun mode eager env d k s s') (hk : k < whnfLoopFuel)
    (hW : Ends mode eager env d s'.term W) : whnf mode eager env d s.term = .ok W := by
  rw [whnf_unfold]
  show whnfLoop (pureFns mode eager env) env d whnfLoopFuel s.term = _
  have := h.lup (whnfLoopFuel - k - 1 + 1) W (hW _)
  rwa [show whnfLoopFuel - k - 1 + 1 + k = whnfLoopFuel by omega] at this

end ConLecheX86.Link.Head
