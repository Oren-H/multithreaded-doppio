module

public import ConLecheX86.F2.Models.Head.Field
import ConLeche.Verify.Shift

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche

/-! ## Terms with open arguments -/

/-- The open argument `j`: a variable of a number that no term at depth `d` has, of a type that no variable has. -/
def hole (d j : Nat) : Expr := .fvar (d + j) (.bvar 0)

/-- Put `f j` in for the open argument `j`. -/
def fill (d : Nat) (f : Nat → Expr) : Expr → Expr
  | .fvar i ty => if d ≤ i ∧ (ty == .bvar 0) = true then f (i - d) else .fvar i ty
  | .app a b => .app (fill d f a) (fill d f b)
  | .lam t b => .lam (fill d f t) (fill d f b)
  | .forallE t b => .forallE (fill d f t) (fill d f b)
  | .letE t v b => .letE (fill d f t) (fill d f v) (fill d f b)
  | .proj s i e => .proj s i (fill d f e)
  | .bvar j => .bvar j
  | .sort u => .sort u
  | .const n us => .const n us
  | .lit l => .lit l

/-- The arguments put in are closed. -/
def Cl (f : Nat → Expr) : Prop := ∀ j, (f j).looseBVarsBounded 0 = true

section Fill

variable {d : Nat} {f : Nat → Expr}

theorem fill_hole (j : Nat) : fill d f (hole d j) = f j := by
  unfold hole fill
  rw [ite_eq_left ⟨Nat.le_add_right d j, beq_self_eq_true _⟩, Nat.add_sub_cancel_left]

/-- A term of depth `d` has no open argument. -/
theorem fill_scoped : ∀ {t : Expr}, t.WScoped d → fill d f t = t := by
  intro t
  induction t with
  | fvar i ty _ =>
    intro h
    simp only [Expr.WScoped] at h
    unfold fill
    rw [ite_eq_right (fun hh => by omega)]
  | app a b iha ihb => intro h; simp only [Expr.WScoped] at h; simp only [fill, iha h.1, ihb h.2]
  | lam t b iht ihb => intro h; simp only [Expr.WScoped] at h; simp only [fill, iht h.1, ihb h.2]
  | forallE t b iht ihb => intro h; simp only [Expr.WScoped] at h; simp only [fill, iht h.1, ihb h.2]
  | letE t v b iht ihv ihb => intro h; simp only [Expr.WScoped] at h; simp only [fill, iht h.1, ihv h.2.1, ihb h.2.2]
  | proj s i e ih => intro h; simp only [Expr.WScoped] at h; simp only [fill, ih h]
  | _ => intro _; rfl

theorem fill_mkAppN : ∀ (xs : List Expr) (H : Expr), fill d f (Expr.mkAppN H xs) = Expr.mkAppN (fill d f H) (xs.map (fill d f))
  | [], _ => rfl
  | x :: xs, H => fill_mkAppN xs (.app H x)

/-- Closed stays closed. -/
theorem fill_bounded (hf : Cl f) : ∀ {t : Expr} {n : Nat}, t.looseBVarsBounded n = true → (fill d f t).looseBVarsBounded n = true := by
  intro t
  induction t with
  | fvar i ty _ =>
    intro n h
    unfold fill
    split
    · exact Expr.looseBVarsBounded_mono (Nat.zero_le _) (hf _)
    · exact h
  | app a b iha ihb => intro n h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h; simp only [fill, Expr.looseBVarsBounded, iha h.1, ihb h.2, Bool.and_self]
  | lam t b iht ihb => intro n h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h; simp only [fill, Expr.looseBVarsBounded, iht h.1, ihb h.2, Bool.and_self]
  | forallE t b iht ihb => intro n h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h; simp only [fill, Expr.looseBVarsBounded, iht h.1, ihb h.2, Bool.and_self]
  | letE t v b iht ihv ihb =>
    intro n h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [fill, Expr.looseBVarsBounded, iht h.1.1, ihv h.1.2, ihb h.2, Bool.and_self]
  | proj s i e ih => intro n h; simp only [Expr.looseBVarsBounded] at h; simp only [fill, Expr.looseBVarsBounded, ih h]
  | _ => intro n h; exact h

/-- **Putting the arguments in and putting an environment's values in may be exchanged.** -/
theorem fill_inst (hf : Cl f) {V : List Expr} (hV : ∀ v ∈ V, v.looseBVarsBounded 0 = true) : ∀ (t : Expr) (k : Nat),
    fill d f (t.instantiateList V k) = (fill d f t).instantiateList (V.map (fill d f)) k := by
  have hc : ∀ {X : Expr} (W : List Expr) (k : Nat), X.looseBVarsBounded 0 = true → X.instantiateList W k = X := fun W k h => by
    have := Expr.instantiateList_append_of_bounded (vs := []) (ws := W) (L := 0) (Nat.zero_le _) _ k (Expr.looseBVarsBounded_mono (Nat.zero_le _) h)
    rw [List.nil_append, Expr.instantiateList_nil] at this
    exact this
  intro t
  induction t with
  | bvar j =>
    intro k
    by_cases h1 : j < k
    · simp only [Expr.instantiateList, h1, ↓reduceIte, fill]
    · by_cases h2 : j - k < V.length
      · have h2' : j - k < (V.map (fill d f)).length := by simpa using h2
        have hv := hV _ (List.getElem_mem h2)
        rw [show fill d f (.bvar j) = .bvar j from rfl]
        rw [Expr.instantiateList, Expr.instantiateList]
        simp only [h1, ↓reduceIte, h2, h2', ↓reduceDIte, List.getElem_map]
        rw [hc _ _ hv, hc _ _ (fill_bounded hf hv)]
      · have h2' : ¬ j - k < (V.map (fill d f)).length := by simpa using h2
        rw [show fill d f (.bvar j) = .bvar j from rfl]
        rw [Expr.instantiateList, Expr.instantiateList]
        simp only [h1, ↓reduceIte, h2, ↓reduceDIte, List.length_map, fill]
  | fvar i ty _ =>
    intro k
    rw [show (Expr.fvar i ty).instantiateList V k = .fvar i ty by simp [Expr.instantiateList]]
    unfold fill
    split
    · exact (hc _ _ (hf _)).symm
    · simp [Expr.instantiateList]
  | app a b iha ihb => intro k; simp only [Expr.instantiateList, fill, iha, ihb]
  | lam t b iht ihb => intro k; simp only [Expr.instantiateList, fill, iht, ihb]
  | forallE t b iht ihb => intro k; simp only [Expr.instantiateList, fill, iht, ihb]
  | letE t v b iht ihv ihb => intro k; simp only [Expr.instantiateList, fill, iht, ihv, ihb]
  | proj s i e ih => intro k; simp only [Expr.instantiateList, fill, ih]
  | _ => intro k; simp [Expr.instantiateList, fill]

theorem fill_isApp {t : Expr} (h : IsApp t) : IsApp (fill d f t) := by
  obtain ⟨a, b, rfl⟩ := h; exact ⟨_, _, rfl⟩

/-! ### The proof record -/

variable {env : Env}

theorem proofPW_mkAppN {H : Expr} : ∀ (xs : List Expr), proofPW env.find? env.findTable? (Expr.mkAppN H xs) = proofPW env.find? env.findTable? H := by
  intro xs
  induction xs generalizing H with
  | nil => rfl
  | cons x xs ih => rw [show Expr.mkAppN H (x :: xs) = Expr.mkAppN (.app H x) xs from rfl, ih]; rfl

theorem proofPW_hole (i : Nat) : proofPW env.find? env.findTable? (.fvar i (.bvar 0)) = none := rfl

/-- **A known record is no open argument's**, so it stays. -/
theorem proofPW_fill {pw : PropWhen} : ∀ {t : Expr}, proofPW env.find? env.findTable? t = some pw → proofPW env.find? env.findTable? (fill d f t) = some pw := by
  intro t
  induction t with
  | fvar i ty _ =>
    intro h
    unfold fill
    split
    · rename_i hh
      rw [beq_iff_eq.mp hh.2, proofPW_hole] at h
      cases h
    · exact h
  | app a b iha _ => intro h; exact iha h
  | lam t b _ ihb => intro h; exact ihb h
  | letE t v b _ _ ihb => intro h; exact ihb h
  | _ => intro h; exact h

theorem fill_head {pw : PropWhen} {K : Name} {us : List Level} : ∀ {t : Expr}, proofPW env.find? env.findTable? t = some pw →
    (fill d f t).getAppFn = .const K us → t.getAppFn = .const K us := by
  intro t
  induction t with
  | fvar i ty _ =>
    intro h hh
    unfold fill at hh
    split at hh
    · rename_i hc
      rw [beq_iff_eq.mp hc.2, proofPW_hole] at h
      cases h
    · exact hh
  | app a b iha _ => intro h hh; exact iha h hh
  | _ => intro _ hh; first | exact hh | exact nomatch hh

variable (env) in
/-- **A stored constructor is no operation**, or it is `Nat.succ`, of the family `Nat`. -/
def CtorsOK : Prop := ∀ K cv nP nF T, env.find? K = some (.ctorInfo cv nP nF T) → NoOp K ∨ (K = natSuccName ∧ T = natName)

theorem ctorTarget_none {e : Expr} (h : ∀ K us, e.getAppFn = .const K us → ∀ cv nP nF T, env.find? K ≠ some (.ctorInfo cv nP nF T)) : ctorTarget env e = none := by
  unfold ctorTarget
  split
  · rfl
  split
  · rename_i c us hc
    split
    · rename_i hf; exact absurd hf (h _ _ hc _ _ _ _)
    · rfl
  · rfl

end Fill

/-! ## The constructor's shortcut in front of a comparison -/

section Shortcut

variable {mode : CheckMode} {eager : Bool} {env : Env} {d : Nat}

variable (env) in
/-- Con-leche's shortcut for a constructor's application changes nothing: there is none on either side, or one constructor on both. -/
def CtorSame (a b : Expr) : Prop := (ctorTarget env a = none ∧ ctorTarget env b = none) ∨ ∃ K us cv nP nF T xs ys,
  env.find? K = some (.ctorInfo cv nP nF T) ∧ NoOp K ∧ a = Expr.mkAppN (.const K us) xs ∧ b = Expr.mkAppN (.const K us) ys

/-- **The comparison is what stands behind the shortcut.** -/
theorem yes_of_lazy {a b : Expr} (hh : CtorSame env a b) (hz : defeqLazy mode eager (pureFns mode eager env) env d a b = .ok true) : E mode eager env d a b := by
  unfold E
  rw [isDefEqCore_unfold]
  unfold defeqBody
  by_cases hab : a = b
  · subst hab; simp only [beq_self_eq_true, ↓reduceIte]; rfl
  simp only [beq_eq_false_iff_ne.mpr hab, Bool.false_eq_true, ↓reduceIte]
  rcases hh with ⟨ta, tb⟩ | ⟨K, us, cv, nP, nF, T, xs, ys, hf, hK, rfl, rfl⟩
  · have fa : ctorTargetFor env eager a b = none := by unfold ctorTargetFor; split <;> simp [tb]
    have fb : ctorTargetFor env eager b a = none := by unfold ctorTargetFor; split <;> simp [ta]
    simp only [fa, fb]
    exact hz
  have hnd : ∀ cv v hint, env.find? K ≠ some (.defnInfo cv v hint) := fun _ _ _ h => by rw [hf] at h; cases h
  have hnr : ∀ cv mI rP isK rules, env.find? K ≠ some (.recInfo cv mI rP isK rules) := fun _ _ _ _ _ h => by rw [hf] at h; cases h
  have hw : ∀ zs : List Expr, (pureFns mode eager env).whnf d (Expr.mkAppN (.const K us) zs) = .ok (Expr.mkAppN (.const K us) zs) :=
    fun zs => Ends.whnf (Ends.const hnr (fun _ _ _ h => absurd h (hnd _ _ _)) (fun _ => ⟨hK.1, hK.2.1⟩) (fun _ => hK.2.2))
  have hh : ∀ zs : List Expr, ctorHeadAgainst env K (Expr.mkAppN (.const K us) zs) = some true := fun zs => by
    unfold ctorHeadAgainst; rw [getAppFn_const]; simp only [beq_self_eq_true, ↓reduceIte]
  have hc : ∀ {zs ws : List Expr} {c : Name}, ctorTargetFor env eager (Expr.mkAppN (.const K us) zs) (Expr.mkAppN (.const K us) ws) = some c → c = K := by
    intro zs ws c h
    unfold ctorTargetFor at h
    split at h
    · exact ctorTarget_const h
    · cases h
  cases h1 : ctorTargetFor env eager (Expr.mkAppN (.const K us) xs) (Expr.mkAppN (.const K us) ys) with
  | some c =>
    obtain rfl := hc h1
    simp only [bind, Except.bind, hw xs, hh, hz]
  | none =>
    cases h2 : ctorTargetFor env eager (Expr.mkAppN (.const K us) ys) (Expr.mkAppN (.const K us) xs) with
    | some c =>
      obtain rfl := hc h2
      simp only [bind, Except.bind, hw ys, hh, hz]
    | none => exact hz

/-- **Two applications whose records say 'a proof' are equal**, whatever stands in them. -/
theorem proofs_yes {a b : Expr} {pw : PropWhen} (ha : IsApp a) (hb : IsApp b) (hh : CtorSame env a b)
    (h1 : proofPW env.find? env.findTable? a = some pw) (h2 : proofPW env.find? env.findTable? b = some pw) (hp : pw.isProp = true) : E mode eager env d a b := by
  refine yes_of_lazy hh ?_
  rw [defeqLazy_eq]
  by_cases hab : a = b
  · subst hab; rw [quick_same]; rfl
  rw [quick_app ha hb hab]
  have : propIrrel (pureFns mode eager env) env d a b = .ok true := by
    unfold propIrrel
    simp only [notProofFast, isProofFast, h1, h2, hp]
    rfl
  simp only [bind, Except.bind, this]
  rfl

/-- One term at two choices of its open arguments: the shortcut changes nothing. -/
theorem CtorSame.fill (hC : CtorsOK env) {t : Expr} {pw : PropWhen} (hp : proofPW env.find? env.findTable? t = some pw) (x y : Nat → Expr) :
    CtorSame env (fill d x t) (fill d y t) := by
  by_cases hc : ∃ K us, t.getAppFn = .const K us ∧ ∃ cv nP nF T, env.find? K = some (.ctorInfo cv nP nF T)
  · obtain ⟨K, us, hK, cv, nP, nF, T, hf⟩ := hc
    have e : t = Expr.mkAppN (.const K us) t.getAppArgs := by rw [← hK, Expr.mkAppN_getApp]
    rw [e, fill_mkAppN, fill_mkAppN]
    rcases hC _ _ _ _ _ hf with hN | ⟨rfl, rfl⟩
    · exact .inr ⟨K, us, cv, nP, nF, T, _, _, hf, hN, rfl, rfl⟩
    · have ht : ∀ zs : List Expr, ctorTarget env (Expr.mkAppN (.const natSuccName us) zs) = none := fun zs => by
        unfold ctorTarget
        split
        · rfl
        rw [getAppFn_const]
        simp only [hf, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact .inl ⟨ht _, ht _⟩
  · have hn : ∀ f : Nat → Expr, ctorTarget env (Head.fill d f t) = none := fun f => ctorTarget_none fun K us h cv nP nF T hf => hc ⟨K, us, fill_head hp h, cv, nP, nF, T, hf⟩
    exact .inl ⟨hn _, hn _⟩

end Shortcut

/-! ## The mask -/

variable (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat)

/-- **`t` reduces to `t'` with the arguments open**: for every choice of closed arguments. -/
def Red (c : Bool) (t t' : Expr) : Prop := ∀ f, Cl f → whnfCore mode eager env d (fill d f t) c = .ok (fill d f t')

mutual
/-- **A question place**: comparing `t` at two choices of the arguments asks at most the arguments `A`. -/
inductive MQ (A : Nat → Prop) : Expr → Prop
  | closed {t : Expr} : t.WScoped d → MQ A t
  | asked {j : Nat} : A j → MQ A (hole d j)
  | proof {t : Expr} {pw : PropWhen} : IsApp t → proofPW env.find? env.findTable? t = some pw → pw.isProp = true → MQ A t
  | new {t t' : Expr} {k : Nat} {pw : PropWhen} : IsApp t → proofPW env.find? env.findTable? t = some pw → Red mode eager env d true t t' →
      k < defeqLoopFuel → ML A k t' → MQ A t
inductive MQs (A : Nat → Prop) : List Expr → Prop
  | nil : MQs A []
  | cons {t : Expr} {ts : List Expr} : MQ A t → MQs A ts → MQs A (t :: ts)
/-- **In the loop of the lazy unfoldings.** -/
inductive ML (A : Nat → Prop) : Nat → Expr → Prop
  | closed {t : Expr} : t.WScoped d → ML A 0 t
  | inert {K : Name} {us : List Level} {as : List Expr} : (∀ cv v h, env.find? K ≠ some (.defnInfo cv v h)) → NoOp K → MQs A as →
      ML A 0 (Expr.mkAppN (.const K us) as)
  | succ {us : List Level} {as : List Expr} : (∀ cv v h, env.find? natSuccName ≠ some (.defnInfo cv v h)) → MQs A as →
      ML A 0 (Expr.mkAppN (.const natSuccName us) as)
  | stuck {H : Expr} {as : List Expr} : H.WScoped d → (∀ K us, H.getAppFn ≠ .const K us) → (∀ t b, H ≠ .lam t b) → (∀ f x, H ≠ .app f x) →
      whnfCore mode eager env d H false = .ok H → MQs A as → ML A 0 (Expr.mkAppN H as)
  | regular {K : Name} {us : List Level} {cv : ConstantVal} {v : Expr} {h : Nat} {as : List Expr} : env.find? K = some (.defnInfo cv v (.regular h)) →
      us.length = cv.levelParams.length → NoOp K → MQs A as → ML A 0 (Expr.mkAppN (.const K us) as)
  | unfold {K : Name} {us : List Level} {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint} {as : List Expr} {t : Expr} {k : Nat} :
      env.find? K = some (.defnInfo cv v hint) → us.length = cv.levelParams.length → (∀ h, hint ≠ .regular h) → NoOp K →
      (v.instantiateLevelParams cv.levelParams us).WScoped d → Red mode eager env d true (Expr.mkAppN (v.instantiateLevelParams cv.levelParams us) as) t →
      ML A k t → ML A (k + 1) (Expr.mkAppN (.const K us) as)
  | field {sn : Name} {i : Nat} {S W t : Expr} {as : List Expr} : as ≠ [] → S.WScoped d → whnfCore mode eager env d (.proj sn i S) false = .ok W →
      W ≠ .proj sn i S → Red mode eager env d false (Expr.mkAppN (.proj sn i S) as) t → MQ A t → ML A 0 (Expr.mkAppN (.proj sn i S) as)
end

variable {mode eager env d}

mutual
/-- **At two choices of the arguments that agree where the mask asks, the comparison is in step.** -/
theorem MQ.sim (hC : CtorsOK env) {A : Nat → Prop} {x y : Nat → Expr} (hx : Cl x) (hy : Cl y) (hA : ∀ j, A j → E mode eager env d (x j) (y j)) :
    ∀ {t : Expr}, MQ mode eager env d A t → Ask mode eager env d (fill d x t) (fill d y t)
  | _, .closed h => by rw [fill_scoped h, fill_scoped h]; exact .same _
  | _, .asked h => by rw [fill_hole, fill_hole]; exact .yes (hA _ h)
  | _, .proof ha hp h => .yes (proofs_yes (fill_isApp ha) (fill_isApp ha) (CtorSame.fill hC hp x y) (proofPW_fill hp) (proofPW_fill hp) h)
  | _, .new ha hp hr hk hl => .yes (yes_of_lazy (CtorSame.fill hC hp x y) (defeqLazy_yes (fill_isApp ha) (fill_isApp ha) ⟨_, proofPW_fill hp, proofPW_fill hp⟩
      (hr x hx) (hr y hy) (Loop.run (ML.sim hC hx hy hA hl) _ hk)))
theorem MQs.sim (hC : CtorsOK env) {A : Nat → Prop} {x y : Nat → Expr} (hx : Cl x) (hy : Cl y) (hA : ∀ j, A j → E mode eager env d (x j) (y j)) :
    ∀ {ts : List Expr}, MQs mode eager env d A ts → Asks mode eager env d (ts.map (fill d x)) (ts.map (fill d y))
  | _, .nil => .nil
  | _, .cons h hs => .cons (MQ.sim hC hx hy hA h) (MQs.sim hC hx hy hA hs)
theorem ML.sim (hC : CtorsOK env) {A : Nat → Prop} {x y : Nat → Expr} (hx : Cl x) (hy : Cl y) (hA : ∀ j, A j → E mode eager env d (x j) (y j)) :
    ∀ {k : Nat} {t : Expr}, ML mode eager env d A k t → Loop mode eager env d k (fill d x t) (fill d y t)
  | _, _, .closed h => by rw [fill_scoped h, fill_scoped h]; exact .same _
  | _, _, .inert hd hK h => by
    rw [fill_mkAppN, fill_mkAppN]; exact .inert hd hK (MQs.sim hC hx hy hA h)
  | _, _, .succ hd h => by
    rw [fill_mkAppN, fill_mkAppN]; exact .succ hd (MQs.sim hC hx hy hA h)
  | _, _, .stuck hs hc hl hH hw h => by
    rw [fill_mkAppN, fill_mkAppN, fill_scoped hs, fill_scoped hs]; exact .stuck hc hl hH hw (MQs.sim hC hx hy hA h)
  | _, _, .regular hf hl hK h => by
    rw [fill_mkAppN, fill_mkAppN]; exact .regular hf hl hK (MQs.sim hC hx hy hA h)
  | _, _, .unfold hf hl hh hK hs hr h => by
    have h1 := hr x hx
    have h2 := hr y hy
    rw [fill_mkAppN, fill_scoped hs] at h1 h2
    rw [fill_mkAppN, fill_mkAppN]
    exact .unfold hf hl hh hK (by simp) h1 h2 (ML.sim hC hx hy hA h)
  | _, _, .field (sn := sn) (i := i) (S := S) ha hs hW hne hr h => by
    have h1 := hr x hx
    have h2 := hr y hy
    have hf : ∀ z : Nat → Expr, fill d z (.proj sn i S) = .proj sn i S := fun z => by simp only [fill, fill_scoped hs]
    rw [fill_mkAppN, hf] at h1 h2 ⊢
    rw [fill_mkAppN, hf]
    refine .field (by simpa using ha) (by simpa using ha) h1 h2 ?_ (MQ.sim hC hx hy hA h)
    rintro ⟨he, -⟩
    rw [he] at h1
    have := answer_head h1
    rw [hW] at this
    cases this
    exact hne rfl
end

/-- The open arguments `0 .. m - 1`. -/
def holes (d m : Nat) : List Expr := (List.range m).map (hole d)

theorem fill_holes {f : Nat → Expr} (m : Nat) : (holes d m).map (fill d f) = (List.range m).map f := by
  unfold holes
  rw [List.map_map]
  congr 1
  funext j
  exact fill_hole j

/-- **THE MASK.** A closed term `W` whose application to `m` open arguments reduces to `t`, and `t` asks at most the arguments `A`. If con-leche's
comparison says yes on `x j` and `y j` for each of these, then `W x..` and `W y..` have answers of `whnfCore`, and con-leche's comparison of the two
answers says yes. -/
theorem mask_yes (hC : CtorsOK env) {A : Nat → Prop} {W t : Expr} {m : Nat} {x y : Nat → Expr} (hW : W.WScoped d)
    (hr : Red mode eager env d false (Expr.mkAppN W (holes d m)) t) (ht : MQ mode eager env d A t) (hx : Cl x) (hy : Cl y)
    (hA : ∀ j, A j → E mode eager env d (x j) (y j)) :
    ∃ a b, whnfCore mode eager env d (Expr.mkAppN W ((List.range m).map x)) false = .ok a ∧
      whnfCore mode eager env d (Expr.mkAppN W ((List.range m).map y)) false = .ok b ∧ isDefEqCore mode eager env d a b = .ok true := by
  have h1 := hr x hx
  have h2 := hr y hy
  rw [fill_mkAppN, fill_scoped hW, fill_holes] at h1 h2
  exact ⟨_, _, h1, h2, Ask.yes_of (MQ.sim hC hx hy hA ht)⟩

/-! ## Reductions with the arguments open -/

/-- The state at one choice of the arguments. -/
def TState.fill (d : Nat) (f : Nat → Expr) (s : TState) : TState := ⟨Head.fill d f s.T, s.V.map (Head.fill d f), s.A.map (Head.fill d f)⟩

/-- The values of the environment are closed (an open argument is). -/
def Vals (V : List Expr) : Prop := ∀ v ∈ V, v.looseBVarsBounded 0 = true

theorem term_fill {f : Nat → Expr} (hf : Cl f) {s : TState} (hV : Vals s.V) : fill d f s.term = (s.fill d f).term := by
  simp only [TState.term, TState.fill, fill_mkAppN, fill_inst hf hV]

variable {c : Bool}

variable (mode eager env d) in
/-- **A run with the arguments open**: whatever is put in for them, what `whnfCore` answers at its end it answers at its start. -/
def HUp (c : Bool) (s s' : TState) : Prop := ∀ f, Cl f → Up mode eager env c d (s'.fill d f).term (s.fill d f).term

/-- A binder takes an argument, open or not. -/
theorem HUp.lam {t b a : Expr} {V A : List Expr} : HUp mode eager env d c ⟨.lam t b, V, a :: A⟩ ⟨b, a :: V, A⟩ :=
  fun _ _ => (Up.lam _ _ _ _).mkAppN _

/-- It ends at a constant that is no recursor, with any arguments. -/
theorem still_const {K : Name} {us : List Level} (as : List Expr) (hr : ∀ cv mI rP isK rules, env.find? K ≠ some (.recInfo cv mI rP isK rules)) :
    ∀ f, Cl f → whnfCore mode eager env d (fill d f (Expr.mkAppN (.const K us) as)) c = .ok (fill d f (Expr.mkAppN (.const K us) as)) := fun f _ => by
  rw [fill_mkAppN]; exact whnfCore_const _ hr

/-- It ends at a head without an open argument that stands still by itself, no lambda and no constant (a free variable, a projection). -/
theorem still_head {H : Expr} (as : List Expr) (hs : H.WScoped d) (hl : ∀ t b, H ≠ .lam t b) (hc : ∀ K us, H.getAppFn ≠ .const K us)
    (hw : whnfCore mode eager env d H c = .ok H) :
    ∀ f, Cl f → whnfCore mode eager env d (fill d f (Expr.mkAppN H as)) c = .ok (fill d f (Expr.mkAppN H as)) := fun f _ => by
  rw [fill_mkAppN, fill_scoped hs]; exact whnfCore_stuck_head hw hl hc _

/-! ## The use -/

end ConLecheX86.Link.Head
