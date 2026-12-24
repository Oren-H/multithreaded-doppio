module

public import ConLecheX86.F2.Models.Head.LinkConst

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche

variable {mode : CheckMode} {eager : Bool} {env : Env} {c : Bool} {d : Nat}

/-! ## The variables' places -/

def clo (d n : Nat) (us : List Expr) (e : Expr) : Expr := (e.abstractRange d n 0).instantiateList us 0

/-- The place of a binder is no matter for the terms that are put in, when these have no loose variable. -/
theorem clo_at {d n : Nat} {us : List Expr} (hl : us.length = n) (hu : ∀ u ∈ us, u.looseBVarsBounded 0 = true) (k : Nat) :
    ∀ (e : Expr) (j : Nat), e.looseBVarsBounded j = true →
      (e.abstractRange d n (k + j)).instantiateList us (k + j) = (e.abstractRange d n j).instantiateList us j := by
  intro e
  induction e with
  | bvar i =>
    intro j hb
    have hi : i < j := by simpa [Expr.looseBVarsBounded] using hb
    simp only [Expr.abstractRange, Expr.instantiateList, ite_eq_left (show i < k + j by omega), ite_eq_left hi]
  | fvar i ty _ =>
    intro j _
    simp only [Expr.abstractRange]
    split
    · rename_i h
      have e1 : ∀ m, m + (d + n - 1 - i) - m < us.length := fun m => by omega
      have key : ∀ m, (Expr.bvar (m + (d + n - 1 - i))).instantiateList us m = us[d + n - 1 - i]'(by omega) := fun m => by
        rw [Expr.instantiateList, ite_eq_right (by omega), dite_eq_left (e1 m)]
        have : us[m + (d + n - 1 - i) - m]'(e1 m) = us[d + n - 1 - i]'(by omega) := by congr 1; omega
        rw [this]
        exact Expr.instantiateList_eq_self (Expr.looseBVarsBounded_mono (Nat.zero_le _) (hu _ (List.getElem_mem _)))
      rw [key, key]
    · simp only [Expr.instantiateList]
  | sort u => intro j _; simp only [Expr.abstractRange, Expr.instantiateList]
  | const n us => intro j _; simp only [Expr.abstractRange, Expr.instantiateList]
  | lit l => intro j _; simp only [Expr.abstractRange, Expr.instantiateList]
  | app f a ihf iha =>
    intro j hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.abstractRange, Expr.instantiateList, ihf j hb.1, iha j hb.2]
  | lam t b iht ihb =>
    intro j hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    have := ihb (j + 1) hb.2
    rw [← Nat.add_assoc] at this
    simp only [Expr.abstractRange, Expr.instantiateList, iht j hb.1, this]
  | forallE t b iht ihb =>
    intro j hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    have := ihb (j + 1) hb.2
    rw [← Nat.add_assoc] at this
    simp only [Expr.abstractRange, Expr.instantiateList, iht j hb.1, this]
  | letE t v b iht ihv ihb =>
    intro j hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    have := ihb (j + 1) hb.2
    rw [← Nat.add_assoc] at this
    simp only [Expr.abstractRange, Expr.instantiateList, iht j hb.1.1, ihv j hb.1.2, this]
  | proj s i e ih =>
    intro j hb
    simp only [Expr.looseBVarsBounded] at hb
    simp only [Expr.abstractRange, Expr.instantiateList, ih j hb]

/-- What is put in has no loose variable, so the term has none but its own. -/
theorem clo_bounded {d n : Nat} {us : List Expr} (hl : us.length = n) (hu : ∀ u ∈ us, u.looseBVarsBounded 0 = true) :
    ∀ (e : Expr) (j : Nat), e.looseBVarsBounded j = true → ((e.abstractRange d n j).instantiateList us j).looseBVarsBounded j = true := by
  intro e
  induction e with
  | bvar i =>
    intro j hb
    have hi : i < j := by simpa [Expr.looseBVarsBounded] using hb
    simp only [Expr.abstractRange, Expr.instantiateList, ite_eq_left hi]; exact hb
  | fvar i ty _ =>
    intro j _
    simp only [Expr.abstractRange]
    split
    · rename_i h
      have e1 : j + (d + n - 1 - i) - j < us.length := by omega
      have hb := Expr.looseBVarsBounded_mono (Nat.zero_le j) (hu _ (List.getElem_mem e1))
      rw [Expr.instantiateList, ite_eq_right (by omega), dite_eq_left e1, Expr.instantiateList_eq_self hb]
      exact hb
    · simp only [Expr.instantiateList, Expr.looseBVarsBounded]
  | sort u => intro j _; simp only [Expr.abstractRange, Expr.instantiateList, Expr.looseBVarsBounded]
  | const n us => intro j _; simp only [Expr.abstractRange, Expr.instantiateList, Expr.looseBVarsBounded]
  | lit l => intro j _; simp only [Expr.abstractRange, Expr.instantiateList, Expr.looseBVarsBounded]
  | app f a ihf iha =>
    intro j hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.abstractRange, Expr.instantiateList, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨ihf j hb.1, iha j hb.2⟩
  | lam t b iht ihb =>
    intro j hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.abstractRange, Expr.instantiateList, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨iht j hb.1, ihb (j + 1) hb.2⟩
  | forallE t b iht ihb =>
    intro j hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.abstractRange, Expr.instantiateList, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨iht j hb.1, ihb (j + 1) hb.2⟩
  | letE t v b iht ihv ihb =>
    intro j hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.abstractRange, Expr.instantiateList, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨⟨iht j hb.1.1, ihv j hb.1.2⟩, ihb (j + 1) hb.2⟩
  | proj s i e ih =>
    intro j hb
    simp only [Expr.looseBVarsBounded] at hb
    simp only [Expr.abstractRange, Expr.instantiateList, Expr.looseBVarsBounded]
    exact ih j hb

/-- **Terms put into a body without variables**: the replacement goes into the terms. -/
theorem clo_inst {d n : Nat} {us vs : List Expr} (hl : us.length = n) (hu : ∀ u ∈ us, u.looseBVarsBounded 0 = true) (hv : ∀ v ∈ vs, v.looseBVarsBounded 0 = true) :
    ∀ (b : Expr) (k : Nat), b.hasFvar = false → b.looseBVarsBounded (k + vs.length) = true →
      ((b.instantiateList vs k).abstractRange d n k).instantiateList us k = b.instantiateList (vs.map (clo d n us)) k := by
  intro b
  induction b with
  | bvar i =>
    intro k _ hb
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
    by_cases hi : i < k
    · simp only [Expr.instantiateList, ite_eq_left hi, Expr.abstractRange]
    · have h1 : i - k < vs.length := by omega
      have h2 : i - k < (vs.map (clo d n us)).length := by rw [List.length_map]; exact h1
      have hc := hv _ (List.getElem_mem h1)
      have hcb : (clo d n us vs[i - k]).looseBVarsBounded 0 = true := clo_bounded hl hu _ 0 hc
      rw [Expr.instantiateList, ite_eq_right hi, dite_eq_left h1, Expr.instantiateList_eq_self (Expr.looseBVarsBounded_mono (Nat.zero_le k) hc),
        Expr.instantiateList, ite_eq_right hi, dite_eq_left h2, List.getElem_map, Expr.instantiateList_eq_self (Expr.looseBVarsBounded_mono (Nat.zero_le k) hcb)]
      exact clo_at hl hu k _ 0 hc
  | fvar i ty _ => intro k h; simp [Expr.hasFvar] at h
  | sort u => intro k _ _; simp only [Expr.abstractRange, Expr.instantiateList]
  | const n us => intro k _ _; simp only [Expr.abstractRange, Expr.instantiateList]
  | lit l => intro k _ _; simp only [Expr.abstractRange, Expr.instantiateList]
  | app f a ihf iha =>
    intro k h hb
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.abstractRange, Expr.instantiateList, ihf k h.1 hb.1, iha k h.2 hb.2]
  | lam t b iht ihb =>
    intro k h hb
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.abstractRange, Expr.instantiateList, iht k h.1 hb.1, ihb (k + 1) h.2 (by rw [show k + 1 + vs.length = k + vs.length + 1 by omega]; exact hb.2)]
  | forallE t b iht ihb =>
    intro k h hb
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.abstractRange, Expr.instantiateList, iht k h.1 hb.1, ihb (k + 1) h.2 (by rw [show k + 1 + vs.length = k + vs.length + 1 by omega]; exact hb.2)]
  | letE t v b iht ihv ihb =>
    intro k h hb
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.abstractRange, Expr.instantiateList, iht k h.1.1 hb.1.1, ihv k h.1.2 hb.1.2,
      ihb (k + 1) h.2 (by rw [show k + 1 + vs.length = k + vs.length + 1 by omega]; exact hb.2)]
  | proj s i e ih =>
    intro k h hb
    simp only [Expr.hasFvar] at h
    simp only [Expr.looseBVarsBounded] at hb
    simp only [Expr.abstractRange, Expr.instantiateList, ih k h hb]

/-- A closed term without a variable stays. -/
theorem clo_self {d n : Nat} {us : List Expr} (hl : us.length = n) (hu : ∀ u ∈ us, u.looseBVarsBounded 0 = true) {e : Expr} (hf : e.hasFvar = false)
    (hb : e.looseBVarsBounded 0 = true) : clo d n us e = e := by
  have := clo_inst (vs := []) (d := d) hl hu (fun _ h => absurd h (List.not_mem_nil)) e 0 hf (by simpa using hb)
  rw [Expr.instantiateList_nil, List.map_nil, Expr.instantiateList_nil] at this
  exact this

theorem clo_mkAppN {d n : Nat} {us : List Expr} : ∀ (as : List Expr) (f : Expr), clo d n us (Expr.mkAppN f as) = Expr.mkAppN (clo d n us f) (as.map (clo d n us)) := by
  intro as
  induction as with
  | nil => intro f; rfl
  | cons a as ih =>
    intro f
    show clo d n us (Expr.mkAppN (.app f a) as) = _
    rw [ih]
    simp only [clo, Expr.abstractRange, Expr.instantiateList, List.map_cons, Expr.mkAppN]

/-! ## Lambdas in front -/

/-- **`n` lambdas take `n` arguments.** -/
theorem Up.lams (b : Expr) : ∀ (ts ys V : List Expr), ys.length = ts.length →
    Up mode eager env c d (b.instantiateList (ys.reverse ++ V)) (Expr.mkAppN ((lamsOf ts b).instantiateList V) ys) := by
  intro ts
  induction ts with
  | nil => intro ys V h; obtain rfl := List.length_eq_zero_iff.mp h; exact .refl _
  | cons t ts ih =>
    intro ys V h
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have h1 := ih ys (y :: V) (by simpa using h)
      rw [show (y :: ys).reverse ++ V = ys.reverse ++ (y :: V) by simp]
      exact h1.trans ((Up.lam t (lamsOf ts b) y V).mkAppN ys)

/-- The same for closed lambdas. -/
theorem Up.lams0 (b : Expr) {ts ys : List Expr} (h : ys.length = ts.length) (zs : List Expr) :
    Up mode eager env c d (Expr.mkAppN (b.instantiateList ys.reverse) zs) (Expr.mkAppN (lamsOf ts b) (ys ++ zs)) := by
  have := Up.lams (mode := mode) (eager := eager) (env := env) (c := c) (d := d) b ts ys [] h
  rw [List.append_nil, Expr.instantiateList_nil] at this
  rw [mkAppN_append]
  exact this.mkAppN zs

theorem Up.symm {X' X : Expr} (h : Up mode eager env c d X' X) : Up mode eager env c d X X' := fun v => (h v).symm

/-! ## The steps that make the head form -/

/-- No number's operation bears the name. -/
def PlainName (K : Name) : Prop := K ≠ natSuccName ∧ K ≠ byteArraySizeName ∧ K ∉ natBinNames

/-- **One step**: `C`, the head with its arguments `as`, holds no variable; it is a definition's application and no number's operation; what `whnfCore` answers for
its value on `as` takes the arguments `rs` behind it. -/
structure HotStep (eager : Bool) (env : Env) (D : Nat) (E E' : Expr) : Prop where
  ex : ∃ (K : Name) (us : List Level) (as rs : List Expr) (cv : ConstantVal) (value : Expr) (hint : ReducibilityHint) (ts : List Expr) (b : Expr),
    E = Expr.mkAppN (Expr.mkAppN (.const K us) as) rs ∧ (∀ a ∈ as, a.hasFvar = false ∧ a.looseBVarsBounded 0 = true) ∧
    (∀ r ∈ rs, r.looseBVarsBounded 0 = true) ∧ env.find? K = some (.defnInfo cv value hint) ∧ us.length = cv.levelParams.length ∧ PlainName K ∧
    whnfCore .verified eager env D (Expr.mkAppN (value.instantiateLevelParams cv.levelParams us) as) false = .ok (lamsOf ts b) ∧ ts.length ≤ rs.length ∧
    b.hasFvar = false ∧ b.looseBVarsBounded ts.length = true ∧
    E' = Expr.mkAppN (b.instantiateList (rs.take ts.length).reverse) (rs.drop ts.length)

/-- Steps, counted. -/
inductive HotRun (eager : Bool) (env : Env) (D : Nat) (E₀ : Expr) : Nat → Expr → Prop
  | nil : HotRun eager env D E₀ 0 E₀
  | cons {j : Nat} {E E' : Expr} : HotRun eager env D E₀ j E → HotStep eager env D E E' → HotRun eager env D E₀ (j + 1) E'

/-- **A step under any closed terms in the variables' places** is a round of the loop, whatever stands behind. -/
theorem HotStep.lup {eager : Bool} {env : Env} (henv : EnvWF env) {D : Nat} {E E' : Expr} (h : HotStep eager env D E E') {dv n : Nat} {us : List Expr}
    (hl : us.length = n) (hu : ∀ u ∈ us, u.looseBVarsBounded 0 = true) (d : Nat) (zs : List Expr) :
    LUp .verified eager env d 1 (Expr.mkAppN (clo dv n us E') zs) (Expr.mkAppN (clo dv n us E) zs) := by
  obtain ⟨K, lv, as, rs, cv, value, hint, ts, b, rfl, has, hrs, hf, hlv, ⟨n1, n2, n3⟩, hW, hm, hb1, hb2, rfl⟩ := h.ex
  have hval : ∀ d, (value.instantiateLevelParams cv.levelParams lv).WScoped d := value_ws henv hf lv
  have hpw : ∀ d, (Expr.mkAppN (value.instantiateLevelParams cv.levelParams lv) as).WScoped d := fun d =>
    Expr.WScoped.mkAppN (hval d) fun a ha => Expr.WScoped.of_not_hasFvar (has a ha).1
  have hW' : whnfCore .verified eager env d (Expr.mkAppN (value.instantiateLevelParams cv.levelParams lv) as) false = .ok (lamsOf ts b) := by
    rw [← hW]; exact whnfCore_depth_inv henv (hpw d).to_wscopedB (hpw D).to_wscopedB
  have e1 : as.map (clo dv n us) = as := by
    conv => rhs; rw [← List.map_id as]
    exact List.map_congr_left fun a ha => clo_self hl hu (has a ha).1 (has a ha).2
  have e0 : clo dv n us (.const K lv) = .const K lv := by simp only [clo, Expr.abstractRange, Expr.instantiateList]
  simp only [clo_mkAppN, e0, e1]
  have e2 : clo dv n us (b.instantiateList (rs.take ts.length).reverse) = b.instantiateList ((rs.map (clo dv n us)).take ts.length).reverse := by
    have := clo_inst (d := dv) (vs := (rs.take ts.length).reverse) hl hu (fun v hv => hrs v (List.mem_of_mem_take (List.mem_reverse.mp hv))) b 0 hb1
      (by simp only [List.length_reverse, List.length_take, Nat.zero_add, Nat.min_eq_left hm]; exact hb2)
    rw [List.map_reverse, List.map_take] at this
    exact this
  rw [e2, List.map_drop]
  have hm' : ((rs.map (clo dv n us)).take ts.length).length = ts.length := by rw [List.length_take, List.length_map]; exact Nat.min_eq_left hm
  generalize rs.map (clo dv n us) = rs' at hm' ⊢
  have hd := LUp.delta (mode := .verified) (eager := eager) (d := d) (X := Expr.mkAppN (.const K lv) (as ++ (rs' ++ zs)))
    (whnfCore_const _ (not_rec hf (by intros; intro h; cases h))) (reduceNat_args (fun _ => ⟨n1, n2⟩) (fun _ => n3)) (unfold_const hf hlv)
  have h2 := (Up.lams0 (mode := .verified) (eager := eager) (env := env) (c := false) (d := d) b hm' (rs'.drop ts.length ++ zs)).trans
    (by rw [← List.append_assoc, List.take_append_drop]; exact (Up.of_ok hW').mkAppN (rs' ++ zs))
  rw [← mkAppN_append] at h2
  rw [← mkAppN_append, ← mkAppN_append, ← mkAppN_append]
  have h3 := h2.loop.trans hd
  rwa [Nat.zero_add] at h3

theorem HotRun.lup {eager : Bool} {env : Env} (henv : EnvWF env) {D : Nat} {E₀ E : Expr} {j : Nat} (h : HotRun eager env D E₀ j E) {dv n : Nat} {us : List Expr}
    (hl : us.length = n) (hu : ∀ u ∈ us, u.looseBVarsBounded 0 = true) (d : Nat) (zs : List Expr) :
    LUp .verified eager env d j (Expr.mkAppN (clo dv n us E) zs) (Expr.mkAppN (clo dv n us E₀) zs) := by
  induction h with
  | nil => exact .refl _
  | cons _ hs ih => rw [Nat.add_comm]; exact (hs.lup henv hl hu d zs).trans ih

/-- The variables themselves become the terms. -/
theorem clo_vars {dv n : Nat} {us xs : List Expr} (hl : us.length = n) (hu : ∀ u ∈ us, u.looseBVarsBounded 0 = true) (hx : xs.length = n)
    (hv : ∀ m (hm : m < xs.length), ∃ ty, xs[m] = Expr.fvar (dv + m) ty) : xs.reverse.map (clo dv n us) = us := by
  refine List.ext_getElem (by simp only [List.length_map, List.length_reverse, hx, hl]) fun m h1 h2 => ?_
  have hm : m < xs.length := by simpa using h1
  obtain ⟨ty, e⟩ := hv (xs.length - 1 - m) (by omega)
  rw [List.getElem_map, List.getElem_reverse, e]
  have e1 : 0 + (dv + n - 1 - (dv + (xs.length - 1 - m))) = m := by omega
  simp only [clo, Expr.abstractRange]
  rw [ite_eq_left (by omega), e1, Expr.instantiateList, ite_eq_right (Nat.not_lt_zero _), dite_eq_left (show m - 0 < us.length by omega)]
  exact Expr.instantiateList_eq_self (hu _ (List.getElem_mem _))

/-- **THE LAW OF THE HEAD FORM.** `R = fun x1 .. xn => B` is `whnfCore`'s answer for the closed `P`; `E` comes from `B`, opened at the variables `xs`, by `j` steps;
`Q = fun x1 .. xn => E`, closed again. On `n` arguments or more the loop of `whnf` answers on `Q ys` what it answers on `P ys`, `j` rounds later. -/
theorem hot_law {eager : Bool} {env : Env} (henv : EnvWF env) {D D' dv n j : Nat} {P B E : Expr} {ts ts' xs : List Expr} (hP : ∀ d, P.WScoped d)
    (hR : whnfCore .verified eager env D P false = .ok (lamsOf ts B)) (hn : ts.length = n) (hn' : ts'.length = n) (hB : B.hasFvar = false)
    (hBb : B.looseBVarsBounded n = true) (hx : xs.length = n) (hv : ∀ m (hm : m < xs.length), ∃ ty, xs[m] = Expr.fvar (dv + m) ty)
    (hrun : HotRun eager env D' (B.instantiateList xs.reverse) j E) (d : Nat) (ys : List Expr) (hy : n ≤ ys.length)
    (hyb : ∀ y ∈ ys, y.looseBVarsBounded 0 = true) :
    LUp .verified eager env d j (Expr.mkAppN (lamsOf ts' (E.abstractRange dv n)) ys) (Expr.mkAppN P ys) := by
  have hl1 : (ys.take n).length = n := by rw [List.length_take]; exact Nat.min_eq_left hy
  have hl : (ys.take n).reverse.length = n := by rw [List.length_reverse]; exact hl1
  have hu : ∀ u ∈ (ys.take n).reverse, u.looseBVarsBounded 0 = true := fun u h => hyb u (List.mem_of_mem_take (List.mem_reverse.mp h))
  have hR' : whnfCore .verified eager env d P false = .ok (lamsOf ts B) := by
    rw [← hR]; exact whnfCore_depth_inv henv (hP d).to_wscopedB (hP D).to_wscopedB
  have h1 := Up.lams0 (mode := .verified) (eager := eager) (env := env) (c := false) (d := d) (E.abstractRange dv n) (hl1.trans hn'.symm) (ys.drop n)
  have h2 := Up.lams0 (mode := .verified) (eager := eager) (env := env) (c := false) (d := d) B (hl1.trans hn.symm) (ys.drop n)
  rw [List.take_append_drop] at h1 h2
  have h3 := hrun.lup henv (dv := dv) hl hu d (ys.drop n)
  have hBx : clo dv n (ys.take n).reverse (B.instantiateList xs.reverse) = B.instantiateList (ys.take n).reverse := by
    have := clo_inst (d := dv) (vs := xs.reverse) hl hu (fun v h => by
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp h)
      obtain ⟨ty, e⟩ := hv m hm
      rw [e]; rfl) B 0 hB (by rw [List.length_reverse, hx, Nat.zero_add]; exact hBb)
    rw [clo_vars hl hu hx hv] at this
    exact this
  rw [hBx] at h3
  have h4 := h1.symm.loop.trans (h3.trans (h2.trans ((Up.of_ok hR').mkAppN ys)).loop)
  rwa [Nat.zero_add, Nat.add_zero] at h4

/-! ## What is kept -/

theorem headForm_of {eager : Bool} {env : Env} (henv : EnvWF env) {D D' dv n j : Nat} {P B E : Expr} {ts ts' xs : List Expr} (hP : ∀ d, P.WScoped d)
    (hR : whnfCore .verified eager env D P false = .ok (lamsOf ts B)) (hn : ts.length = n) (hn' : ts'.length = n) (hB : B.hasFvar = false)
    (hBb : B.looseBVarsBounded n = true) (hx : xs.length = n) (hv : ∀ m (hm : m < xs.length), ∃ ty, xs[m] = Expr.fvar (dv + m) ty) (h1 : 1 ≤ n)
    (hj : j ≤ hotRounds) (hrun : HotRun eager env D' (B.instantiateList xs.reverse) j E) : HeadForm eager env P (lamsOf ts' (E.abstractRange dv n)) :=
  ⟨ts', _, j, rfl, fun h => by rw [h] at hn'; simp at hn'; omega, hj, fun d ys hy hyb =>
    hot_law henv hP hR hn hn' hB hBb hx hv hrun d ys (hn' ▸ hy) hyb⟩

/-- **The form's binders are among those that stand in front**: who counts all of them against the waiting arguments has counted enough. -/
theorem HeadForm.lup {eager : Bool} {env : Env} {P Q : Expr} (h : HeadForm eager env P Q) {ts : List Expr} {b : Expr} (hQ : Q = lamsOf ts b)
    (hb : ∀ t b', b ≠ .lam t b') (d : Nat) (ys : List Expr) (hy : ts.length ≤ ys.length) (hyb : ∀ y ∈ ys, y.looseBVarsBounded 0 = true) :
    ∃ j, j ≤ hotRounds ∧ LUp .verified eager env d j (Expr.mkAppN Q ys) (Expr.mkAppN P ys) := by
  obtain ⟨ts', b', j, e, -, hj, hl⟩ := h
  refine ⟨j, hj, hl d ys (Nat.le_trans ?_ hy) hyb⟩
  rw [hQ] at e
  clear hl hQ hy
  induction ts' generalizing ts with
  | nil => exact Nat.zero_le _
  | cons t' ts' ih =>
    cases ts with
    | nil => exact absurd e (hb _ _)
    | cons t ts =>
      have e' : lamsOf ts b = lamsOf ts' b' := by
        have : Expr.lam t (lamsOf ts b) = Expr.lam t' (lamsOf ts' b') := e
        exact (Expr.lam.inj this).2
      exact Nat.succ_le_succ (ih e')

/-- **THE CHAIN**: the form `fun a => H t` on one argument `y`, `H` without a variable of its own, is `H` on `t` with `y` put in; so the form of `H` goes on. -/
theorem HeadForm.next {eager : Bool} {env : Env} {H t ty Q : Expr} (hH : H.looseBVarsBounded 0 = true)
    (hQ : HeadForm eager env H Q) {ts : List Expr} {b : Expr} (hQt : Q = lamsOf ts b) (hb : ∀ t b', b ≠ .lam t b') (h1 : ts.length ≤ 1) (d : Nat) {y : Expr}
    (ht : (t.instantiateList [y]).looseBVarsBounded 0 = true) :
    ∃ j, j ≤ hotRounds ∧ LUp .verified eager env d j (.app Q (t.instantiateList [y])) (.app (.lam ty (.app H t)) y) := by
  obtain ⟨j, g, l⟩ := hQ.lup hQt hb d [t.instantiateList [y]] h1 (by simpa using ht)
  have hm : Up .verified eager env false d (.app H (t.instantiateList [y])) (.app (.lam ty (.app H t)) y) := by
    have := Up.lam (mode := .verified) (eager := eager) (env := env) (c := false) (d := d) ty (.app H t) y []
    rw [Expr.instantiateList_nil] at this
    rwa [show (Expr.app H t).instantiateList [y] = .app H (t.instantiateList [y]) by
      rw [Expr.instantiateList, Expr.instantiateList_eq_self hH]] at this
  exact ⟨j + 0, g, l.trans hm.loop⟩

end ConLecheX86.Link.Head
