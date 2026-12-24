module

public import ConLecheX86.F2.Models.Head.HotLaw
import ConLecheX86.M2.Ext
import ConLecheX86.M2.MaskExt
import ConLeche.Verify.EnvExt.Reads
import ConLeche.Verify.InstLevels

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Link.Kept

/-! ## The constants of what is kept -/

theorem res_lamsOf {P : Env} {b : Expr} : ∀ {ts : List Expr}, ResT P (lamsOf ts b) ↔ (∀ t ∈ ts, ResT P t) ∧ ResT P b
  | [] => ⟨fun h => ⟨fun _ h => absurd h List.not_mem_nil, h⟩, fun h => h.2⟩
  | t :: ts => by
    have e : ResT P (lamsOf (t :: ts) b) ↔ ResT P t ∧ ResT P (lamsOf ts b) := by
      show resolves P (.lam t (lamsOf ts b)) = true ↔ _
      simp only [resolves, Bool.and_eq_true]
    rw [e, res_lamsOf (ts := ts)]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

theorem res_args {P : Env} : ∀ {as : List Expr} {f : Expr}, ResT P (Expr.mkAppN f as) ↔ ResT P f ∧ ∀ a ∈ as, ResT P a
  | [], f => ⟨fun h => ⟨h, fun _ h => absurd h List.not_mem_nil⟩, fun h => h.1⟩
  | a :: as, f => by
    show ResT P (Expr.mkAppN (.app f a) as) ↔ _
    rw [res_args (as := as)]
    have e : ResT P (.app f a) ↔ ResT P f ∧ ResT P a := by simp only [ResT, resolves, Bool.and_eq_true]
    rw [e]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

theorem res_instList {P : Env} {vs : List Expr} (hv : ∀ v ∈ vs, ResT P v) {b : Expr} (k : Nat) (hb : ResT P b) : ResT P (b.instantiateList vs k) :=
  ExtT.res_instantiateList hv k hb

/-! ## A later environment -/

variable {P P' : Env} {eager : Bool}

/-- `whnfCore` answers over a later environment what it answered, and its answer resolves. -/
theorem whnfCore_later (hx : EnvExtT P P') {d : Nat} {e v : Expr} (he : ResT P e) :
    (whnfCore .verified eager P' d e false = .ok v ↔ whnfCore .verified eager P d e false = .ok v) ∧ (whnfCore .verified eager P d e false = .ok v → ResT P v) := by
  have K := (knot_extT .verified hx eager).whnfCore false d he
  have h1 : whnfCore .verified eager P' d e false = whnfCore .verified eager P d e false := by simpa [pureFns] using K.1
  exact ⟨by rw [h1], fun h => K.2 v h⟩

/-- **A step over a later environment**, in both directions. -/
theorem HotStep.later (hx : EnvExtT P P') {D : Nat} {E E' : Expr} (hE : ResT P E) :
    (HotStep eager P D E E' ↔ HotStep eager P' D E E') ∧ (HotStep eager P D E E' → ResT P E') := by
  have parts : ∀ {K : Name} {us : List Level} {as rs : List Expr}, E = Expr.mkAppN (Expr.mkAppN (.const K us) as) rs →
      (P.find? K).isSome = true ∧ (∀ a ∈ as, ResT P a) ∧ ∀ r ∈ rs, ResT P r := fun e => by
    rw [e, res_args, res_args] at hE
    exact ⟨res_const hE.1.1, hE.1.2, hE.2⟩
  refine ⟨⟨fun ⟨h⟩ => ?_, fun ⟨h⟩ => ?_⟩, fun ⟨h⟩ => ?_⟩
  · obtain ⟨K, us, as, rs, cv, value, hint, ts, b, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    obtain ⟨-, r2, -⟩ := parts h1
    exact ⟨K, us, as, rs, cv, value, hint, ts, b, h1, h2, h3, hx.find K _ h4, h5, h6, (whnfCore_later hx (res_args.mpr ⟨res_value hx h4 us, r2⟩)).1.mpr h7, h8⟩
  · obtain ⟨K, us, as, rs, cv, value, hint, ts, b, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    obtain ⟨r1, r2, -⟩ := parts h1
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp r1
    have h4' : P.find? K = some (.defnInfo cv value hint) := by rw [hci, ← h4]; exact (hx.find K _ hci).symm
    exact ⟨K, us, as, rs, cv, value, hint, ts, b, h1, h2, h3, h4', h5, h6, (whnfCore_later hx (res_args.mpr ⟨res_value hx h4' us, r2⟩)).1.mp h7, h8⟩
  · obtain ⟨K, us, as, rs, cv, value, hint, ts, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, rfl⟩ := h
    obtain ⟨-, r2, r3⟩ := parts h1
    have hb := (res_lamsOf.mp ((whnfCore_later hx (res_args.mpr ⟨res_value hx h4 us, r2⟩)).2 h7)).2
    exact res_args.mpr ⟨res_instList (fun v hv => r3 v (List.mem_of_mem_take (List.mem_reverse.mp hv))) 0 hb, fun a ha => r3 a (List.mem_of_mem_drop ha)⟩

/-- **Steps over a later environment**, in both directions. -/
theorem HotRun.later (hx : EnvExtT P P') {D : Nat} {E₀ : Expr} (hE : ResT P E₀) : ∀ {j : Nat} {E : Expr},
    (HotRun eager P D E₀ j E ↔ HotRun eager P' D E₀ j E) ∧ (HotRun eager P D E₀ j E → ResT P E) := by
  have h1 : ∀ {j : Nat} {E : Expr}, HotRun eager P D E₀ j E → HotRun eager P' D E₀ j E ∧ ResT P E := fun h => by
    induction h with
    | nil => exact ⟨.nil, hE⟩
    | cons _ hs ih => exact ⟨.cons ih.1 ((HotStep.later hx ih.2).1.mp hs), (HotStep.later hx ih.2).2 hs⟩
  have h2 : ∀ {j : Nat} {E : Expr}, HotRun eager P' D E₀ j E → HotRun eager P D E₀ j E := fun h => by
    induction h with
    | nil => exact .nil
    | cons _ hs ih => exact .cons ih ((HotStep.later hx (h1 ih).2).1.mpr hs)
  exact fun {_ _} => ⟨⟨fun h => (h1 h).1, h2⟩, fun h => (h1 h).2⟩

/-- **THE HEAD FORM MADE IN ONE ENVIRONMENT OVER THE PREFIX IS ONE IN ALL OF THEM.** -/
theorem headKept_of {env : Env} (hx : EnvExtT P env) {D D' dv n j : Nat} {PE B E : Expr} {ts ts' xs : List Expr} (hr : ResT P PE) (hP : PE.hasFvar = false)
    (hR : whnfCore .verified eager env D PE false = .ok (lamsOf ts B)) (hn : ts.length = n) (hn' : ts'.length = n) (hB : B.hasFvar = false)
    (hBb : B.looseBVarsBounded n = true) (hxl : xs.length = n) (hv : ∀ m (hm : m < xs.length), ∃ ty, xs[m] = Expr.fvar (dv + m) ty) (hxr : ∀ x ∈ xs, ResT P x)
    (h1 : 1 ≤ n) (hj : j ≤ hotRounds) (hrun : HotRun eager env D' (B.instantiateList xs.reverse) j E) :
    HeadKept P eager PE (lamsOf ts' (E.abstractRange dv n)) := by
  intro env' hw' hx'
  have hR₀ := (whnfCore_later hx hr).1.mp hR
  have hB₀ := (res_lamsOf.mp ((whnfCore_later hx hr).2 hR₀)).2
  have hE₀ : ResT P (B.instantiateList xs.reverse) := res_instList (fun v hv => hxr v (List.mem_reverse.mp hv)) 0 hB₀
  exact headForm_of hw' (fun _ => Expr.WScoped.of_not_hasFvar hP) ((whnfCore_later hx' hr).1.mpr hR₀) hn hn' hB hBb hxl hv h1 hj
    ((HotRun.later hx' hE₀).1.mp ((HotRun.later hx hE₀).1.mpr hrun))

/-- The answer itself, where no step is made. -/
theorem headKept_ans {env : Env} (hx : EnvExtT P env) {D : Nat} {PE t b : Expr} (hr : ResT P PE) (hP : PE.hasFvar = false)
    (hR : whnfCore .verified eager env D PE false = .ok (.lam t b)) : HeadKept P eager PE (.lam t b) := by
  intro env' hw' hx'
  have hR' := (whnfCore_later hx' hr).1.mpr ((whnfCore_later hx hr).1.mp hR)
  refine ⟨[t], b, 0, rfl, fun h => (nomatch h), Nat.zero_le _, fun d ys _ _ => ?_⟩
  have h : whnfCore .verified eager env' d PE false = whnfCore .verified eager env' D PE false := whnfCore_depth_inv hw' (Expr.WScoped.of_not_hasFvar (d := d) hP).to_wscopedB (Expr.WScoped.of_not_hasFvar (d := D) hP).to_wscopedB
  exact ((Up.of_ok (c := false) (h.trans hR')).mkAppN ys).loop

end ConLecheX86.Link.Head
