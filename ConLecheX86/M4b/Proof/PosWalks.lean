-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M4b.Proof.Run
public import ConLeche.Verify.Inductives.NestScope
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Compat

@[expose] public section

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}

section Base

def exprTag' : Expr → Ind.ETag
  | .bvar _ => .bvar
  | .fvar _ _ => .fvar
  | .sort _ => .sort
  | .const _ _ => .const
  | .app _ _ => .app
  | .lam _ _ => .lam
  | .forallE _ _ => .forallE
  | .letE _ _ _ => .letE
  | .lit _ => .lit
  | .proj _ _ _ => .proj

theorem getStore_run'_pw {s s' : σ} {st : Store}
    (h : (Ind.getStore : AM σ Store) s = .ok (st, s')) : st = IndCtx.store s ∧ s' = s := by
  have he : ((IndCtx.store s, s) : Store × σ) = (st, s') := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem view_run' {s s' : σ} {h : Handle} {v : NodeE}
    (hrun : (Ind.view h : AM σ NodeE) s = .ok (v, s')) :
    s' = s ∧ (IndCtx.store s).viewE? h = some v := by
  unfold Ind.view at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run'_pw hg
  subst s₁
  cases hw : (IndCtx.store s).viewE? h with
  | none => rw [hw] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hw] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

theorem failDanglingE_ok'_pw {α : Type} {r : α} {s s' : σ}
    (h : (Ind.failDanglingE : AM σ α) s = .ok (r, s')) : False :=
  AM.fail_ok h

theorem viewConst_run' {s s' : σ} {h : Handle} {v : NodeE} {r : Option (Handle × Handle)}
    (hv : (IndCtx.store s).viewE? h = some v)
    (hrun : (Ind.viewConst h : AM σ (Option (Handle × Handle))) s = .ok (r, s')) :
    s' = s ∧ r = (match v with | .const n us => some (n, us) | _ => none) := by
  unfold Ind.viewConst at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run'_pw hg
  subst s₁
  rw [hv] at hrun
  cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun) <;> exact ⟨rfl, rfl⟩

theorem viewApp_run' {s s' : σ} {h : Handle} {v : NodeE} {r : Option (Handle × Handle)}
    (hv : (IndCtx.store s).viewE? h = some v)
    (hrun : (Ind.viewApp h : AM σ (Option (Handle × Handle))) s = .ok (r, s')) :
    s' = s ∧ r = (match v with | .app f a => some (f, a) | _ => none) := by
  unfold Ind.viewApp at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run'_pw hg
  subst s₁
  rw [hv] at hrun
  cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun) <;> exact ⟨rfl, rfl⟩

theorem viewFVarIdx_run' {s s' : σ} {h : Handle} {v : NodeE} {r : Option Nat}
    (hv : (IndCtx.store s).viewE? h = some v)
    (hrun : (Ind.viewFVarIdx h : AM σ (Option Nat)) s = .ok (r, s')) :
    s' = s ∧ r = (match v with | .fvar i _ => some i | _ => none) := by
  unfold Ind.viewFVarIdx at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run'_pw hg
  subst s₁
  rw [hv] at hrun
  cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun) <;> exact ⟨rfl, rfl⟩

theorem viewBind_run'_pw {s s' : σ} {h : Handle} {v : NodeE} {r : Option (Handle × Handle)}
    (hv : (IndCtx.store s).viewE? h = some v)
    (hrun : (Ind.viewBind h : AM σ (Option (Handle × Handle))) s = .ok (r, s')) :
    s' = s ∧ r = (match v with
      | .lam t b => some (t, b)
      | .forallE t b => some (t, b)
      | _ => none) := by
  unfold Ind.viewBind at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run'_pw hg
  subst s₁
  rw [hv] at hrun
  cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun) <;> exact ⟨rfl, rfl⟩

/-! ### The decode, inverted at a node -/

theorem denote_bvar_inv' {st : Store} (hwf : st.WF) {h : Handle} {i : Nat} {e : Expr}
    (hw : st.viewE? h = some (.bvar i)) (he : st.decodeE h = some e) : e = .bvar i := by
  rw [decodeE_of_view hwf hw] at he; exact (Option.some.inj he).symm

theorem denote_fvar_inv' {st : Store} (hwf : st.WF) {h : Handle} {k : Nat} {ty : Handle}
    {e : Expr} (hw : st.viewE? h = some (.fvar k ty)) (he : st.decodeE h = some e) :
    ∃ t, e = .fvar (Store.numIn st.ctx h k) t ∧ st.decodeE ty = some t := by
  rw [decodeE_of_view hwf hw] at he
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨t, ht, rfl⟩ := he; exact ⟨t, rfl, ht⟩

/-- With nothing open the number that stands in the node lies in a range that ends at most at `2 ^ 29`
exactly where the variable's does. -/
theorem numIn_range {ctx : List Handle} (hctx : ctx = []) {h k lo hi : Nat} (hh : hi ≤ 2 ^ 29) :
    (decide (lo ≤ k) && decide (k < hi)) =
      (decide (lo ≤ Store.numIn ctx h k) && decide (Store.numIn ctx h k < hi)) := by
  subst hctx
  by_cases hk : k < 2 ^ 29
  · rw [Store.numIn_nil hk]
  · have := numIn_nil_ge (h := h) (Nat.le_of_not_lt hk)
    rw [decide_eq_false (p := k < hi) (by omega), decide_eq_false (p := Store.numIn [] h k < hi) (by omega),
      Bool.and_false, Bool.and_false]

theorem denote_sort_inv' {st : Store} (hwf : st.WF) {h : Handle} {u : Handle} {e : Expr}
    (hw : st.viewE? h = some (.sort u)) (he : st.decodeE h = some e) :
    ∃ l, e = .sort l ∧ st.decodeL u = some l := by
  rw [decodeE_of_view hwf hw] at he
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨l, hl, rfl⟩ := he; exact ⟨l, rfl, hl⟩

theorem denote_const_inv' {st : Store} (hwf : st.WF) {h : Handle} {n us : Handle} {e : Expr}
    (hw : st.viewE? h = some (.const n us)) (he : st.decodeE h = some e) :
    ∃ nm ls, e = .const nm ls ∧ st.decodeN n = some nm ∧ st.decodeLs us = some ls := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt2_eq_some] at he
  obtain ⟨nm, ls, hn, hl, rfl⟩ := he; exact ⟨nm, ls, rfl, hn, hl⟩

/-- con-ron `denote_lit_inv`, at a natural-number literal node. -/
theorem denote_natLit_inv' {st : Store} (hwf : st.WF) {h : Handle} {v : Nat} {e : Expr}
    (hw : st.viewE? h = some (.natLit v)) (he : st.decodeE h = some e) :
    e = .lit (.natVal v) := by
  rw [decodeE_of_view hwf hw] at he; exact (Option.some.inj he).symm

/-- con-ron `denote_lit_inv`, at a node over bytes (a string or a byte array literal). -/
theorem denote_strLit_inv' {st : Store} (hwf : st.WF) {h : Handle} {x : Handle} {e : Expr}
    (hw : st.viewE? h = some (.strLit x)) (he : st.decodeE h = some e) :
    ∃ l, e = .lit l ∧ IsBytesLit x l := by
  obtain ⟨l, hl, rfl⟩ := decodeE_bytesLit hw he
  exact ⟨l, rfl, hl⟩

theorem denote_app_inv' {st : Store} (hwf : st.WF) {h f a : Handle} {e : Expr}
    (hw : st.viewE? h = some (.app f a)) (he : st.decodeE h = some e) :
    ∃ ef ea, e = .app ef ea ∧ st.decodeE f = some ef ∧ st.decodeE a = some ea := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt2_eq_some] at he
  obtain ⟨x, y, hx, hy, rfl⟩ := he; exact ⟨x, y, rfl, hx, hy⟩

theorem denote_lam_inv' {st : Store} (hwf : st.WF) {h ty b : Handle} {e : Expr}
    (hw : st.viewE? h = some (.lam ty b)) (he : st.decodeE h = some e) :
    ∃ et eb, e = .lam et eb ∧ st.decodeE ty = some et ∧ st.decodeE b = some eb := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt2_eq_some] at he
  obtain ⟨x, y, hx, hy, rfl⟩ := he; exact ⟨x, y, rfl, hx, hy⟩

theorem denote_forallE_inv'_pw {st : Store} (hwf : st.WF) {h ty b : Handle} {e : Expr}
    (hw : st.viewE? h = some (.forallE ty b)) (he : st.decodeE h = some e) :
    ∃ et eb, e = .forallE et eb ∧ st.decodeE ty = some et ∧ st.decodeE b = some eb := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt2_eq_some] at he
  obtain ⟨x, y, hx, hy, rfl⟩ := he; exact ⟨x, y, rfl, hx, hy⟩

theorem denote_letE_inv' {st : Store} (hwf : st.WF) {h ty w b : Handle} {e : Expr}
    (hw : st.viewE? h = some (.letE ty w b)) (he : st.decodeE h = some e) :
    ∃ et ew eb, e = .letE et ew eb ∧ st.decodeE ty = some et ∧
      st.decodeE w = some ew ∧ st.decodeE b = some eb := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt3_eq_some] at he
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := he; exact ⟨x, y, z, rfl, hx, hy, hz⟩

theorem denote_proj_inv' {st : Store} (hwf : st.WF) {h : Handle} {n : Handle} {i : Nat}
    {sub : Handle} {e : Expr} (hw : st.viewE? h = some (.proj n i sub))
    (he : st.decodeE h = some e) :
    ∃ nm es, e = .proj nm i es ∧ st.decodeN n = some nm ∧ st.decodeE sub = some es := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt2_eq_some] at he
  obtain ⟨x, y, hx, hy, rfl⟩ := he; exact ⟨x, y, rfl, hx, hy⟩

theorem viewE_of_decode' {st : Store} {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    ∃ v, st.viewE? h = some v := by
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE.eq_def, hv] at hd; exact nomatch hd
  | some v => exact ⟨v, rfl⟩

theorem tagOf_run'_pw {s s' : σ} {h : Handle} {e : Expr} {t : Ind.ETag}
    (hwf : (IndCtx.store s).WF) (hd : (IndCtx.store s).decodeE h = some e)
    (hrun : (Ind.tagOf h : AM σ Ind.ETag) s = .ok (t, s')) : s' = s ∧ t = exprTag' e := by
  obtain ⟨v, hv⟩ := viewE_of_decode' hd
  unfold Ind.tagOf at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run'_pw hg
  subst s₁
  rw [hv] at hrun
  cases v
  case bvar i =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; rw [denote_bvar_inv' hwf hv hd]; exact ⟨rfl, rfl⟩
  case fvar k ty =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, rfl, _⟩ := denote_fvar_inv' hwf hv hd; exact ⟨rfl, rfl⟩
  case sort u =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, rfl, _⟩ := denote_sort_inv' hwf hv hd; exact ⟨rfl, rfl⟩
  case const n us =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, rfl, _, _⟩ := denote_const_inv' hwf hv hd; exact ⟨rfl, rfl⟩
  case app f a =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, rfl, _, _⟩ := denote_app_inv' hwf hv hd; exact ⟨rfl, rfl⟩
  case lam ty b =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, rfl, _, _⟩ := denote_lam_inv' hwf hv hd; exact ⟨rfl, rfl⟩
  case forallE ty b =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, rfl, _, _⟩ := denote_forallE_inv'_pw hwf hv hd; exact ⟨rfl, rfl⟩
  case letE ty w b =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, _, rfl, _, _, _⟩ := denote_letE_inv' hwf hv hd; exact ⟨rfl, rfl⟩
  case natLit k =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; rw [denote_natLit_inv' hwf hv hd]; exact ⟨rfl, rfl⟩
  case strLit x =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, rfl, _⟩ := denote_strLit_inv' hwf hv hd; exact ⟨rfl, rfl⟩
  case proj n i sub =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, rfl, _, _⟩ := denote_proj_inv' hwf hv hd; exact ⟨rfl, rfl⟩

/-! ### The transports -/

/-! ### The list facts -/

theorem denoteNList_length' {st : Store} :
    ∀ (hs : List Handle) (xs : List ConLeche.Name),
      denoteNList st hs = some xs → hs.length = xs.length := by
  intro hs
  induction hs with
  | nil => intro xs h; simp only [denoteNList, Option.some.injEq] at h; subst h; rfl
  | cons a as ih =>
    intro xs h
    simp only [denoteNList] at h
    cases ha : st.decodeN a with
    | none => rw [ha] at h; simp at h
    | some y =>
      cases has : denoteNList st as with
      | none => rw [ha, has] at h; simp at h
      | some ys =>
        rw [ha, has] at h
        simp only [Option.some.injEq] at h
        subst h
        simp [ih ys has]

theorem denoteEList_length' {st : Store} :
    ∀ {hs : List Handle} {xs : List Expr}, denoteEList st hs = some xs → hs.length = xs.length := by
  intro hs
  induction hs with
  | nil => intro xs h; simp only [denoteEList, Option.some.injEq] at h; subst h; rfl
  | cons a as ih =>
    intro xs h
    simp only [denoteEList] at h
    cases ha : st.decodeE a with
    | none => rw [ha] at h; simp at h
    | some x =>
      cases has : denoteEList st as with
      | none => rw [ha, has] at h; simp at h
      | some ys =>
        rw [ha, has] at h
        obtain rfl := Option.some.inj h
        simp [ih has]

theorem denoteEList_getElem?' {st : Store} :
    ∀ {hs : List Handle} {xs : List Expr}, denoteEList st hs = some xs → ∀ (j : Nat),
      (hs[j]? = none ↔ xs[j]? = none) ∧
      ∀ h, hs[j]? = some h → ∃ x, xs[j]? = some x ∧ st.decodeE h = some x := by
  intro hs
  induction hs with
  | nil =>
    intro xs h j
    simp only [denoteEList, Option.some.injEq] at h
    subst h
    simp
  | cons a as ih =>
    intro xs h j
    simp only [denoteEList] at h
    cases ha : st.decodeE a with
    | none => rw [ha] at h; simp at h
    | some x =>
      cases has : denoteEList st as with
      | none => rw [ha, has] at h; simp at h
      | some ys =>
        rw [ha, has] at h
        obtain rfl := Option.some.inj h
        cases j with
        | zero =>
          refine ⟨by simp, ?_⟩
          intro h' hj
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          exact ⟨x, rfl, ha⟩
        | succ j =>
          simp only [List.getElem?_cons_succ]
          exact ih has j

theorem denoteNList_getElem?' {st : Store} :
    ∀ {names : List Handle} {namesP : List ConLeche.Name},
      denoteNList st names = some namesP → ∀ (j : Nat) (n : Handle),
        names[j]? = some n → ∃ nm, namesP[j]? = some nm ∧ st.decodeN n = some nm := by
  intro names
  induction names with
  | nil => intro namesP _ j n hj; simp at hj
  | cons a as ih =>
    intro namesP h j n hj
    simp only [denoteNList] at h
    cases ha : st.decodeN a with
    | none => rw [ha] at h; simp at h
    | some x =>
      cases has : denoteNList st as with
      | none => rw [ha, has] at h; simp at h
      | some xs =>
        rw [ha, has] at h
        obtain rfl := Option.some.inj h
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          exact ⟨x, rfl, ha⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at hj ⊢
          exact ih has j n hj

theorem beq_handle_eq' {st : Store} (hwf : st.WF) {c n : Handle} {nm y : ConLeche.Name}
    (hn : st.decodeN c = some nm) (hy : st.decodeN n = some y) : (c == n) = (nm == y) :=
  (beq_decodeN hwf hn hy).symm

theorem beq_lshandle_eq' {st : Store} (hwf : st.WF) {a b : Handle} {x y : List Level}
    (ha : st.decodeLs a = some x) (hb : st.decodeLs b = some y) : (a == b) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl; rw [ha] at hb; exact Option.some.inj hb
  · rintro rfl; exact decodeLs_inj hwf ha hb

theorem beq_of_denoteEList' {st : Store} (hwf : st.WF) :
    ∀ {as bs : List Handle} {xs ys : List Expr},
      denoteEList st as = some xs → denoteEList st bs = some ys → (as == bs) = (xs == ys) := by
  intro as
  induction as with
  | nil =>
    intro bs xs ys ha hb
    simp only [denoteEList, Option.some.injEq] at ha
    subst ha
    cases bs with
    | nil => simp only [denoteEList, Option.some.injEq] at hb; subst hb; rfl
    | cons b bs' =>
      simp only [denoteEList] at hb
      cases h1 : st.decodeE b <;> cases h2 : denoteEList st bs' <;> rw [h1, h2] at hb <;>
        simp at hb
      subst hb; rfl
  | cons a as ih =>
    intro bs xs ys ha hb
    simp only [denoteEList] at ha
    cases h1 : st.decodeE a with
    | none => rw [h1] at ha; simp at ha
    | some x =>
      cases h2 : denoteEList st as with
      | none => rw [h1, h2] at ha; simp at ha
      | some xs' =>
        rw [h1, h2] at ha
        obtain rfl := Option.some.inj ha
        cases bs with
        | nil => simp only [denoteEList, Option.some.injEq] at hb; subst hb; rfl
        | cons b bs' =>
          simp only [denoteEList] at hb
          cases h3 : st.decodeE b with
          | none => rw [h3] at hb; simp at hb
          | some y =>
            cases h4 : denoteEList st bs' with
            | none => rw [h3, h4] at hb; simp at hb
            | some ys' =>
              rw [h3, h4] at hb
              obtain rfl := Option.some.inj hb
              simp only [List.cons_beq_cons, beq_decodeE hwf h1 h3, ih h2 h4]

theorem contains_handle_eq' {st : Store} (hwf : st.WF) {n : Handle} {nm : ConLeche.Name}
    (hn : st.decodeN n = some nm) :
    ∀ {names : List Handle} {namesP : List ConLeche.Name},
      denoteNList st names = some namesP → names.contains n = namesP.contains nm := by
  intro names
  induction names with
  | nil =>
    intro namesP h
    simp only [denoteNList, Option.some.injEq] at h
    subst h; rfl
  | cons a as ih =>
    intro namesP h
    simp only [denoteNList] at h
    cases ha : st.decodeN a with
    | none => rw [ha] at h; simp at h
    | some x =>
      cases has : denoteNList st as with
      | none => rw [ha, has] at h; simp at h
      | some xs =>
        rw [ha, has] at h
        obtain rfl := Option.some.inj h
        simp only [List.contains_cons, beq_handle_eq' hwf hn ha, ih has]

theorem findIdx_handle_eq' {st : Store} (hwf : st.WF) {n : Handle} {nm : ConLeche.Name}
    (hn : st.decodeN n = some nm) :
    ∀ {names : List Handle} {namesP : List ConLeche.Name},
      denoteNList st names = some namesP →
      names.findIdx? (· == n) = namesP.findIdx? (· == nm) := by
  intro names
  induction names with
  | nil =>
    intro namesP h
    simp only [denoteNList, Option.some.injEq] at h
    subst h; rfl
  | cons a as ih =>
    intro namesP h
    simp only [denoteNList] at h
    cases ha : st.decodeN a with
    | none => rw [ha] at h; simp at h
    | some x =>
      cases has : denoteNList st as with
      | none => rw [ha, has] at h; simp at h
      | some xs =>
        rw [ha, has] at h
        obtain rfl := Option.some.inj h
        simp only [List.findIdx?_cons, beq_handle_eq' hwf ha hn, ih has]

theorem mapM_option_snoc' {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {x : α} {ys : List β}, (xs ++ [x]).mapM f = some ys →
      ∃ zs y, ys = zs ++ [y] ∧ xs.mapM f = some zs ∧ f x = some y := by
  intro xs
  induction xs with
  | nil =>
    intro x ys h
    simp only [List.nil_append, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.pure_def] at h
    cases hx : f x with
    | none => rw [hx] at h; simp at h
    | some y =>
      rw [hx] at h
      simp only [Option.bind_some, Option.some.injEq] at h
      subst h
      exact ⟨[], y, rfl, rfl, rfl⟩
  | cons a as ih =>
    intro x ys h
    simp only [List.cons_append, List.mapM_cons, Option.bind_eq_bind,
      Option.pure_def] at h
    cases ha : f a with
    | none => rw [ha] at h; simp at h
    | some b =>
      rw [ha] at h
      cases hr : (as ++ [x]).mapM f with
      | none => rw [hr] at h; simp at h
      | some rs =>
        rw [hr] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        obtain ⟨zs, y, rfl, hz, hy⟩ := ih hr
        refine ⟨b :: zs, y, rfl, ?_, hy⟩
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, ha, hz,
          Option.bind_some]

/-! ### The records' transports -/

theorem dKey_ext' {st st' : Store} (hx : Store.Ext st st') {k : Ind.NestKey}
    {y : ConLeche.NestKey} (h : dKey st k = some y) : dKey st' k = some y := by
  simp only [dKey] at h ⊢
  cases h1 : Store.decodeN st k.cname with
  | none => rw [h1] at h; exact nomatch h
  | some c =>
  cases h2 : Store.decodeLs st k.lvls with
  | none => rw [h1, h2] at h; exact nomatch h
  | some us =>
  cases h3 : denoteEList st k.ds with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some ds =>
  rw [h1, h2, h3] at h
  rw [decodeN_ext hx h1, decodeLs_ext hx h2, denoteEList_ext' hx _ _ h3]
  exact h

theorem mapM_option_ext' {α β : Type} {f g : α → Option β}
    (h : ∀ x y, f x = some y → g x = some y) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → xs.mapM g = some ys
  | [], ys, hm => hm
  | x :: xs, ys, hm => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hm ⊢
    cases hx : f x with
    | none => rw [hx] at hm; simp at hm
    | some y =>
      rw [hx] at hm
      cases hxs : xs.mapM f with
      | none => rw [hxs] at hm; simp at hm
      | some zs =>
        rw [hxs] at hm
        simp only [Option.bind_some] at hm
        rw [h x y hx, mapM_option_ext' h xs zs hxs]
        exact hm

theorem dHole_ext' {st st' : Store} (hx : Store.Ext st st') {k : Ind.NestHole}
    {y : ConLeche.NestHole} (h : dHole st k = some y) : dHole st' k = some y := by
  simp only [dHole, Option.map_eq_some_iff] at h ⊢
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, dKey_ext' hx hq, rfl⟩

theorem dProg_ext' {st st' : Store} (hx : Store.Ext st st') {prog : List Ind.NestHole}
    {y : List ConLeche.NestHole} (h : dProg st prog = some y) : dProg st' prog = some y := by
  simp only [dProg, Option.map_eq_some_iff] at h ⊢
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, mapM_option_ext' (fun _ _ hd => dHole_ext' hx hd) _ _ hq, rfl⟩

theorem dCtx_ext' (find? : ConLeche.Name → Option ConstantInfo) {st st' : Store}
    (hx : Store.Ext st st') {k : Ind.NestCtx} {y : ConLeche.NestCtx}
    (h : dCtx st find? k = some y) : dCtx st' find? k = some y := by
  simp only [dCtx] at h ⊢
  cases h1 : denoteNList st k.names with
  | none => rw [h1] at h; exact nomatch h
  | some a =>
  cases h2 : denoteNList st k.lps with
  | none => rw [h1, h2] at h; exact nomatch h
  | some b =>
  cases h3 : denoteEList st k.params with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some c =>
  cases h4 : Store.decodeL st k.sort with
  | none => rw [h1, h2, h3, h4] at h; exact nomatch h
  | some s =>
  cases h6 : k.formers.mapM (Store.decCV st) with
  | none => rw [h1, h2, h3, h4, h6] at h; exact nomatch h
  | some f =>
  cases h5 : Store.decodeLs st k.lvls with
  | none => rw [h1, h2, h3, h4, h6, h5] at h; exact nomatch h
  | some l =>
  rw [h1, h2, h3, h4, h6, h5] at h
  rw [denoteNListE_ext' hx _ _ h1, denoteNListE_ext' hx _ _ h2, denoteEList_ext' hx _ _ h3,
    decodeL_ext hx h4,
    show k.formers.mapM (Store.decCV st') = some f from
      mapM_option_ext' (fun _ _ hd => decCV_ext hx hd) _ _ h6,
    decodeLs_ext hx h5]
  exact h

theorem intern_run'_pw {s s' : σ} {v : Node} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : (Ind.intern v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern v = some (h, IndCtx.store s') := by
  unfold Ind.intern at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run'_pw hg
  subst s₁
  cases hi : (IndCtx.store s).intern v with
  | none => rw [hi] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨h', st'⟩ := p
    rw [hi] at hrun
    obtain ⟨u, s₂, hset, hp⟩ := AM.bind_ok hrun
    have hs₂ : s₂ = IndCtx.setStore s st' := AM.modify_ok hset
    subst hs₂
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hp
    have hst := (hI (σ := σ)).store_set s st'
    obtain ⟨hwf', hX, -, -⟩ := intern_spec hok.wf hk hi
    refine ⟨⟨⟨by rw [hst]; exact hwf', by rw [hst]; exact hX.ctx.trans hok.ctx⟩, by rw [hst]; exact hX, fun P env V hK =>
      (hI (σ := σ)).grow hK (Kept.intern_grows hok.wf hk hi) hwf'⟩, by rw [hst]⟩

theorem internAppE_run' {s s' : σ} {f a : Handle} {fP aP : Expr} {h : Handle}
    (hok : StateOK s) (hf : (IndCtx.store s).decodeE f = some fP)
    (ha : (IndCtx.store s).decodeE a = some aP)
    (hrun : (Ind.internAppE f a : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.app fP aP) := by
  obtain ⟨hs, hi⟩ := intern_run'_pw hok
    (by simp only [Store.KidsOK, hf, ha, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkApp_spec hok.wf hf ha hi).2.2⟩

theorem internLamE_run' {s s' : σ} {ty b : Handle} {tyP bP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hb : (IndCtx.store s).decodeE b = some bP)
    (hrun : (Ind.internLamE ty b : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.lam tyP bP) := by
  obtain ⟨hs, hi⟩ := intern_run'_pw hok
    (by simp only [Store.KidsOK, ht, hb, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkLam_spec hok.wf ht hb hi).2.2⟩

theorem internForallEE_run'_pw {s s' : σ} {ty b : Handle} {tyP bP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hb : (IndCtx.store s).decodeE b = some bP)
    (hrun : (Ind.internForallEE ty b : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.forallE tyP bP) := by
  obtain ⟨hs, hi⟩ := intern_run'_pw hok
    (by simp only [Store.KidsOK, ht, hb, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkForallE_spec hok.wf ht hb hi).2.2⟩

theorem internLetEE_run' {s s' : σ} {ty v b : Handle} {tyP vP bP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hv : (IndCtx.store s).decodeE v = some vP) (hb : (IndCtx.store s).decodeE b = some bP)
    (hrun : (Ind.internLetEE ty v b : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.letE tyP vP bP) := by
  obtain ⟨hs, hi⟩ := intern_run'_pw hok
    (by simp only [Store.KidsOK, ht, hv, hb, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkLetE_spec hok.wf ht hv hb hi).2.2⟩

theorem internProjE_run' {s s' : σ} {n : Handle} {nm : ConLeche.Name} {i : Nat} {e : Handle}
    {eP : Expr} {h : Handle} (hok : StateOK s) (hn : (IndCtx.store s).decodeN n = some nm)
    (he : (IndCtx.store s).decodeE e = some eP)
    (hrun : (Ind.internProjE n i e : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.proj nm i eP) := by
  obtain ⟨hs, hi⟩ := intern_run'_pw hok
    (by simp only [Store.KidsOK, hn, he, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkProj_spec hok.wf hn he hi).2.2⟩

theorem internConstE_run' {s s' : σ} {n : Handle} {nm : ConLeche.Name} {us : Handle}
    {usP : List Level} {h : Handle} (hok : StateOK s) (hn : (IndCtx.store s).decodeN n = some nm)
    (hus : (IndCtx.store s).decodeLs us = some usP)
    (hrun : (Ind.internConstE n us : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.const nm usP) := by
  obtain ⟨hs, hi⟩ := intern_run'_pw hok
    (by simp only [Store.KidsOK, hn, hus, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkConst_spec hok.wf hn hus hi).2.2⟩

theorem internSortE_run' {s s' : σ} {u : Handle} {uP : Level} {h : Handle}
    (hok : StateOK s) (hu : (IndCtx.store s).decodeL u = some uP)
    (hrun : (Ind.internSortE u : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.sort uP) := by
  obtain ⟨hs, hi⟩ := intern_run'_pw hok (by simp only [Store.KidsOK, hu, Option.isSome_some]) hrun
  exact ⟨hs, (mkSort_spec hok.wf hu hi).2.2⟩

theorem internFVarE_run' {s s' : σ} {k : Nat} {ty : Handle} {tyP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hrun : (Ind.internFVarE k ty : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.fvar k tyP) := by
  obtain ⟨hs, hi⟩ := intern_run'_pw hok (by simp only [Store.KidsOK, ht, Option.isSome_some]) (internFVarE_inv hrun).2
  exact ⟨hs, (mkFVar_spec hok.ctx hok.wf ht ((mkFVar_eq (internFVarE_inv hrun).1).trans hi)).2.2⟩

theorem zeroLevel_run' {s s' : σ} {u : Handle} (hok : StateOK s)
    (hrun : (Ind.zeroLevel : AM σ Handle) s = .ok (u, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeL u = some .zero := by
  obtain ⟨hs, hi⟩ := intern_run'_pw hok (by simp only [Store.KidsOK]) hrun
  exact ⟨hs, (mkLZero_spec hok.wf hi).2.2⟩

theorem mkAppN_run' : ∀ (args : List Handle) (argsP : List Expr) {s s' : σ}
    {f : Handle} {fP : Expr} {r : Handle}, StateOK s →
    (IndCtx.store s).decodeE f = some fP →
    denoteEList (IndCtx.store s) args = some argsP →
    (Ind.mkAppN f args : AM σ Handle) s = .ok (r, s') →
    PStep s s' ∧ (IndCtx.store s').decodeE r = some (Expr.mkAppN fP argsP) := by
  intro args
  induction args with
  | nil =>
    intro argsP s s' f fP r hok hf hargs hrun
    simp only [denoteEList, Option.some.injEq] at hargs
    subst hargs
    simp only [Ind.mkAppN] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, hf⟩
  | cons a as ih =>
    intro argsP s s' f fP r hok hf hargs hrun
    simp only [denoteEList] at hargs
    cases ha : (IndCtx.store s).decodeE a with
    | none => rw [ha] at hargs; simp at hargs
    | some x =>
      cases has : denoteEList (IndCtx.store s) as with
      | none => rw [ha, has] at hargs; simp at hargs
      | some xs =>
        rw [ha, has] at hargs
        obtain rfl := Option.some.inj hargs
        simp only [Ind.mkAppN] at hrun
        obtain ⟨g, s₁, h1, h2⟩ := AM.bind_ok hrun
        obtain ⟨hstep1, hg⟩ := internAppE_run' hok hf ha h1
        obtain ⟨hstep2, hr⟩ := ih xs hstep1.ok hg (denoteEList_ext' hstep1.ext _ _ has) h2
        exact ⟨hstep1.trans hstep2, hr⟩

end Base

/-! ## `mentionsAnyConst` -/

def MentionsAnyMemoOK (names : List ConLeche.Name) (tbl : Std.HashMap Handle Bool)
    (st : Store) : Prop :=
  ∀ (k : Handle) (r : Bool), tbl[k]? = some r →
    ∃ e, Store.decodeE st k = some e ∧ r = Expr.mentionsAnyConst names e

theorem MentionsAnyMemoOK.empty {names : List ConLeche.Name} {st : Store} :
    MentionsAnyMemoOK names ∅ st := by
  intro k r h; simp at h

theorem MentionsAnyMemoOK.insert {names : List ConLeche.Name}
    {tbl : Std.HashMap Handle Bool} {st : Store} (hm : MentionsAnyMemoOK names tbl st)
    {h : Handle} {hP : Expr} {r : Bool} (hd : Store.decodeE st h = some hP)
    (heq : r = Expr.mentionsAnyConst names hP) :
    MentionsAnyMemoOK names (tbl.insert h r) st := by
  intro k r' hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq
    cases hk
    rw [← eq_of_beq hbeq]
    exact ⟨hP, hd, heq⟩
  · exact hm k r' hk

theorem mentionsAnyGo_spec (names : List Handle) (namesP : List ConLeche.Name)
    (memo : Std.HashMap Handle Bool) (fuel : Nat) (h : Handle) (hP : Expr) :
    PSpec σ (fun st => denoteNList st names = some namesP ∧
        Store.decodeE st h = some hP ∧ MentionsAnyMemoOK namesP memo st)
      (Ind.mentionsAnyGo names memo fuel h)
      (fun st r => r.1 = Expr.mentionsAnyConst namesP hP ∧
        MentionsAnyMemoOK namesP r.2 st) := by
  induction fuel generalizing memo h hP with
  | zero =>
    intro s₀ s' r hok _ hrun
    simp only [Ind.mentionsAnyGo] at hrun
    exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro s₀ s' r hok hp hrun
    obtain ⟨hT, hd, hm⟩ := hp
    simp only [Ind.mentionsAnyGo] at hrun
    obtain ⟨v, s₁, hv, h2⟩ := AM.bind_ok hrun
    obtain ⟨hv0, hw⟩ := view_run' hv
    rw [hv0] at h2
    have fin : ∀ {s₂ s₃ : σ} {b : Bool} {mm : Std.HashMap Handle Bool}
        {r' : Bool × Std.HashMap Handle Bool},
        PStep s₀ s₂ → b = Expr.mentionsAnyConst namesP hP →
        MentionsAnyMemoOK namesP mm (IndCtx.store s₂) →
        (pure ((b, mm.insert h b) : Bool × Std.HashMap Handle Bool) :
            AM σ (Bool × Std.HashMap Handle Bool)) s₂ = .ok (r', s₃) →
        PStep s₀ s₃ ∧ r'.1 = Expr.mentionsAnyConst namesP hP ∧
          MentionsAnyMemoOK namesP r'.2 (IndCtx.store s₃) := by
      intro s₂ s₃ b mm r' hs hb hmm hz
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hz
      exact ⟨hs, hb, MentionsAnyMemoOK.insert hmm (denote_ext' hd hs.ext) hb⟩
    have hit : ∀ {s₃ : σ} {r₀ : Bool}
        {r' : Bool × Std.HashMap Handle Bool},
        memo[h]? = some r₀ →
        (pure ((r₀, memo) : Bool × Std.HashMap Handle Bool) :
            AM σ (Bool × Std.HashMap Handle Bool)) s₀ = .ok (r', s₃) →
        PStep s₀ s₃ ∧ r'.1 = Expr.mentionsAnyConst namesP hP ∧
          MentionsAnyMemoOK namesP r'.2 (IndCtx.store s₃) := by
      intro s₃ r₀ r' hlk hz
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hz
      obtain ⟨e, he, hre⟩ := hm h r₀ hlk
      obtain rfl := Option.some.inj (hd.symm.trans he)
      exact ⟨PStep.refl hok, hre, hm⟩
    cases v
    case bvar j =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain rfl := denote_bvar_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, rfl, hm⟩
    case sort u =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨l, rfl, _⟩ := denote_sort_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, rfl, hm⟩
    case natLit l =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain rfl := denote_natLit_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, rfl, hm⟩
    case strLit l =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨_, rfl, _⟩ := denote_strLit_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, rfl, hm⟩
    case const n us =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨nm, ls, rfl, hn, _⟩ := denote_const_inv' hok.wf hw hd
      refine ⟨PStep.refl hok, ?_, hm⟩
      simp only [Expr.mentionsAnyConst]
      exact contains_handle_eq' hok.wf hn hT
    case fvar k ty =>
      obtain ⟨t, rfl, hty⟩ := denote_fvar_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p, s₂, hin, hz⟩ := AM.bind_ok h2
        obtain ⟨b1, m1⟩ := p
        obtain ⟨hsA, hrA, hmA⟩ := ih memo ty t _ _ (b1, m1) hok ⟨hT, hty, hm⟩ hin
        exact fin hsA (by simp only [Expr.mentionsAnyConst]; exact hrA) hmA hz
    case app f a =>
      obtain ⟨ef, ea, rfl, hf, ha⟩ := denote_app_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨b1, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo f ef _ _ (b1, m1) hok ⟨hT, hf, hm⟩ hc1
        obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
        obtain ⟨b2, m2⟩ := p2
        obtain ⟨hsB, hrB, hmB⟩ := ih m1 a ea _ _ (b2, m2) hsA.ok
          ⟨denoteNListE_ext' hsA.ext _ _ hT, denote_ext' ha hsA.ext, hmA⟩ hc2
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin (hsA.trans hsB)
          (by simp only at hrA hrB; simp only [Expr.mentionsAnyConst, hrA, hrB]) hmB hz
    case lam ty b =>
      obtain ⟨et, eb, rfl, hty, hbd⟩ := denote_lam_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨b1, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo ty et _ _ (b1, m1) hok ⟨hT, hty, hm⟩ hc1
        obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
        obtain ⟨b2, m2⟩ := p2
        obtain ⟨hsB, hrB, hmB⟩ := ih m1 b eb _ _ (b2, m2) hsA.ok
          ⟨denoteNListE_ext' hsA.ext _ _ hT, denote_ext' hbd hsA.ext, hmA⟩ hc2
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin (hsA.trans hsB)
          (by simp only at hrA hrB; simp only [Expr.mentionsAnyConst, hrA, hrB]) hmB hz
    case forallE ty b =>
      obtain ⟨et, eb, rfl, hty, hbd⟩ := denote_forallE_inv'_pw hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨b1, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo ty et _ _ (b1, m1) hok ⟨hT, hty, hm⟩ hc1
        obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
        obtain ⟨b2, m2⟩ := p2
        obtain ⟨hsB, hrB, hmB⟩ := ih m1 b eb _ _ (b2, m2) hsA.ok
          ⟨denoteNListE_ext' hsA.ext _ _ hT, denote_ext' hbd hsA.ext, hmA⟩ hc2
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin (hsA.trans hsB)
          (by simp only at hrA hrB; simp only [Expr.mentionsAnyConst, hrA, hrB]) hmB hz
    case letE lt lv lb =>
      obtain ⟨et, ev, eb, rfl, hty, hval, hbd⟩ := denote_letE_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨b1, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo lt et _ _ (b1, m1) hok ⟨hT, hty, hm⟩ hc1
        obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
        obtain ⟨b2, m2⟩ := p2
        obtain ⟨hsB, hrB, hmB⟩ := ih m1 lv ev _ _ (b2, m2) hsA.ok
          ⟨denoteNListE_ext' hsA.ext _ _ hT, denote_ext' hval hsA.ext, hmA⟩ hc2
        obtain ⟨p3, sc, hc3, hn3⟩ := AM.bind_ok hn2
        obtain ⟨b3, m3⟩ := p3
        obtain ⟨hsC, hrC, hmC⟩ := ih m2 lb eb _ _ (b3, m3) hsB.ok
          ⟨denoteNListE_ext' (hsA.ext.trans hsB.ext) _ _ hT,
           denote_ext' hbd (hsA.ext.trans hsB.ext), hmB⟩ hc3
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin ((hsA.trans hsB).trans hsC)
          (by simp only at hrA hrB hrC; simp only [Expr.mentionsAnyConst, hrA, hrB, hrC])
          hmC hz
    case proj pn pk psub =>
      obtain ⟨nm, es, rfl, hn, hsub⟩ := denote_proj_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨b1, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo psub es _ _ (b1, m1) hok ⟨hT, hsub, hm⟩ hc1
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn1
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin hsA
          (by simp only at hrA
              simp only [Expr.mentionsAnyConst, hrA, contains_handle_eq' hok.wf hn hT])
          hmA hz

theorem mentionsAnyConst_spec (names : List Handle) (namesP : List ConLeche.Name)
    (e : Handle) (eP : Expr) :
    PSpec σ (fun st => denoteNList st names = some namesP ∧
        Store.decodeE st e = some eP)
      (Ind.mentionsAnyConst names e) (RV (Expr.mentionsAnyConst namesP eP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hT, hd⟩ := hp
  simp only [Ind.mentionsAnyConst] at hrun
  obtain ⟨q, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hstep, hr, _⟩ :=
    mentionsAnyGo_spec names namesP ∅ Ind.coreWalkFuel e eP s₀ s₁ q hok
      ⟨hT, hd, MentionsAnyMemoOK.empty⟩ h1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
  exact ⟨hstep, hr⟩

theorem memberIdxAt?_spec (names : List Handle) (namesP : List ConLeche.Name)
    (lvls : Handle) (lvlsP : List Level) (e : Handle) (eP : Expr) :
    PSpec σ (fun st => denoteNList st names = some namesP ∧
        Store.decodeLs st lvls = some lvlsP ∧ Store.decodeE st e = some eP)
      (Ind.memberIdxAt? names lvls e) (RV (ConLeche.memberIdxAt? namesP lvlsP eP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hN, hL, hd⟩ := hp
  simp only [Ind.memberIdxAt?] at hrun
  obtain ⟨t, s₁, ht, hrun⟩ := AM.bind_ok hrun
  obtain ⟨hs1, rfl⟩ := tagOf_run'_pw hok.wf hd ht
  subst s₁
  by_cases htg : (exprTag' eP == ETag.const) = true
  · rw [ite_eq_left htg] at hrun
    obtain ⟨nm, ls, rfl⟩ : ∃ nm ls, eP = .const nm ls := by
      cases eP <;> first | exact ⟨_, _, rfl⟩ | (simp [exprTag'] at htg)
    obtain ⟨n, us, hw, -, -, hn, hls⟩ := decodeE_const_inv hd
    obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨hs1, ho⟩ := viewConst_run' hw h1
    subst s₁
    subst ho
    dsimp only at h2
    have hb' := beq_lshandle_eq' hok.wf hls hL
    by_cases hb : (us == lvls) = true
    · rw [ite_eq_left hb] at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      refine ⟨PStep.refl hok, ?_⟩
      rw [hb'] at hb
      show _ = ConLeche.memberIdxAt? namesP lvlsP (.const nm ls)
      simp only [ConLeche.memberIdxAt?, hb, ite_true]
      exact findIdx_handle_eq' hok.wf hn hN
    · rw [ite_eq_right hb] at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      refine ⟨PStep.refl hok, ?_⟩
      rw [hb'] at hb
      show _ = ConLeche.memberIdxAt? namesP lvlsP (.const nm ls)
      simp only [ConLeche.memberIdxAt?, hb]
      rfl
  · rw [ite_eq_right htg] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨PStep.refl hok, ?_⟩
    show none = ConLeche.memberIdxAt? namesP lvlsP eP
    cases eP with
    | const c us => exact absurd rfl htg
    | _ => rfl

/-! ## `nestOcc` -/

def NestOccMemoOK (names : List ConLeche.Name) (lo hi : Nat)
    (tbl : Std.HashMap Handle Bool) (st : Store) : Prop :=
  ∀ (k : Handle) (r : Bool), tbl[k]? = some r →
    ∃ e, Store.decodeE st k = some e ∧ r = Expr.nestOcc names lo hi e

theorem NestOccMemoOK.empty {names : List ConLeche.Name} {lo hi : Nat} {st : Store} :
    NestOccMemoOK names lo hi ∅ st := by
  intro k r h; simp at h

theorem NestOccMemoOK.insert {names : List ConLeche.Name} {lo hi : Nat}
    {tbl : Std.HashMap Handle Bool} {st : Store} (hm : NestOccMemoOK names lo hi tbl st)
    {h : Handle} {hP : Expr} {r : Bool} (hd : Store.decodeE st h = some hP)
    (heq : r = Expr.nestOcc names lo hi hP) :
    NestOccMemoOK names lo hi (tbl.insert h r) st := by
  intro k r' hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq
    cases hk
    rw [← eq_of_beq hbeq]
    exact ⟨hP, hd, heq⟩
  · exact hm k r' hk

theorem nestOccGo_spec (names : List Handle) (namesP : List ConLeche.Name) (lo hi : Nat) (hhi : hi ≤ 2 ^ 29)
    (memo : Std.HashMap Handle Bool) (fuel : Nat) (h : Handle) (hP : Expr) :
    PSpec σ (fun st => denoteNList st names = some namesP ∧
        Store.decodeE st h = some hP ∧ NestOccMemoOK namesP lo hi memo st)
      (Ind.nestOccGo names lo hi memo fuel h)
      (fun st r => r.1 = Expr.nestOcc namesP lo hi hP ∧
        NestOccMemoOK namesP lo hi r.2 st) := by
  induction fuel generalizing memo h hP with
  | zero =>
    intro s₀ s' r hok _ hrun
    simp only [Ind.nestOccGo] at hrun
    exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro s₀ s' r hok hp hrun
    obtain ⟨hT, hd, hm⟩ := hp
    simp only [Ind.nestOccGo] at hrun
    obtain ⟨v, s₁, hv, h2⟩ := AM.bind_ok hrun
    obtain ⟨hv0, hw⟩ := view_run' hv
    rw [hv0] at h2
    have fin : ∀ {s₂ s₃ : σ} {b : Bool} {mm : Std.HashMap Handle Bool}
        {r' : Bool × Std.HashMap Handle Bool},
        PStep s₀ s₂ → b = Expr.nestOcc namesP lo hi hP →
        NestOccMemoOK namesP lo hi mm (IndCtx.store s₂) →
        (pure ((b, mm.insert h b) : Bool × Std.HashMap Handle Bool) :
            AM σ (Bool × Std.HashMap Handle Bool)) s₂ = .ok (r', s₃) →
        PStep s₀ s₃ ∧ r'.1 = Expr.nestOcc namesP lo hi hP ∧
          NestOccMemoOK namesP lo hi r'.2 (IndCtx.store s₃) := by
      intro s₂ s₃ b mm r' hs hb hmm hz
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hz
      exact ⟨hs, hb, NestOccMemoOK.insert hmm (denote_ext' hd hs.ext) hb⟩
    have hit : ∀ {s₃ : σ} {r₀ : Bool}
        {r' : Bool × Std.HashMap Handle Bool},
        memo[h]? = some r₀ →
        (pure ((r₀, memo) : Bool × Std.HashMap Handle Bool) :
            AM σ (Bool × Std.HashMap Handle Bool)) s₀ = .ok (r', s₃) →
        PStep s₀ s₃ ∧ r'.1 = Expr.nestOcc namesP lo hi hP ∧
          NestOccMemoOK namesP lo hi r'.2 (IndCtx.store s₃) := by
      intro s₃ r₀ r' hlk hz
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hz
      obtain ⟨e, he, hre⟩ := hm h r₀ hlk
      obtain rfl := Option.some.inj (hd.symm.trans he)
      exact ⟨PStep.refl hok, hre, hm⟩
    cases v
    case bvar j =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain rfl := denote_bvar_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, rfl, hm⟩
    case sort u =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨l, rfl, _⟩ := denote_sort_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, rfl, hm⟩
    case natLit l =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain rfl := denote_natLit_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, rfl, hm⟩
    case strLit l =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨_, rfl, _⟩ := denote_strLit_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, rfl, hm⟩
    case fvar k ty =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨t, rfl, _⟩ := denote_fvar_inv' hok.wf hw hd
      refine ⟨PStep.refl hok, ?_, hm⟩
      show (decide (lo ≤ k) && decide (k < hi)) = _
      rw [numIn_range hok.ctx (h := h) hhi]
      simp only [Expr.nestOcc, Bool.decide_and]
    case const n us =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨nm, ls, rfl, hn, _⟩ := denote_const_inv' hok.wf hw hd
      refine ⟨PStep.refl hok, ?_, hm⟩
      simp only [Expr.nestOcc]
      exact contains_handle_eq' hok.wf hn hT
    case app f a =>
      obtain ⟨ef, ea, rfl, hf, ha⟩ := denote_app_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨b1, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo f ef _ _ (b1, m1) hok ⟨hT, hf, hm⟩ hc1
        simp only at hrA
        cases b1
        · simp only [Bool.false_eq_true, ite_false] at hn1
          obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
          obtain ⟨b2, m2⟩ := p2
          obtain ⟨hsB, hrB, hmB⟩ := ih m1 a ea _ _ (b2, m2) hsA.ok
            ⟨denoteNListE_ext' hsA.ext _ _ hT, denote_ext' ha hsA.ext, hmA⟩ hc2
          simp only at hrB
          exact fin (hsA.trans hsB) (by simp only [Expr.nestOcc, ← hrA, ← hrB]; rfl) hmB hn2
        · simp only [ite_true] at hn1
          obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn1
          obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
          exact fin hsA (by simp only [Expr.nestOcc, ← hrA]; rfl) hmA hz
    case lam ty b =>
      obtain ⟨et, eb, rfl, hty, hbd⟩ := denote_lam_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨b1, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo ty et _ _ (b1, m1) hok ⟨hT, hty, hm⟩ hc1
        simp only at hrA
        cases b1
        · simp only [Bool.false_eq_true, ite_false] at hn1
          obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
          obtain ⟨b2, m2⟩ := p2
          obtain ⟨hsB, hrB, hmB⟩ := ih m1 b eb _ _ (b2, m2) hsA.ok
            ⟨denoteNListE_ext' hsA.ext _ _ hT, denote_ext' hbd hsA.ext, hmA⟩ hc2
          simp only at hrB
          exact fin (hsA.trans hsB) (by simp only [Expr.nestOcc, ← hrA, ← hrB]; rfl) hmB hn2
        · simp only [ite_true] at hn1
          obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn1
          obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
          exact fin hsA (by simp only [Expr.nestOcc, ← hrA]; rfl) hmA hz
    case forallE ty b =>
      obtain ⟨et, eb, rfl, hty, hbd⟩ := denote_forallE_inv'_pw hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨b1, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo ty et _ _ (b1, m1) hok ⟨hT, hty, hm⟩ hc1
        simp only at hrA
        cases b1
        · simp only [Bool.false_eq_true, ite_false] at hn1
          obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
          obtain ⟨b2, m2⟩ := p2
          obtain ⟨hsB, hrB, hmB⟩ := ih m1 b eb _ _ (b2, m2) hsA.ok
            ⟨denoteNListE_ext' hsA.ext _ _ hT, denote_ext' hbd hsA.ext, hmA⟩ hc2
          simp only at hrB
          exact fin (hsA.trans hsB) (by simp only [Expr.nestOcc, ← hrA, ← hrB]; rfl) hmB hn2
        · simp only [ite_true] at hn1
          obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn1
          obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
          exact fin hsA (by simp only [Expr.nestOcc, ← hrA]; rfl) hmA hz
    case letE lt lv lb =>
      obtain ⟨et, ev, eb, rfl, hty, hval, hbd⟩ := denote_letE_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨b1, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo lt et _ _ (b1, m1) hok ⟨hT, hty, hm⟩ hc1
        simp only at hrA
        cases b1
        · simp only [Bool.false_eq_true, ite_false] at hn1
          obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
          obtain ⟨b2, m2⟩ := p2
          obtain ⟨hsB, hrB, hmB⟩ := ih m1 lv ev _ _ (b2, m2) hsA.ok
            ⟨denoteNListE_ext' hsA.ext _ _ hT, denote_ext' hval hsA.ext, hmA⟩ hc2
          simp only at hrB
          cases b2
          · simp only [Bool.false_eq_true, ite_false] at hn2
            obtain ⟨p3, sc, hc3, hn3⟩ := AM.bind_ok hn2
            obtain ⟨b3, m3⟩ := p3
            obtain ⟨hsC, hrC, hmC⟩ := ih m2 lb eb _ _ (b3, m3) hsB.ok
              ⟨denoteNListE_ext' (hsA.ext.trans hsB.ext) _ _ hT,
               denote_ext' hbd (hsA.ext.trans hsB.ext), hmB⟩ hc3
            simp only at hrC
            exact fin ((hsA.trans hsB).trans hsC)
              (by simp only [Expr.nestOcc, ← hrA, ← hrB, ← hrC]; rfl) hmC hn3
          · simp only [ite_true] at hn2
            obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn2
            obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
            exact fin (hsA.trans hsB) (by simp only [Expr.nestOcc, ← hrA, ← hrB]; rfl) hmB hz
        · simp only [ite_true] at hn1
          obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn1
          obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
          exact fin hsA (by simp only [Expr.nestOcc, ← hrA]; rfl) hmA hz
    case proj pn pk psub =>
      obtain ⟨nm, es, rfl, hn, hsub⟩ := denote_proj_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨b1, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo psub es _ _ (b1, m1) hok ⟨hT, hsub, hm⟩ hc1
        simp only at hrA
        exact fin hsA (by simp only [Expr.nestOcc, ← hrA]) hmA hn1

theorem nestOcc_spec (names : List Handle) (namesP : List ConLeche.Name) (lo hi : Nat) (hhi : hi ≤ 2 ^ 29)
    (e : Handle) (eP : Expr) :
    PSpec σ (fun st => denoteNList st names = some namesP ∧
        Store.decodeE st e = some eP)
      (Ind.nestOcc names lo hi e) (RV (Expr.nestOcc namesP lo hi eP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hT, hd⟩ := hp
  simp only [Ind.nestOcc] at hrun
  obtain ⟨q, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hstep, hr, _⟩ :=
    nestOccGo_spec names namesP lo hi hhi ∅ Ind.coreWalkFuel e eP s₀ s₁ q hok
      ⟨hT, hd, NestOccMemoOK.empty⟩ h1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
  exact ⟨hstep, hr⟩

/-! ## `piDomsOcc` -/

theorem piDomsOcc_spec (names : List Handle) (namesP : List ConLeche.Name) (lo hi : Nat) (hhi : hi ≤ 2 ^ 29) :
    ∀ (n : Nat) (e : Handle) (eP : Expr),
    PSpec σ (fun st => denoteNList st names = some namesP ∧
        Store.decodeE st e = some eP)
      (Ind.piDomsOcc names lo hi n e) (RV (Expr.piDomsOcc namesP lo hi n eP)) := by
  intro n
  induction n with
  | zero =>
    intro e eP s₀ s' r hok _ hrun
    simp only [Ind.piDomsOcc] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | succ n ih =>
    intro e eP s₀ s' r hok hp hrun
    obtain ⟨hT, hd⟩ := hp
    simp only [Ind.piDomsOcc] at hrun
    obtain ⟨t, s₁, ht, hrun⟩ := AM.bind_ok hrun
    obtain ⟨hs1, rfl⟩ := tagOf_run'_pw hok.wf hd ht
    subst s₁
    by_cases htg : (exprTag' eP == ETag.forallE) = true
    · rw [ite_eq_left htg] at hrun
      obtain ⟨dP, bP, rfl⟩ : ∃ dP bP, eP = .forallE dP bP := by
        cases eP <;> first | exact ⟨_, _, rfl⟩ | (simp [exprTag'] at htg)
      obtain ⟨d, b, hw, -, -, hdd, hbd⟩ := decodeE_forallE_inv hd
      obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
      obtain ⟨hs1, ho⟩ := viewBind_run'_pw hw h1
      subst s₁
      subst ho
      dsimp only at h2
      obtain ⟨c, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨p3, hc⟩ := nestOcc_spec names namesP lo hi hhi d dP s₀ s₂ c hok ⟨hT, hdd⟩ h3
      simp only [RV] at hc
      subst hc
      by_cases hb : Expr.nestOcc namesP lo hi dP = true
      · rw [ite_eq_left hb] at h4
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
        exact ⟨p3, by simp [Expr.piDomsOcc, hb]⟩
      · rw [ite_eq_right hb] at h4
        obtain ⟨p4, h5⟩ := ih b bP s₂ s' r p3.ok
          ⟨denoteNListE_ext' p3.ext _ _ hT, denote_ext' hbd p3.ext⟩ h4
        refine ⟨p3.trans p4, ?_⟩
        simp only [RV] at h5
        simp [Expr.piDomsOcc, hb, h5]
    · rw [ite_eq_right htg] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      refine ⟨PStep.refl hok, ?_⟩
      show false = Expr.piDomsOcc namesP lo hi (n + 1) eP
      cases eP with
      | forallE d b => exact absurd rfl htg
      | _ => rfl

def depthS : Expr → Nat
  | .app f a => max (depthS f) (depthS a) + 1
  | .lam ty b => max (depthS ty) (depthS b) + 1
  | .forallE ty b => max (depthS ty) (depthS b) + 1
  | .letE ty v b => max (max (depthS ty) (depthS v)) (depthS b) + 1
  | .proj _ _ x => depthS x + 1
  | _ => 1

theorem depth_eq_depthS (e : Expr) : Expr.depth e = depthS e := by
  induction e with
  | app a b iha ihb => simp [Expr.depth, depthS, iha, ihb]
  | lam ty body iht ihb => simp [Expr.depth, depthS, iht, ihb]
  | forallE ty body iht ihb => simp [Expr.depth, depthS, iht, ihb]
  | letE ty val body iht ihv ihb => simp [Expr.depth, depthS, iht, ihv, ihb]
  | proj s i sub ih => simp [Expr.depth, depthS, ih]
  | _ => rfl

def DepthMemoOK (tbl : Std.HashMap Handle Nat) (st : Store) : Prop :=
  ∀ (k : Handle) (r : Nat), tbl[k]? = some r → ∃ e, Store.decodeE st k = some e ∧ r = depthS e

theorem DepthMemoOK.empty {st : Store} : DepthMemoOK ∅ st := by
  intro k r h; simp at h

theorem DepthMemoOK.insert {tbl : Std.HashMap Handle Nat} {st : Store}
    (hm : DepthMemoOK tbl st) {h : Handle} {hP : Expr} {r : Nat}
    (hd : Store.decodeE st h = some hP) (heq : r = depthS hP) :
    DepthMemoOK (tbl.insert h r) st := by
  intro k r' hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq
    cases hk
    rw [← eq_of_beq hbeq]
    exact ⟨hP, hd, heq⟩
  · exact hm k r' hk

theorem depthGo_spec (memo : Std.HashMap Handle Nat) (fuel : Nat) (h : Handle) (hP : Expr) :
    PSpec σ (fun st => Store.decodeE st h = some hP ∧ DepthMemoOK memo st)
      (Ind.depthGo memo fuel h)
      (fun st r => r.1 = depthS hP ∧ DepthMemoOK r.2 st) := by
  induction fuel generalizing memo h hP with
  | zero =>
    intro s₀ s' r hok _ hrun
    simp only [Ind.depthGo] at hrun
    exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro s₀ s' r hok hp hrun
    obtain ⟨hd, hm⟩ := hp
    simp only [Ind.depthGo] at hrun
    obtain ⟨v, s₁, hv, h2⟩ := AM.bind_ok hrun
    obtain ⟨hv0, hw⟩ := view_run' hv
    rw [hv0] at h2
    have fin : ∀ {s₂ s₃ : σ} {b : Nat} {mm : Std.HashMap Handle Nat}
        {r' : Nat × Std.HashMap Handle Nat},
        PStep s₀ s₂ → b = depthS hP → DepthMemoOK mm (IndCtx.store s₂) →
        (pure ((b, mm.insert h b) : Nat × Std.HashMap Handle Nat) :
            AM σ (Nat × Std.HashMap Handle Nat)) s₂ = .ok (r', s₃) →
        PStep s₀ s₃ ∧ r'.1 = depthS hP ∧ DepthMemoOK r'.2 (IndCtx.store s₃) := by
      intro s₂ s₃ b mm r' hs hb hmm hz
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hz
      exact ⟨hs, hb, DepthMemoOK.insert hmm (denote_ext' hd hs.ext) hb⟩
    have hit : ∀ {s₃ : σ} {r₀ : Nat} {r' : Nat × Std.HashMap Handle Nat},
        memo[h]? = some r₀ →
        (pure ((r₀, memo) : Nat × Std.HashMap Handle Nat) :
            AM σ (Nat × Std.HashMap Handle Nat)) s₀ = .ok (r', s₃) →
        PStep s₀ s₃ ∧ r'.1 = depthS hP ∧ DepthMemoOK r'.2 (IndCtx.store s₃) := by
      intro s₃ r₀ r' hlk hz
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hz
      obtain ⟨e, he, hre⟩ := hm h r₀ hlk
      obtain rfl := Option.some.inj (hd.symm.trans he)
      exact ⟨PStep.refl hok, hre, hm⟩
    cases v
    case bvar j =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain rfl := denote_bvar_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, rfl, hm⟩
    case fvar k ty =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨t, rfl, _⟩ := denote_fvar_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, rfl, hm⟩
    case sort u =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨l, rfl, _⟩ := denote_sort_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, rfl, hm⟩
    case const n us =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨nm, ls, rfl, _, _⟩ := denote_const_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, rfl, hm⟩
    case natLit l =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain rfl := denote_natLit_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, rfl, hm⟩
    case strLit l =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨_, rfl, _⟩ := denote_strLit_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, rfl, hm⟩
    case app f a =>
      obtain ⟨ef, ea, rfl, hf, ha⟩ := denote_app_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨b1, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo f ef _ _ (b1, m1) hok ⟨hf, hm⟩ hc1
        obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
        obtain ⟨b2, m2⟩ := p2
        obtain ⟨hsB, hrB, hmB⟩ := ih m1 a ea _ _ (b2, m2) hsA.ok
          ⟨denote_ext' ha hsA.ext, hmA⟩ hc2
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin (hsA.trans hsB)
          (by simp only at hrA hrB; simp only [depthS, hrA, hrB]) hmB hz
    case lam ty b =>
      obtain ⟨et, eb, rfl, hty, hbd⟩ := denote_lam_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨b1, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo ty et _ _ (b1, m1) hok ⟨hty, hm⟩ hc1
        obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
        obtain ⟨b2, m2⟩ := p2
        obtain ⟨hsB, hrB, hmB⟩ := ih m1 b eb _ _ (b2, m2) hsA.ok
          ⟨denote_ext' hbd hsA.ext, hmA⟩ hc2
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin (hsA.trans hsB)
          (by simp only at hrA hrB; simp only [depthS, hrA, hrB]) hmB hz
    case forallE ty b =>
      obtain ⟨et, eb, rfl, hty, hbd⟩ := denote_forallE_inv'_pw hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨b1, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo ty et _ _ (b1, m1) hok ⟨hty, hm⟩ hc1
        obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
        obtain ⟨b2, m2⟩ := p2
        obtain ⟨hsB, hrB, hmB⟩ := ih m1 b eb _ _ (b2, m2) hsA.ok
          ⟨denote_ext' hbd hsA.ext, hmA⟩ hc2
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin (hsA.trans hsB)
          (by simp only at hrA hrB; simp only [depthS, hrA, hrB]) hmB hz
    case letE lt lv lb =>
      obtain ⟨et, ev, eb, rfl, hty, hval, hbd⟩ := denote_letE_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨b1, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo lt et _ _ (b1, m1) hok ⟨hty, hm⟩ hc1
        obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
        obtain ⟨b2, m2⟩ := p2
        obtain ⟨hsB, hrB, hmB⟩ := ih m1 lv ev _ _ (b2, m2) hsA.ok
          ⟨denote_ext' hval hsA.ext, hmA⟩ hc2
        obtain ⟨p3, sc, hc3, hn3⟩ := AM.bind_ok hn2
        obtain ⟨b3, m3⟩ := p3
        obtain ⟨hsC, hrC, hmC⟩ := ih m2 lb eb _ _ (b3, m3) hsB.ok
          ⟨denote_ext' hbd (hsA.ext.trans hsB.ext), hmB⟩ hc3
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin ((hsA.trans hsB).trans hsC)
          (by simp only at hrA hrB hrC; simp only [depthS, hrA, hrB, hrC]) hmC hz
    case proj pn pk psub =>
      obtain ⟨nm, es, rfl, hn, hsub⟩ := denote_proj_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨b1, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo psub es _ _ (b1, m1) hok ⟨hsub, hm⟩ hc1
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn1
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin hsA (by simp only at hrA; simp only [depthS, hrA]) hmA hz

theorem depth_spec (e : Handle) (eP : Expr) :
    PSpec σ (fun st => Store.decodeE st e = some eP) (Ind.depth e) (RV (Expr.depth eP)) := by
  intro s₀ s' r hok hd hrun
  simp only [Ind.depth] at hrun
  obtain ⟨q, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hstep, hr, _⟩ :=
    depthGo_spec ∅ Ind.coreWalkFuel e eP s₀ s₁ q hok ⟨hd, DepthMemoOK.empty⟩ h1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
  exact ⟨hstep, by simp only [RV, depth_eq_depthS]; exact hr⟩

theorem whnfWalkFuel_spec (e : Handle) (eP : Expr) :
    PSpec σ (fun st => Store.decodeE st e = some eP) (Ind.whnfWalkFuel e)
      (RV (ConLeche.whnfWalkFuel eP)) := by
  intro s₀ s' r hok hd hrun
  simp only [Ind.whnfWalkFuel] at hrun
  obtain ⟨d, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hstep, hr⟩ := depth_spec e eP s₀ s₁ d hok hd h1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
  simp only [RV] at hr
  exact ⟨hstep, by simp only [RV, ConLeche.whnfWalkFuel, hr]; rfl⟩

/-! ## The records, read: `dCtx`, `dProg`, `nestKeyMap` -/

theorem dCtx_inv {st : Store} {fnd : ConLeche.Name → Option ConstantInfo}
    {c : Ind.NestCtx} {cP : ConLeche.NestCtx} (h : dCtx st fnd c = some cP) :
    ∃ namesP lpsP paramsP sortP formersP,
      cP = ⟨namesP, lpsP, c.nP, c.nIdxs, paramsP, sortP, fnd, formersP, c.bound⟩ ∧
      denoteNList st c.names = some namesP ∧
      denoteNList st c.lps = some lpsP ∧
      denoteEList st c.params = some paramsP ∧
      Store.decodeL st c.sort = some sortP ∧
      Store.decodeLs st c.lvls = some (lpsP.map .param) ∧
      c.formers.mapM (Store.decCV st) = some formersP := by
  simp only [dCtx] at h
  cases h1 : denoteNList st c.names with
  | none => rw [h1] at h; exact nomatch h
  | some a =>
  cases h2 : denoteNList st c.lps with
  | none => rw [h1, h2] at h; exact nomatch h
  | some b =>
  cases h3 : denoteEList st c.params with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some p =>
  cases h4 : Store.decodeL st c.sort with
  | none => rw [h1, h2, h3, h4] at h; exact nomatch h
  | some so =>
  cases h6 : c.formers.mapM (Store.decCV st) with
  | none => rw [h1, h2, h3, h4, h6] at h; exact nomatch h
  | some f =>
  cases h5 : Store.decodeLs st c.lvls with
  | none => rw [h1, h2, h3, h4, h6, h5] at h; exact nomatch h
  | some l =>
  rw [h1, h2, h3, h4, h6, h5] at h
  simp only [Option.bind_eq_bind, Option.bind_some] at h
  split at h
  · rename_i hl
    subst hl
    exact ⟨a, b, p, so, f, (Option.some.inj h).symm, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact nomatch h

theorem dProg_take_succ {st : Store} {prog : List Ind.NestHole} {n : Nat}
    (hn : n < prog.length) {progP : List ConLeche.NestHole}
    (h : dProg st (prog.take (n + 1)) = some progP) :
    ∃ hP progP', progP = hP :: progP' ∧ dHole st prog[n] = some hP ∧
      dProg st (prog.take n) = some progP' ∧ progP'.length = n := by
  simp only [dProg, Option.map_eq_some_iff] at h ⊢
  obtain ⟨ys, hys, rfl⟩ := h
  rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some] at hys
  obtain ⟨zs, y, rfl, hz, hy⟩ := mapM_option_snoc' hys
  refine ⟨y, zs.reverse, by simp, hy, ⟨zs, hz, rfl⟩, ?_⟩
  rw [List.length_reverse, ConLeche.option_mapM_length hz, List.length_take]
  omega

theorem getElem?_ROp {st : Store} {hs : List Handle} {xs : List Expr}
    (h : denoteEList st hs = some xs) (j : Nat) :
    ROp RE xs[j]? st hs[j]? := by
  obtain ⟨hnone, hsome⟩ := denoteEList_getElem?' h j
  cases hj : hs[j]? with
  | none => exact hnone.mp hj
  | some a =>
    obtain ⟨x, hx, hd⟩ := hsome a hj
    exact ⟨x, hx, hd⟩

theorem nestKeyMap_rel {st : Store} {ds holes : List Handle} {dsP holesP : List Expr}
    (hds : denoteEList st ds = some dsP)
    (hho : denoteEList st holes = some holesP) (i : Nat) :
    ROp RE (ConLeche.nestKeyMap dsP holesP i) st (Ind.nestKeyMap ds holes i) := by
  simp only [Ind.nestKeyMap, ConLeche.nestKeyMap, denoteEList_length' hds]
  split
  · exact getElem?_ROp hds i
  · exact getElem?_ROp hho _

@[expose] def FvMapRel (st : Store) : Ind.FvMap → (Nat → Option Expr) → Prop
  | .holeImg ctx prog n, fP => ∃ fnd ctxP progP, dCtx st fnd ctx = some ctxP ∧
      dProg st (prog.take n) = some progP ∧ n ≤ prog.length ∧
      fP = ConLeche.nestHoleImg ctxP progP
  | .keyMap ds holes, fP => ∃ dsP holesP, denoteEList st ds = some dsP ∧
      denoteEList st holes = some holesP ∧ fP = ConLeche.nestKeyMap dsP holesP
  | .erase, fP => fP = fun i => some (.fvar i (.sort .zero))
  | .canon pfvs, fP => ∃ pP, denoteEList st pfvs = some pP ∧
      fP = fun i => pP[i]?

theorem FvMapRel.ext {st st' : Store} (hx : Store.Ext st st') {f : Ind.FvMap}
    {fP : Nat → Option Expr} (h : FvMapRel st f fP) : FvMapRel st' f fP := by
  cases f with
  | holeImg ctx prog n =>
    obtain ⟨fnd, ctxP, progP, h1, h2, h3, h4⟩ := h
    exact ⟨fnd, ctxP, progP, dCtx_ext' fnd hx h1, dProg_ext' hx h2, h3, h4⟩
  | keyMap ds holes =>
    obtain ⟨a, b, h1, h2, h3⟩ := h
    exact ⟨a, b, denoteEList_ext' hx _ _ h1, denoteEList_ext' hx _ _ h2, h3⟩
  | erase => exact h
  | canon pfvs =>
    obtain ⟨a, h1, h2⟩ := h
    exact ⟨a, denoteEList_ext' hx _ _ h1, h2⟩

def RFMemoOK (fP : Nat → Option Expr) (tbl : Std.HashMap Handle Handle) (st : Store) :
    Prop :=
  ∀ (k v : Handle), tbl[k]? = some v →
    ∃ e, Store.decodeE st k = some e ∧ Store.decodeE st v = some (Expr.replaceFVars fP e)

theorem RFMemoOK.empty {fP : Nat → Option Expr} {st : Store} : RFMemoOK fP ∅ st := by
  intro k v h; simp at h

theorem RFMemoOK.ext {fP : Nat → Option Expr} {tbl : Std.HashMap Handle Handle}
    {st st' : Store} (hx : Store.Ext st st') (h : RFMemoOK fP tbl st) : RFMemoOK fP tbl st' := by
  intro k v hk
  obtain ⟨e, h1, h2⟩ := h k v hk
  exact ⟨e, denote_ext' h1 hx, denote_ext' h2 hx⟩

theorem RFMemoOK.insert {fP : Nat → Option Expr} {tbl : Std.HashMap Handle Handle}
    {st : Store} (hm : RFMemoOK fP tbl st) {h r : Handle} {hP : Expr}
    (hd : Store.decodeE st h = some hP) (hr : Store.decodeE st r = some (Expr.replaceFVars fP hP)) :
    RFMemoOK fP (tbl.insert h r) st := by
  intro k v hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq
    cases hk
    rw [← eq_of_beq hbeq]
    exact ⟨hP, hd, hr⟩
  · exact hm k v hk

def FvMapAtSpec (f : Ind.FvMap) (fP : Nat → Option Expr) : Prop :=
  ∀ i, PSpecP σ (fun st => FvMapRel st f fP) (Ind.fvMapAt f i) (ROp RE (fP i))

def HoleImgSpec (ctx : Ind.NestCtx) (prog : List Ind.NestHole) (n : Nat) : Prop :=
  ∀ (i : Nat) (fnd : ConLeche.Name → Option ConstantInfo) (ctxP : ConLeche.NestCtx)
    (progP : List ConLeche.NestHole),
    PSpecP σ (fun st => dCtx st fnd ctx = some ctxP ∧ dProg st (prog.take n) = some progP ∧
        n ≤ prog.length)
      (Ind.nestHoleImg ctx prog n i) (ROp RE (ConLeche.nestHoleImg ctxP progP i))

theorem fvMapAt_spec_of (f : Ind.FvMap) (fP : Nat → Option Expr)
    (hHI : ∀ ctx prog n, f = .holeImg ctx prog n → HoleImgSpec (σ := σ) ctx prog n) :
    FvMapAtSpec (σ := σ) f fP := by
  intro i s₀ s' r hok hpre hrun
  cases f with
  | holeImg ctx prog n =>
    obtain ⟨fnd, ctxP, progP, h1, h2, h3, rfl⟩ := hpre
    rw [Ind.fvMapAt] at hrun
    exact hHI ctx prog n rfl i fnd ctxP progP s₀ s' r hok ⟨h1, h2, h3⟩ hrun
  | keyMap ds holes =>
    obtain ⟨dsP, holesP, h1, h2, rfl⟩ := hpre
    rw [Ind.fvMapAt] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, nestKeyMap_rel h1 h2 i⟩
  | erase =>
    subst hpre
    rw [Ind.fvMapAt] at hrun
    obtain ⟨z, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hz⟩ := zeroLevel_run' hok k1
    obtain ⟨so, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hso⟩ := internSortE_run' p1.ok hz k2
    obtain ⟨v, s3, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨p3, hv⟩ := internFVarE_run' p2.ok hso k3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
    exact ⟨(p1.trans p2).trans p3, _, rfl, hv⟩
  | canon pfvs =>
    obtain ⟨pP, h1, rfl⟩ := hpre
    rw [Ind.fvMapAt] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, getElem?_ROp h1 i⟩

theorem replaceFVarsGo_spec_of (f : Ind.FvMap) (fP : Nat → Option Expr)
    (hfm : FvMapAtSpec (σ := σ) f fP) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle) (hP : Expr),
    PSpecP σ (fun st => FvMapRel st f fP ∧ Store.decodeE st h = some hP ∧ RFMemoOK fP memo st)
      (Ind.replaceFVarsGo f memo fuel h)
      (fun st r => Store.decodeE st r.1 = some (Expr.replaceFVars fP hP) ∧
        RFMemoOK fP r.2 st) := by
  intro fuel
  induction fuel with
  | zero =>
    intro memo h hP s₀ s' r hok _ hrun
    rw [Ind.replaceFVarsGo] at hrun
    exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro memo h hP s₀ s' r hok hp hrun
    obtain ⟨hF, hd, hm⟩ := hp
    rw [Ind.replaceFVarsGo] at hrun
    dsimp only at hrun
    obtain ⟨v, s₁, hv, h2⟩ := AM.bind_ok hrun
    obtain ⟨hv0, hw⟩ := view_run' hv
    rw [hv0] at h2
    have fin : ∀ {s₂ s₃ : σ} {rr : Handle} {mm : Std.HashMap Handle Handle}
        {r' : Handle × Std.HashMap Handle Handle},
        PStep s₀ s₂ → Store.decodeE (IndCtx.store s₂) rr = some (Expr.replaceFVars fP hP) →
        RFMemoOK fP mm (IndCtx.store s₂) →
        (pure ((rr, mm.insert h rr) : Handle × Std.HashMap Handle Handle) :
            AM σ (Handle × Std.HashMap Handle Handle)) s₂ = .ok (r', s₃) →
        PStep s₀ s₃ ∧ Store.decodeE (IndCtx.store s₃) r'.1 = some (Expr.replaceFVars fP hP) ∧
          RFMemoOK fP r'.2 (IndCtx.store s₃) := by
      intro s₂ s₃ rr mm r' hs hb hmm hz
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hz
      exact ⟨hs, hb, RFMemoOK.insert hmm (denote_ext' hd hs.ext) hb⟩
    have hit : ∀ {s₃ : σ} {r₀ : Handle} {r' : Handle × Std.HashMap Handle Handle},
        memo[h]? = some r₀ →
        (pure ((r₀, memo) : Handle × Std.HashMap Handle Handle) :
            AM σ (Handle × Std.HashMap Handle Handle)) s₀ = .ok (r', s₃) →
        PStep s₀ s₃ ∧ Store.decodeE (IndCtx.store s₃) r'.1 = some (Expr.replaceFVars fP hP) ∧
          RFMemoOK fP r'.2 (IndCtx.store s₃) := by
      intro s₃ r₀ r' hlk hz
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hz
      obtain ⟨e, he, hre⟩ := hm h r₀ hlk
      obtain rfl := Option.some.inj (hd.symm.trans he)
      exact ⟨PStep.refl hok, hre, hm⟩
    cases v
    case bvar j =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain rfl := denote_bvar_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, hd, hm⟩
    case sort u =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨l, rfl, _⟩ := denote_sort_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, hd, hm⟩
    case natLit l =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain rfl := denote_natLit_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, hd, hm⟩
    case strLit l =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨_, rfl, _⟩ := denote_strLit_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, hd, hm⟩
    case const n us =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨nm, ls, rfl, _, _⟩ := denote_const_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, hd, hm⟩
    case fvar k ty =>
      obtain ⟨t, rfl, _⟩ := denote_fvar_inv' hok.wf hw hd
      obtain ⟨hk, h2⟩ := AM.dunless_ok (AM.Never.fail _) h2
      rw [hok.ctx, Store.numIn_nil hk] at hd fin hit ⊢
      obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨p3, ho⟩ := hfm k s₀ s₂ o hok hF h3
      cases o with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
        refine ⟨p3, ?_, hm.ext p3.ext⟩
        have : fP k = none := ho
        simp only [Expr.replaceFVars, this, Option.getD_none]
        exact denote_ext' hd p3.ext
      | some a =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
        obtain ⟨b, hb, hab⟩ := ho
        refine ⟨p3, ?_, hm.ext p3.ext⟩
        simp only [Expr.replaceFVars, hb, Option.getD_some]
        exact hab
    case app f a =>
      obtain ⟨ef, ea, rfl, hf, ha⟩ := denote_app_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨a2, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo f ef _ _ (a2, m1) hok
          ⟨hF, hf, hm⟩ hc1
        obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
        obtain ⟨b2, m2⟩ := p2
        obtain ⟨hsB, hrB, hmB⟩ := ih m1 a ea _ _ (b2, m2) hsA.ok
          ⟨hF.ext hsA.ext, denote_ext' ha hsA.ext, hmA⟩ hc2
        obtain ⟨q, sc, hc3, hn3⟩ := AM.bind_ok hn2
        obtain ⟨hsC, hq⟩ := internAppE_run' hsB.ok (denote_ext' hrA hsB.ext) hrB hc3
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin ((hsA.trans hsB).trans hsC) (by rw [hq]; rfl) (hmB.ext hsC.ext) hz
    case lam ty b =>
      obtain ⟨et, eb, rfl, hty, hbd⟩ := denote_lam_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨a2, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo ty et _ _ (a2, m1) hok
          ⟨hF, hty, hm⟩ hc1
        obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
        obtain ⟨b2, m2⟩ := p2
        obtain ⟨hsB, hrB, hmB⟩ := ih m1 b eb _ _ (b2, m2) hsA.ok
          ⟨hF.ext hsA.ext, denote_ext' hbd hsA.ext, hmA⟩ hc2
        obtain ⟨q, sc, hc3, hn3⟩ := AM.bind_ok hn2
        obtain ⟨hsC, hq⟩ := internLamE_run' hsB.ok (denote_ext' hrA hsB.ext) hrB hc3
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin ((hsA.trans hsB).trans hsC) (by rw [hq]; rfl) (hmB.ext hsC.ext) hz
    case forallE ty b =>
      obtain ⟨et, eb, rfl, hty, hbd⟩ := denote_forallE_inv'_pw hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨a2, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo ty et _ _ (a2, m1) hok
          ⟨hF, hty, hm⟩ hc1
        obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
        obtain ⟨b2, m2⟩ := p2
        obtain ⟨hsB, hrB, hmB⟩ := ih m1 b eb _ _ (b2, m2) hsA.ok
          ⟨hF.ext hsA.ext, denote_ext' hbd hsA.ext, hmA⟩ hc2
        obtain ⟨q, sc, hc3, hn3⟩ := AM.bind_ok hn2
        obtain ⟨hsC, hq⟩ := internForallEE_run'_pw hsB.ok (denote_ext' hrA hsB.ext) hrB hc3
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin ((hsA.trans hsB).trans hsC) (by rw [hq]; rfl) (hmB.ext hsC.ext) hz
    case letE lt lv lb =>
      obtain ⟨et, ev, eb, rfl, hty, hval, hbd⟩ := denote_letE_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨a2, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo lt et _ _ (a2, m1) hok ⟨hF, hty, hm⟩ hc1
        obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
        obtain ⟨b2, m2⟩ := p2
        obtain ⟨hsB, hrB, hmB⟩ := ih m1 lv ev _ _ (b2, m2) hsA.ok
          ⟨hF.ext hsA.ext, denote_ext' hval hsA.ext, hmA⟩ hc2
        have hAB := hsA.trans hsB
        obtain ⟨p3, sc, hc3, hn3⟩ := AM.bind_ok hn2
        obtain ⟨c2, m3⟩ := p3
        obtain ⟨hsC, hrC, hmC⟩ := ih m2 lb eb _ _ (c2, m3) hsB.ok
          ⟨hF.ext hAB.ext, denote_ext' hbd hAB.ext, hmB⟩ hc3
        obtain ⟨q, sd, hc4, hn4⟩ := AM.bind_ok hn3
        obtain ⟨hsD, hq⟩ := internLetEE_run' hsC.ok (denote_ext' hrA (hsB.ext.trans hsC.ext))
          (denote_ext' hrB hsC.ext) hrC hc4
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn4
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin ((hAB.trans hsC).trans hsD) (by rw [hq]; rfl) (hmC.ext hsD.ext) hz
    case proj pn pk psub =>
      obtain ⟨nm, es, rfl, hn, hsub⟩ := denote_proj_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨a2, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo psub es _ _ (a2, m1) hok ⟨hF, hsub, hm⟩ hc1
        obtain ⟨q, sc, hc3, hn3⟩ := AM.bind_ok hn1
        obtain ⟨hsC, hq⟩ := internProjE_run' hsA.ok (denoteN_ext' hn hsA.ext) hrA hc3
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin (hsA.trans hsC) (by rw [hq]; rfl) (hmA.ext hsC.ext) hz

theorem replaceFVars_spec_of (f : Ind.FvMap) (fP : Nat → Option Expr)
    (hfm : FvMapAtSpec (σ := σ) f fP) (e : Handle) (eP : Expr) :
    PSpecP σ (fun st => FvMapRel st f fP ∧ Store.decodeE st e = some eP)
      (Ind.replaceFVars f e) (RE (Expr.replaceFVars fP eP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hF, hd⟩ := hp
  rw [Ind.replaceFVars] at hrun
  obtain ⟨q, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hstep, hr, _⟩ := replaceFVarsGo_spec_of f fP hfm Ind.coreWalkFuel ∅ e eP
    s₀ s₁ q hok ⟨hF, hd, RFMemoOK.empty⟩ h1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
  exact ⟨hstep, hr⟩

theorem mapM_RE_P {F : Handle → AM σ Handle} {G : Expr → Expr} (Q : Store → Prop)
    (hQ : ∀ {st st' : Store}, Store.Ext st st' → Q st → Q st')
    (hF : ∀ (e : Handle) (eP : Expr),
      PSpecP σ (fun st => Q st ∧ Store.decodeE st e = some eP) (F e) (RE (G eP))) :
    ∀ (xs : List Handle) (xsP : List Expr),
      PSpecP σ (fun st => Q st ∧ denoteEList st xs = some xsP) (xs.mapM F)
        (REL (xsP.map G)) := by
  intro xs
  induction xs with
  | nil =>
    intro xsP s₀ s' r hok hp hrun
    obtain ⟨_, h⟩ := hp
    simp only [denoteEList, Option.some.injEq] at h
    subst h
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons e es ih =>
    intro xsP s₀ s' r hok hp hrun
    obtain ⟨hq, h⟩ := hp
    simp only [denoteEList] at h
    cases he : Store.decodeE (IndCtx.store s₀) e with
    | none => rw [he] at h; simp at h
    | some eP =>
      cases hes : denoteEList (IndCtx.store s₀) es with
      | none => rw [he, hes] at h; simp at h
      | some esP =>
        rw [he, hes] at h
        obtain rfl := (Option.some.inj h).symm
        simp only [List.mapM_cons] at hrun
        obtain ⟨x, s1, k1, z1⟩ := AM.bind_ok hrun
        obtain ⟨p1, hx⟩ := hF e eP s₀ s1 x hok ⟨hq, he⟩ k1
        obtain ⟨xs', s2, k2, z2⟩ := AM.bind_ok z1
        obtain ⟨p2, hxs⟩ := ih esP s1 s2 xs' p1.ok
          ⟨hQ p1.ext hq, denoteEList_ext' p1.ext _ _ hes⟩ k2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
        refine ⟨p1.trans p2, ?_⟩
        show (x :: xs').mapM (IndCtx.store s').decodeE = some ((eP :: esP).map G)
        have hxs' : xs'.mapM (IndCtx.store s').decodeE = some (esP.map G) := hxs
        simp only [List.mapM_cons, List.map_cons, denote_ext' hx p2.ext, hxs',
          Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem dKey_inv {st : Store} {k : Ind.NestKey} {kP : ConLeche.NestKey}
    (h : dKey st k = some kP) :
    Store.decodeN st k.cname = some kP.cname ∧ Store.decodeLs st k.lvls = some kP.lvls ∧
      denoteEList st k.ds = some kP.ds := by
  simp only [dKey] at h
  cases h1 : Store.decodeN st k.cname with
  | none => rw [h1] at h; exact nomatch h
  | some c =>
  cases h2 : Store.decodeLs st k.lvls with
  | none => rw [h1, h2] at h; exact nomatch h
  | some us =>
  cases h3 : denoteEList st k.ds with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some ds =>
  rw [h1, h2, h3] at h
  obtain rfl := (Option.some.inj h).symm
  exact ⟨rfl, rfl, rfl⟩

theorem nestHoleImg_spec (ctx : Ind.NestCtx) (prog : List Ind.NestHole) :
    ∀ n, HoleImgSpec (σ := σ) ctx prog n := by
  intro n
  induction n with
  | zero =>
    intro i fnd ctxP progP s₀ s' r hok hp hrun
    obtain ⟨h1, h2, _⟩ := hp
    cases progP with
    | cons _ _ => simp [dProg] at h2
    | nil =>
    obtain ⟨namesP, lpsP, paramsP, sortP, _, rfl, hN, _, hPa, _, hLv, _⟩ := dCtx_inv h1
    have hlen := denoteNList_length' _ _ hN
    rw [Ind.nestHoleImg] at hrun
    dsimp only at hrun
    have hiff : ((decide (ctx.nP ≤ i) && decide (i < ctx.hiAt 0)) = true) ↔
        (ctx.nP ≤ i ∧ i < ctx.nP + namesP.length + 0) := by
      simp [Ind.NestCtx.hiAt, hlen]
    by_cases hc : (decide (ctx.nP ≤ i) && decide (i < ctx.hiAt 0)) = true
    · rw [ite_eq_left hc] at hrun
      obtain ⟨hlo, hhi⟩ := hiff.mp hc
      have hj : i - ctx.nP < ctx.names.length := by omega
      obtain ⟨nm, hnm, hn⟩ := denoteNList_getElem?' hN (i - ctx.nP) _
        (List.getElem?_eq_getElem hj)
      have hg : ctx.names.getD (i - ctx.nP) default = ctx.names[i - ctx.nP] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rw [hg] at hrun
      obtain ⟨hd, s1, k1, z1⟩ := AM.bind_ok hrun
      obtain ⟨p1, hhd⟩ := internConstE_run' hok hn hLv k1
      obtain ⟨q, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨p2, hq⟩ := mkAppN_run' ctx.params paramsP p1.ok hhd
        (denoteEList_ext' p1.ext _ _ hPa) k2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
      refine ⟨p1.trans p2, _, ?_, hq⟩
      have hgP : namesP.getD (i - ctx.nP) .anonymous = nm := by
        simp [List.getD_eq_getElem?_getD, hnm]
      simp only [ConLeche.nestHoleImg, ConLeche.NestCtx.hiAt, hgP]
      rw [ite_eq_left ⟨hlo, hhi⟩]
    · rw [ite_eq_right hc] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      refine ⟨PStep.refl hok, ?_⟩
      show ConLeche.nestHoleImg _ [] i = none
      simp only [ConLeche.nestHoleImg, ConLeche.NestCtx.hiAt]
      exact ite_eq_right (fun hh => hc (hiff.mpr hh))
  | succ n ih =>
    intro i fnd ctxP progP s₀ s' r hok hp hrun
    obtain ⟨h1, h2, h3⟩ := hp
    have hn : n < prog.length := by omega
    obtain ⟨hP, progP', rfl, hH, hprog', hlenP⟩ := dProg_take_succ hn h2
    obtain ⟨namesP, lpsP, paramsP, sortP, _, hctx, hN, _, _, _, _, _⟩ := dCtx_inv h1
    have hlen := denoteNList_length' _ _ hN
    rw [Ind.nestHoleImg] at hrun
    dsimp only at hrun
    have hiff : (i == ctx.hiAt n) = true ↔ i = ctxP.hiAt progP'.length := by
      subst hctx
      simp [Ind.NestCtx.hiAt, ConLeche.NestCtx.hiAt, hlen, hlenP]
    by_cases hc : (i == ctx.hiAt n) = true
    · rw [ite_eq_left hc] at hrun
      have hg : prog.getD n default = prog[n] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
      rw [hg] at hrun
      simp only [dHole, Option.map_eq_some_iff] at hH
      obtain ⟨kP, hk, rfl⟩ := hH
      obtain ⟨hcn, hcl, hcd⟩ := dKey_inv hk
      have hfm : FvMapAtSpec (.holeImg ctx prog n) (ConLeche.nestHoleImg ctxP progP') :=
        fvMapAt_spec_of _ _ (fun c p m heq => by cases heq; exact ih)
      obtain ⟨ds, s1, k1, z1⟩ := AM.bind_ok hrun
      obtain ⟨p1, hds⟩ := mapM_RE_P
        (fun st => FvMapRel st (.holeImg ctx prog n) (ConLeche.nestHoleImg ctxP progP'))
        (fun hx h => h.ext hx)
        (fun e eP => replaceFVars_spec_of _ _ hfm e eP) _ _ s₀ s1 ds hok
        ⟨⟨fnd, ctxP, progP', h1, hprog', by omega, rfl⟩, hcd⟩ k1
      obtain ⟨hd, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨p2, hhd⟩ := internConstE_run' p1.ok (denoteN_ext' hcn p1.ext)
        (denoteLs_ext' hcl p1.ext) k2
      obtain ⟨q, s3, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨p3, hq⟩ := mkAppN_run' ds _ p2.ok hhd (denoteEList_ext' p2.ext _ _ ((denoteEList_eq_mapM _ ds).trans hds)) k3
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
      refine ⟨(p1.trans p2).trans p3, _, ?_, hq⟩
      simp only [ConLeche.nestHoleImg]
      rw [ite_eq_left (hiff.mp hc)]
    · rw [ite_eq_right hc] at hrun
      obtain ⟨hs, hr⟩ := ih i fnd ctxP progP' s₀ s' r hok ⟨h1, hprog', by omega⟩ hrun
      refine ⟨hs, ?_⟩
      have heq : ConLeche.nestHoleImg ctxP (hP :: progP') i =
          ConLeche.nestHoleImg ctxP progP' i := by
        simp only [ConLeche.nestHoleImg]
        rw [ite_eq_right (fun hh => hc (hiff.mpr hh))]
      rw [heq]
      exact hr

theorem fvMapAt_spec (f : Ind.FvMap) (fP : Nat → Option Expr) : FvMapAtSpec (σ := σ) f fP :=
  fvMapAt_spec_of f fP (fun ctx prog n _ => nestHoleImg_spec ctx prog n)

theorem replaceFVars_spec (f : Ind.FvMap) (fP : Nat → Option Expr) (e : Handle)
    (eP : Expr) :
    PSpecP σ (fun st => FvMapRel st f fP ∧ Store.decodeE st e = some eP)
      (Ind.replaceFVars f e) (RE (Expr.replaceFVars fP eP)) :=
  replaceFVars_spec_of f fP (fvMapAt_spec f fP) e eP

abbrev RPh (p : ConLeche.Name × List Level) : Store → Handle × Handle → Prop :=
  fun st q => Store.decodeN st q.1 = some p.1 ∧ Store.decodeLs st q.2 = some p.2

theorem phApp?_spec (b : Nat) :
    ∀ (n : Nat), b + n ≤ 2 ^ 29 → ∀ (e : Handle) (eP : Expr),
    PSpec σ (fun st => Store.decodeE st e = some eP) (Ind.phApp? b e n)
      (ROp RPh (Expr.phApp? b eP n)) := by
  intro n
  induction n with
  | zero =>
    intro _ e eP s₀ s' r hok hd hrun
    simp only [Ind.phApp?] at hrun
    obtain ⟨t, s₁, ht, hrun⟩ := AM.bind_ok hrun
    obtain ⟨hs1, rfl⟩ := tagOf_run'_pw hok.wf hd ht
    subst s₁
    by_cases htg : (exprTag' eP == ETag.const) = true
    · rw [ite_eq_left htg] at hrun
      obtain ⟨nm, ls, rfl⟩ : ∃ nm ls, eP = .const nm ls := by
        cases eP <;> first | exact ⟨_, _, rfl⟩ | (simp [exprTag'] at htg)
      obtain ⟨c, us, hw, -, -, hn, hls⟩ := decodeE_const_inv hd
      obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
      obtain ⟨hs1, ho⟩ := viewConst_run' hw h1
      subst s₁
      subst ho
      dsimp only at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨PStep.refl hok, (nm, ls), rfl, hn, hls⟩
    · rw [ite_eq_right htg] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      refine ⟨PStep.refl hok, ?_⟩
      show Expr.phApp? b eP 0 = none
      cases eP with
      | const c us => exact absurd rfl htg
      | _ => simp [Expr.phApp?]
  | succ n ih =>
    intro hbn e eP s₀ s' r hok hd hrun
    simp only [Ind.phApp?] at hrun
    obtain ⟨t, s₁, ht, hrun⟩ := AM.bind_ok hrun
    obtain ⟨hs1, rfl⟩ := tagOf_run'_pw hok.wf hd ht
    subst s₁
    by_cases htg : (exprTag' eP == ETag.app) = true
    · rw [ite_eq_left htg] at hrun
      obtain ⟨fP, aP, rfl⟩ : ∃ fP aP, eP = .app fP aP := by
        cases eP <;> first | exact ⟨_, _, rfl⟩ | (simp [exprTag'] at htg)
      obtain ⟨f, a, hw, -, -, hf, ha⟩ := decodeE_app_inv hd
      obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
      obtain ⟨hs1, ho⟩ := viewApp_run' hw h1
      subst s₁
      subst ho
      dsimp only at h2
      obtain ⟨t2, s₂, ht2, h2⟩ := AM.bind_ok h2
      obtain ⟨hs2, rfl⟩ := tagOf_run'_pw hok.wf ha ht2
      subst s₂
      by_cases hta : (exprTag' aP == ETag.fvar) = true
      · rw [ite_eq_left hta] at h2
        obtain ⟨j, tP, rfl⟩ : ∃ j tP, aP = .fvar j tP := by
          cases aP <;> first | exact ⟨_, _, rfl⟩ | (simp [exprTag'] at hta)
        obtain ⟨k, ty, hjk, hwa, -, -⟩ := decodeE_fvar_inv ha
        have hiff : k = b + n ↔ j = b + n := by
          rw [hjk]; exact (numIn_eq_iff hok.ctx (by omega)).symm
        obtain ⟨o2, s₂, h3, h4⟩ := AM.bind_ok h2
        obtain ⟨hs2, ho2⟩ := viewFVarIdx_run' hwa h3
        subst s₂
        subst ho2
        dsimp only at h4
        by_cases hj : (k == b + n) = true
        · rw [ite_eq_left hj] at h4
          have hj' : j = b + n := hiff.mp (by simpa using hj)
          have heq : Expr.phApp? b (.app fP (.fvar j tP)) (n + 1) = Expr.phApp? b fP n := by
            simp [Expr.phApp?, hj']
          rw [heq]
          exact ih (by omega) f fP s₀ s' r hok hf h4
        · rw [ite_eq_right hj] at h4
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
          refine ⟨PStep.refl hok, ?_⟩
          show Expr.phApp? b (.app fP (.fvar j tP)) (n + 1) = none
          have hj' : ¬ j = b + n := fun hc => (by simpa using hj : ¬ k = b + n) (hiff.mpr hc)
          simp [Expr.phApp?, hj']
      · rw [ite_eq_right hta] at h2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
        refine ⟨PStep.refl hok, ?_⟩
        show Expr.phApp? b (.app fP aP) (n + 1) = none
        cases aP with
        | fvar j t => exact absurd rfl hta
        | _ => rfl
    · rw [ite_eq_right htg] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      refine ⟨PStep.refl hok, ?_⟩
      show Expr.phApp? b eP (n + 1) = none
      cases eP with
      | app f a => exact absurd rfl htg
      | _ => rfl

theorem nestCanonSub_spec (names : List Handle) (namesP : List ConLeche.Name)
    (us : Handle) (usP : List Level) (n : Nat) (c : Handle) (cP : ConLeche.Name)
    (v : Handle) (vP : List Level) :
    PSpecP σ (fun st => denoteNList st names = some namesP ∧
        Store.decodeLs st us = some usP ∧ Store.decodeN st c = some cP ∧
        Store.decodeLs st v = some vP)
      (Ind.nestCanonSub names us n c v)
      (ROp RE (ConLeche.nestCanonSub namesP usP n cP vP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hN, hU, hC, hV⟩ := hp
  simp only [Ind.nestCanonSub] at hrun
  have hbv := beq_lshandle_eq' hok.wf hV hU
  have hfi := findIdx_handle_eq' hok.wf hC hN
  by_cases hb : (v == us) = true
  · rw [ite_eq_left hb] at hrun
    have hbP : (vP == usP) = true := by rw [← hbv]; exact hb
    cases hm : names.findIdx? (· == c) with
    | none =>
      rw [hm] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      refine ⟨PStep.refl hok, ?_⟩
      show ConLeche.nestCanonSub namesP usP n cP vP = none
      simp only [ConLeche.nestCanonSub, hbP, ite_true, ← hfi, hm, Option.map_none]
    | some m =>
      rw [hm] at hrun
      dsimp only at hrun
      obtain ⟨z, s1, k1, z1⟩ := AM.bind_ok hrun
      obtain ⟨p1, hz⟩ := zeroLevel_run' hok k1
      obtain ⟨so, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨p2, hso⟩ := internSortE_run' p1.ok hz k2
      obtain ⟨q, s3, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨p3, hq⟩ := internFVarE_run' p2.ok hso k3
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
      refine ⟨(p1.trans p2).trans p3, _, ?_, hq⟩
      simp only [ConLeche.nestCanonSub, hbP, ite_true, ← hfi, hm, Option.map_some]
  · rw [ite_eq_right hb] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨PStep.refl hok, ?_⟩
    have hbP : ¬ (vP == usP) = true := by rw [← hbv]; exact hb
    show ConLeche.nestCanonSub namesP usP n cP vP = none
    simp [ConLeche.nestCanonSub, hbP]

theorem appHole?_spec (names : List Handle) (namesP : List ConLeche.Name)
    (us : Handle) (usP : List Level) (b n : Nat) (hbn : b + n ≤ 2 ^ 29) (e : Handle) (eP : Expr) :
    PSpecP σ (fun st => denoteNList st names = some namesP ∧
        Store.decodeLs st us = some usP ∧ Store.decodeE st e = some eP)
      (Ind.appHole? names us b n e)
      (ROp RE (Expr.appHole? (ConLeche.nestCanonSub namesP usP n) b n eP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hN, hU, hd⟩ := hp
  simp only [Ind.appHole?] at hrun
  obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, ho⟩ := phApp?_spec b n hbn e eP s₀ s₁ o hok hd h1
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    refine ⟨p1, ?_⟩
    have : Expr.phApp? b eP n = none := ho
    show Expr.appHole? _ b n eP = none
    simp only [Expr.appHole?, this, Option.bind_none]
  | some q =>
    obtain ⟨c, v⟩ := q
    obtain ⟨⟨cP, vP⟩, hph, hc, hv⟩ := ho
    dsimp only at h2
    obtain ⟨p2, hr⟩ := nestCanonSub_spec names namesP us usP n c cP v vP s₁ s' r p1.ok
      ⟨denoteNListE_ext' p1.ext _ _ hN, denoteLs_ext' hU p1.ext, hc, hv⟩ h2
    refine ⟨p1.trans p2, ?_⟩
    have heq : Expr.appHole? (ConLeche.nestCanonSub namesP usP n) b n eP =
        ConLeche.nestCanonSub namesP usP n cP vP := by
      simp only [Expr.appHole?, hph, Option.bind_some]
    rw [heq]
    exact hr

def RAMemoOK (F : ConLeche.Name → List Level → Option Expr) (b n : Nat)
    (tbl : Std.HashMap Handle Handle) (st : Store) : Prop :=
  ∀ (k v : Handle), tbl[k]? = some v →
    ∃ e, Store.decodeE st k = some e ∧ Store.decodeE st v = some (Expr.replaceApps F b n e)

theorem RAMemoOK.empty {F : ConLeche.Name → List Level → Option Expr} {b n : Nat}
    {st : Store} : RAMemoOK F b n ∅ st := by
  intro k v h; simp at h

theorem RAMemoOK.ext {F : ConLeche.Name → List Level → Option Expr} {b n : Nat}
    {tbl : Std.HashMap Handle Handle} {st st' : Store} (hx : Store.Ext st st')
    (h : RAMemoOK F b n tbl st) : RAMemoOK F b n tbl st' := by
  intro k v hk
  obtain ⟨e, h1, h2⟩ := h k v hk
  exact ⟨e, denote_ext' h1 hx, denote_ext' h2 hx⟩

theorem RAMemoOK.insert {F : ConLeche.Name → List Level → Option Expr} {b n : Nat}
    {tbl : Std.HashMap Handle Handle} {st : Store} (hm : RAMemoOK F b n tbl st)
    {h r : Handle} {hP : Expr} (hd : Store.decodeE st h = some hP)
    (hr : Store.decodeE st r = some (Expr.replaceApps F b n hP)) :
    RAMemoOK F b n (tbl.insert h r) st := by
  intro k v hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq
    cases hk
    rw [← eq_of_beq hbeq]
    exact ⟨hP, hd, hr⟩
  · exact hm k v hk

theorem replaceAppsGo_spec (names : List Handle) (namesP : List ConLeche.Name)
    (us : Handle) (usP : List Level) (b n : Nat) (hbn : b + n ≤ 2 ^ 29) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle) (hP : Expr),
    PSpecP σ (fun st => denoteNList st names = some namesP ∧
        Store.decodeLs st us = some usP ∧ Store.decodeE st h = some hP ∧
        RAMemoOK (ConLeche.nestCanonSub namesP usP n) b n memo st)
      (Ind.replaceAppsGo names us b n memo fuel h)
      (fun st r => Store.decodeE st r.1 =
          some (Expr.replaceApps (ConLeche.nestCanonSub namesP usP n) b n hP) ∧
        RAMemoOK (ConLeche.nestCanonSub namesP usP n) b n r.2 st) := by
  intro fuel
  induction fuel with
  | zero =>
    intro memo h hP s₀ s' r hok _ hrun
    simp only [Ind.replaceAppsGo] at hrun
    exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro memo h hP s₀ s' r hok hp hrun
    obtain ⟨hN, hU, hd, hm⟩ := hp
    simp only [Ind.replaceAppsGo] at hrun
    obtain ⟨v, s₁, hv, h2⟩ := AM.bind_ok hrun
    obtain ⟨hv0, hw⟩ := view_run' hv
    rw [hv0] at h2
    have fin : ∀ {s₂ s₃ : σ} {rr : Handle} {mm : Std.HashMap Handle Handle}
        {r' : Handle × Std.HashMap Handle Handle},
        PStep s₀ s₂ →
        Store.decodeE (IndCtx.store s₂) rr =
          some (Expr.replaceApps (ConLeche.nestCanonSub namesP usP n) b n hP) →
        RAMemoOK (ConLeche.nestCanonSub namesP usP n) b n mm (IndCtx.store s₂) →
        (pure ((rr, mm.insert h rr) : Handle × Std.HashMap Handle Handle) :
            AM σ (Handle × Std.HashMap Handle Handle)) s₂ = .ok (r', s₃) →
        PStep s₀ s₃ ∧ Store.decodeE (IndCtx.store s₃) r'.1 =
          some (Expr.replaceApps (ConLeche.nestCanonSub namesP usP n) b n hP) ∧
          RAMemoOK (ConLeche.nestCanonSub namesP usP n) b n r'.2 (IndCtx.store s₃) := by
      intro s₂ s₃ rr mm r' hs hb hmm hz
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hz
      exact ⟨hs, hb, RAMemoOK.insert hmm (denote_ext' hd hs.ext) hb⟩
    have hit : ∀ {s₃ : σ} {r₀ : Handle} {r' : Handle × Std.HashMap Handle Handle},
        memo[h]? = some r₀ →
        (pure ((r₀, memo) : Handle × Std.HashMap Handle Handle) :
            AM σ (Handle × Std.HashMap Handle Handle)) s₀ = .ok (r', s₃) →
        PStep s₀ s₃ ∧ Store.decodeE (IndCtx.store s₃) r'.1 =
          some (Expr.replaceApps (ConLeche.nestCanonSub namesP usP n) b n hP) ∧
          RAMemoOK (ConLeche.nestCanonSub namesP usP n) b n r'.2 (IndCtx.store s₃) := by
      intro s₃ r₀ r' hlk hz
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hz
      obtain ⟨e, he, hre⟩ := hm h r₀ hlk
      obtain rfl := Option.some.inj (hd.symm.trans he)
      exact ⟨PStep.refl hok, hre, hm⟩
    cases v
    case bvar j =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain rfl := denote_bvar_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, hd, hm⟩
    case sort u =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨l, rfl, _⟩ := denote_sort_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, hd, hm⟩
    case natLit l =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain rfl := denote_natLit_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, hd, hm⟩
    case strLit l =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨_, rfl, _⟩ := denote_strLit_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, hd, hm⟩
    case fvar k ty =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨t, rfl, _⟩ := denote_fvar_inv' hok.wf hw hd
      exact ⟨PStep.refl hok, hd, hm⟩
    case const c us' =>
      obtain ⟨nm, ls, rfl, _, _⟩ := denote_const_inv' hok.wf hw hd
      obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨p3, ho⟩ := appHole?_spec names namesP us usP b n hbn h _ s₀ s₂ o hok
        ⟨hN, hU, hd⟩ h3
      cases o with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
        refine ⟨p3, ?_, hm.ext p3.ext⟩
        have : Expr.appHole? (ConLeche.nestCanonSub namesP usP n) b n (.const nm ls) = none := ho
        simp only [Expr.replaceApps, this, Option.getD_none]
        exact denote_ext' hd p3.ext
      | some a =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
        obtain ⟨bq, hb, hab⟩ := ho
        refine ⟨p3, ?_, hm.ext p3.ext⟩
        simp only [Expr.replaceApps, hb, Option.getD_some]
        exact hab
    case app f a =>
      obtain ⟨ef, ea, rfl, hf, ha⟩ := denote_app_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
        obtain ⟨p3, ho⟩ := appHole?_spec names namesP us usP b n hbn h _ s₀ s₂ o hok
          ⟨hN, hU, hd⟩ h3
        cases o with
        | some q =>
          obtain ⟨bq, hb, hab⟩ := ho
          dsimp only at h4
          obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok h4
          obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
          exact fin p3 (by simp only [Expr.replaceApps, hb, Option.getD_some]; exact hab)
            (hm.ext p3.ext) hz
        | none =>
          have hnone : Expr.appHole? (ConLeche.nestCanonSub namesP usP n) b n
              (.app ef ea) = none := ho
          dsimp only at h4
          obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h4
          obtain ⟨a2, m1⟩ := p1
          obtain ⟨hsA, hrA, hmA⟩ := ih memo f ef _ _ (a2, m1) p3.ok
            ⟨denoteNListE_ext' p3.ext _ _ hN, denoteLs_ext' hU p3.ext, denote_ext' hf p3.ext,
             hm.ext p3.ext⟩ hc1
          have h3A := p3.trans hsA
          obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
          obtain ⟨b2, m2⟩ := p2
          obtain ⟨hsB, hrB, hmB⟩ := ih m1 a ea _ _ (b2, m2) hsA.ok
            ⟨denoteNListE_ext' h3A.ext _ _ hN, denoteLs_ext' hU h3A.ext,
             denote_ext' ha h3A.ext, hmA⟩ hc2
          obtain ⟨q, sc, hc3, hn3⟩ := AM.bind_ok hn2
          obtain ⟨hsC, hq⟩ := internAppE_run' hsB.ok (denote_ext' hrA hsB.ext) hrB hc3
          obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn3
          obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
          exact fin ((h3A.trans hsB).trans hsC)
            (by rw [hq]; simp only [Expr.replaceApps, hnone, Option.getD_none])
            (hmB.ext hsC.ext) hz
    case lam ty bd =>
      obtain ⟨et, eb, rfl, hty, hbd⟩ := denote_lam_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨a2, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo ty et _ _ (a2, m1) hok
          ⟨hN, hU, hty, hm⟩ hc1
        obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
        obtain ⟨b2, m2⟩ := p2
        obtain ⟨hsB, hrB, hmB⟩ := ih m1 bd eb _ _ (b2, m2) hsA.ok
          ⟨denoteNListE_ext' hsA.ext _ _ hN, denoteLs_ext' hU hsA.ext, denote_ext' hbd hsA.ext,
           hmA⟩ hc2
        obtain ⟨q, sc, hc3, hn3⟩ := AM.bind_ok hn2
        obtain ⟨hsC, hq⟩ := internLamE_run' hsB.ok (denote_ext' hrA hsB.ext) hrB hc3
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin ((hsA.trans hsB).trans hsC) (by rw [hq]; rfl) (hmB.ext hsC.ext) hz
    case forallE ty bd =>
      obtain ⟨et, eb, rfl, hty, hbd⟩ := denote_forallE_inv'_pw hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨a2, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo ty et _ _ (a2, m1) hok
          ⟨hN, hU, hty, hm⟩ hc1
        obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
        obtain ⟨b2, m2⟩ := p2
        obtain ⟨hsB, hrB, hmB⟩ := ih m1 bd eb _ _ (b2, m2) hsA.ok
          ⟨denoteNListE_ext' hsA.ext _ _ hN, denoteLs_ext' hU hsA.ext, denote_ext' hbd hsA.ext,
           hmA⟩ hc2
        obtain ⟨q, sc, hc3, hn3⟩ := AM.bind_ok hn2
        obtain ⟨hsC, hq⟩ := internForallEE_run'_pw hsB.ok (denote_ext' hrA hsB.ext) hrB hc3
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin ((hsA.trans hsB).trans hsC) (by rw [hq]; rfl) (hmB.ext hsC.ext) hz
    case letE lt lv lb =>
      obtain ⟨et, ev, eb, rfl, hty, hval, hbd⟩ := denote_letE_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨a2, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo lt et _ _ (a2, m1) hok
          ⟨hN, hU, hty, hm⟩ hc1
        obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
        obtain ⟨b2, m2⟩ := p2
        obtain ⟨hsB, hrB, hmB⟩ := ih m1 lv ev _ _ (b2, m2) hsA.ok
          ⟨denoteNListE_ext' hsA.ext _ _ hN, denoteLs_ext' hU hsA.ext,
           denote_ext' hval hsA.ext, hmA⟩ hc2
        have hAB := hsA.trans hsB
        obtain ⟨p3, sc, hc3, hn3⟩ := AM.bind_ok hn2
        obtain ⟨c2, m3⟩ := p3
        obtain ⟨hsC, hrC, hmC⟩ := ih m2 lb eb _ _ (c2, m3) hsB.ok
          ⟨denoteNListE_ext' hAB.ext _ _ hN, denoteLs_ext' hU hAB.ext,
           denote_ext' hbd hAB.ext, hmB⟩ hc3
        obtain ⟨q, sd, hc4, hn4⟩ := AM.bind_ok hn3
        obtain ⟨hsD, hq⟩ := internLetEE_run' hsC.ok (denote_ext' hrA (hsB.ext.trans hsC.ext))
          (denote_ext' hrB hsC.ext) hrC hc4
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn4
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin ((hAB.trans hsC).trans hsD) (by rw [hq]; rfl) (hmC.ext hsD.ext) hz
    case proj pn pk psub =>
      obtain ⟨nm, es, rfl, hn, hsub⟩ := denote_proj_inv' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨a2, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo psub es _ _ (a2, m1) hok
          ⟨hN, hU, hsub, hm⟩ hc1
        obtain ⟨q, sc, hc3, hn3⟩ := AM.bind_ok hn1
        obtain ⟨hsC, hq⟩ := internProjE_run' hsA.ok (denoteN_ext' hn hsA.ext) hrA hc3
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin (hsA.trans hsC) (by rw [hq]; rfl) (hmA.ext hsC.ext) hz

theorem replaceApps_spec (names : List Handle) (namesP : List ConLeche.Name)
    (us : Handle) (usP : List Level) (b n : Nat) (hbn : b + n ≤ 2 ^ 29) (e : Handle) (eP : Expr) :
    PSpecP σ (fun st => denoteNList st names = some namesP ∧
        Store.decodeLs st us = some usP ∧ Store.decodeE st e = some eP)
      (Ind.replaceApps names us b n e)
      (RE (Expr.replaceApps (ConLeche.nestCanonSub namesP usP n) b n eP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hN, hU, hd⟩ := hp
  simp only [Ind.replaceApps] at hrun
  obtain ⟨q, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hstep, hr, _⟩ := replaceAppsGo_spec names namesP us usP b n hbn Ind.coreWalkFuel
    ∅ e eP s₀ s₁ q hok ⟨hN, hU, hd, RAMemoOK.empty⟩ h1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
  exact ⟨hstep, hr⟩

theorem nestPhs_go :
    ∀ (l : List Nat),
    PSpecP σ PT (l.mapM fun i => do
        let z ← Ind.zeroLevel
        let s ← internSortE z
        internFVarE i s)
      (fun st r => REL (l.map fun i => Expr.fvar i (.sort .zero)) st r ∧ ∀ i ∈ l, i < 2 ^ 29) := by
  intro l
  induction l with
  | nil =>
    intro s₀ s' r hok _ hrun
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl, fun _ h => nomatch h⟩
  | cons i is ih =>
    intro s₀ s' r hok _ hrun
    simp only [List.mapM_cons] at hrun
    obtain ⟨x, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨z, t1, j1, y1⟩ := AM.bind_ok k1
    obtain ⟨q1, hz⟩ := zeroLevel_run' hok j1
    obtain ⟨so, t2, j2, y2⟩ := AM.bind_ok y1
    obtain ⟨q2, hso⟩ := internSortE_run' q1.ok hz j2
    obtain ⟨q3, hx⟩ := internFVarE_run' q2.ok hso y2
    have p1 := (q1.trans q2).trans q3
    obtain ⟨xs', s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hxs, hlow⟩ := ih s1 s2 xs' p1.ok trivial k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1.trans p2, ?_, fun j hj => ?_⟩
    rotate_left
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact (internFVarE_inv y2).1
      · exact hlow j hj
    show (x :: xs').mapM (IndCtx.store s').decodeE =
      some ((i :: is).map fun i => Expr.fvar i (.sort .zero))
    have hxs' : xs'.mapM (IndCtx.store s').decodeE =
      some (is.map fun i => Expr.fvar i (.sort .zero)) := hxs
    simp only [List.mapM_cons, List.map_cons, denote_ext' hx p2.ext, hxs',
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem nestPhs_spec (n : Nat) :
    PSpecP σ PT (Ind.nestPhs n) (fun st r => REL (ConLeche.nestPhs n) st r ∧ n ≤ 2 ^ 29) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨p, h, hlow⟩ := nestPhs_go (List.range n) s₀ s' r hok hp hrun
  refine ⟨p, h, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · have := hlow (n - 1) (List.mem_range.mpr (by omega))
    omega

/-! ## The list and record helpers, related -/

theorem hiAt_eq {st : Store} {fnd : ConLeche.Name → Option ConstantInfo}
    {ctx : Ind.NestCtx} {ctxP : ConLeche.NestCtx} (h : dCtx st fnd ctx = some ctxP)
    (nf : Nat) : ctx.hiAt nf = ctxP.hiAt nf := by
  obtain ⟨namesP, _, _, _, _, rfl, hN, _⟩ := dCtx_inv h
  simp only [Ind.NestCtx.hiAt, ConLeche.NestCtx.hiAt, denoteNList_length' _ _ hN]

theorem rootHoles_denote {st : Store} {fnd : ConLeche.Name → Option ConstantInfo}
    {ctx : Ind.NestCtx} {ctxP : ConLeche.NestCtx} (h : dCtx st fnd ctx = some ctxP) :
    ctx.rootHoles.mapM (dHole st) = some ctxP.rootHoles := by
  obtain ⟨namesP, lpsP, paramsP, _, _, rfl, hN, _, hPa, _, hLv, _⟩ := dCtx_inv h
  simp only [Ind.NestCtx.rootHoles, ConLeche.NestCtx.rootHoles]
  clear h
  generalize ctx.nIdxs = ns
  generalize ctx.names = names at hN ⊢
  induction names generalizing namesP ns with
  | nil =>
    simp only [denoteNList, Option.some.injEq] at hN
    subst hN; rfl
  | cons a as ih =>
    simp only [denoteNList] at hN
    cases ha : Store.decodeN st a with
    | none => rw [ha] at hN; simp at hN
    | some x =>
      cases has : denoteNList st as with
      | none => rw [ha, has] at hN; simp at hN
      | some xs =>
        rw [ha, has] at hN
        obtain rfl := Option.some.inj hN
        have hgd : ∀ i, ns.getD (i + 1) 0 = ns.tail.getD i 0 := by
          intro i; cases ns <;> simp
        simp only [List.mapIdx_cons, List.mapM_cons, hgd, ih xs ns.tail has, dHole, dKey, ha,
          hLv, hPa, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.map_some]

theorem mapM_option_getElem? {α β : Type} {f : α → Option β} {st : Store} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ (j : Nat),
      ROp (fun y (_ : Store) x => f x = some y) ys[j]? st xs[j]? := by
  intro xs
  induction xs with
  | nil =>
    intro ys h j
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    show ([] : List β)[j]? = none
    simp
  | cons x xs ih =>
    intro ys h j
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hx : f x with
    | none => rw [hx] at h; simp at h
    | some y =>
      rw [hx] at h
      cases hxs : xs.mapM f with
      | none => rw [hxs] at h; simp at h
      | some zs =>
        rw [hxs] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        cases j with
        | zero => exact ⟨y, rfl, hx⟩
        | succ j =>
          simp only [List.getElem?_cons_succ]
          exact ih hxs j

theorem nestHoleAt_rel {st : Store} {fnd : ConLeche.Name → Option ConstantInfo}
    {ctx : Ind.NestCtx} {ctxP : ConLeche.NestCtx} {prog : List Ind.NestHole}
    {progP : List ConLeche.NestHole} (hc : dCtx st fnd ctx = some ctxP)
    (hp : dProg st prog = some progP) (i : Nat) :
    ROp (fun hP (st : Store) h => dHole st h = some hP)
      (ConLeche.nestHoleAt ctxP progP i) st (Ind.nestHoleAt ctx prog i) := by
  have hnP : ctx.nP = ctxP.nP := by
    obtain ⟨_, _, _, _, _, rfl, _⟩ := dCtx_inv hc; rfl
  simp only [dProg, Option.map_eq_some_iff] at hp
  obtain ⟨ys, hys, rfl⟩ := hp
  have hall : (ctx.rootHoles ++ prog).mapM (dHole st) =
      some (ctxP.rootHoles ++ ys.reverse.reverse) := by
    rw [List.mapM_append, rootHoles_denote hc, hys, List.reverse_reverse]
    simp
  simp only [Ind.nestHoleAt, ConLeche.nestHoleAt, hnP]
  split
  · have key := mapM_option_getElem? (st := st) hall (i - ctxP.nP)
    cases hx : (ctx.rootHoles ++ prog)[i - ctxP.nP]? with
    | none =>
      rw [hx] at key
      have k2 : (ctxP.rootHoles ++ ys.reverse.reverse)[i - ctxP.nP]? = none := key
      exact k2
    | some a =>
      rw [hx] at key
      obtain ⟨b, hb, hd⟩ := key
      exact ⟨b, hb, hd⟩
  · rfl

theorem beq_key_eq {st : Store} (hwf : Store.WF st) {k₁ k₂ : Ind.NestKey}
    {a b : ConLeche.NestKey} (h₁ : dKey st k₁ = some a) (h₂ : dKey st k₂ = some b) :
    (k₁ == k₂) = (a == b) := by
  obtain ⟨c1, l1, d1⟩ := dKey_inv h₁
  obtain ⟨c2, l2, d2⟩ := dKey_inv h₂
  have e1 := beq_handle_eq' hwf c1 c2
  have e2 := beq_lshandle_eq' hwf l1 l2
  have e3 := beq_of_denoteEList' hwf d1 d2
  obtain ⟨kc1, kl1, kd1⟩ := k₁
  obtain ⟨kc2, kl2, kd2⟩ := k₂
  obtain ⟨ac, al, ad⟩ := a
  obtain ⟨bc, bl, bd⟩ := b
  simp only at e1 e2 e3
  have hl : ((⟨kc1, kl1, kd1⟩ : Ind.NestKey) == ⟨kc2, kl2, kd2⟩) =
      (kc1 == kc2 && (kl1 == kl2 && kd1 == kd2)) := rfl
  rw [hl, e1, e2, e3]
  apply Bool.eq_iff_iff.mpr
  simp [ConLeche.NestKey.mk.injEq]

theorem contains_key_eq {st : Store} (hwf : Store.WF st) {k : Ind.NestKey}
    {kP : ConLeche.NestKey} (hk : dKey st k = some kP) :
    ∀ {ks : List Ind.NestKey} {ksP : List ConLeche.NestKey},
      ks.mapM (dKey st) = some ksP → ks.contains k = ksP.contains kP := by
  intro ks
  induction ks with
  | nil =>
    intro ksP h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | cons a as ih =>
    intro ksP h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases ha : dKey st a with
    | none => rw [ha] at h; simp at h
    | some x =>
      rw [ha] at h
      cases has : as.mapM (dKey st) with
      | none => rw [has] at h; simp at h
      | some xs =>
        rw [has] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [List.contains_cons, beq_key_eq hwf hk ha, ih has]

theorem nestAcceptGroup_denote {st : Store} (hwf : Store.WF st) {us : Handle}
    {usP : List Level} {ds : List Handle} {dsP : List Expr}
    (hus : Store.decodeLs st us = some usP) (hds : denoteEList st ds = some dsP) :
    ∀ (grp : List (Handle × Handle)) (grpP : List (ConLeche.Name × Expr))
      (keys : Array Ind.NestKey) (keysP : Array ConLeche.NestKey),
      denoteNList st (grp.map Prod.fst) = some (grpP.map Prod.fst) →
      keys.toList.mapM (dKey st) = some keysP.toList →
      (Ind.nestAcceptGroup us ds grp keys).toList.mapM (dKey st) =
        some (ConLeche.nestAcceptGroup usP dsP grpP keysP).toList := by
  intro grp
  induction grp with
  | nil =>
    intro grpP keys keysP hg hk
    cases grpP with
    | nil => exact hk
    | cons _ _ => simp [denoteNList] at hg
  | cons g gs ih =>
    intro grpP keys keysP hg hk
    obtain ⟨c, x⟩ := g
    cases grpP with
    | nil =>
      simp only [List.map_cons, List.map_nil, denoteNList] at hg
      split at hg <;> simp at hg
    | cons gP gsP =>
      obtain ⟨cP, xP⟩ := gP
      simp only [List.map_cons, denoteNList] at hg
      cases hc : Store.decodeN st c with
      | none => rw [hc] at hg; simp at hg
      | some c' =>
        cases hr : denoteNList st (gs.map Prod.fst) with
        | none => rw [hc, hr] at hg; simp at hg
        | some r' =>
          rw [hc, hr] at hg
          obtain ⟨rfl, hr'⟩ := List.cons.inj (Option.some.inj hg)
          rw [hr'] at hr
          have hkey : dKey st ⟨c, us, ds⟩ = some ⟨c', usP, dsP⟩ := by
            simp only [dKey, hc, hus, hds, Option.bind_eq_bind, Option.bind_some,
              Option.pure_def]
          have hcont : keys.contains ⟨c, us, ds⟩ = keysP.contains ⟨c', usP, dsP⟩ := by
            rw [← Array.contains_toList, ← Array.contains_toList]
            exact contains_key_eq hwf hkey hk
          simp only [Ind.nestAcceptGroup, ConLeche.nestAcceptGroup]
          by_cases hin : keys.contains ⟨c, us, ds⟩ = true
          · have hinP : keysP.contains ⟨c', usP, dsP⟩ = true := by rw [← hcont]; exact hin
            rw [ite_eq_left hin, ite_eq_left hinP]
            exact ih gsP keys keysP hr hk
          · have hinP : ¬ keysP.contains ⟨c', usP, dsP⟩ = true := by rw [← hcont]; exact hin
            rw [ite_eq_right hin, ite_eq_right hinP]
            refine ih gsP _ _ hr ?_
            rw [Array.toList_push, Array.toList_push, List.mapM_append, hk]
            simp only [List.mapM_cons, List.mapM_nil, hkey, Option.bind_eq_bind,
              Option.pure_def, Option.bind_some]

end ConLecheX86.Link.Ind
