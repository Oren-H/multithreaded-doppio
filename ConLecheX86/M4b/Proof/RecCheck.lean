-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4b.Proof.Rel
public import ConLecheX86.M4b.Proof.PosWalks
public import ConLecheX86.M4b.Proof.StructParts
public import ConLecheX86.M4b.Proof.FieldTele
public import ConLecheX86.M4b.Proof.SumInstall
public import ConLecheX86.M4b.Proof.BlockShape
public import ConLecheX86.M4b.Proof.Positivity
public import ConLeche.Verify.Inductives.RecCheckScope
public import ConLeche.Verify.Cached.TargetRecC
public import ConLeche.Verify.Cached.IndWalksC
public import ConLeche.Verify.Cached.OpsC
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.NewText
public import ConLecheX86.M4b.Proof.Compat
public import ConLecheX86.M3a.Inst1Link
public import ConLecheX86.M3a.AbstractLink

@[expose] public section

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}

section BaseRC

def exprTag_rc' : Expr → Ind.ETag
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

theorem getStore_run_rc' {s s' : σ} {st : Store}
    (h : (Ind.getStore : AM σ Store) s = .ok (st, s')) : st = IndCtx.store s ∧ s' = s := by
  have he : ((IndCtx.store s, s) : Store × σ) = (st, s') := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem view_run_rc' {s s' : σ} {h : Handle} {v : NodeE}
    (hrun : (Ind.view h : AM σ NodeE) s = .ok (v, s')) :
    s' = s ∧ (IndCtx.store s).viewE? h = some v := by
  unfold Ind.view at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_rc' hg
  subst s₁
  cases hw : (IndCtx.store s).viewE? h with
  | none => rw [hw] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hw] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

theorem failDanglingE_ok_rc' {α : Type} {r : α} {s s' : σ}
    (h : (Ind.failDanglingE : AM σ α) s = .ok (r, s')) : False :=
  AM.fail_ok h

theorem viewConst_run_rc' {s s' : σ} {h : Handle} {v : NodeE} {r : Option (Handle × Handle)}
    (hv : (IndCtx.store s).viewE? h = some v)
    (hrun : (Ind.viewConst h : AM σ (Option (Handle × Handle))) s = .ok (r, s')) :
    s' = s ∧ r = (match v with | .const n us => some (n, us) | _ => none) := by
  unfold Ind.viewConst at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_rc' hg
  subst s₁
  rw [hv] at hrun
  cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun) <;> exact ⟨rfl, rfl⟩

theorem viewApp_run_rc' {s s' : σ} {h : Handle} {v : NodeE} {r : Option (Handle × Handle)}
    (hv : (IndCtx.store s).viewE? h = some v)
    (hrun : (Ind.viewApp h : AM σ (Option (Handle × Handle))) s = .ok (r, s')) :
    s' = s ∧ r = (match v with | .app f a => some (f, a) | _ => none) := by
  unfold Ind.viewApp at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_rc' hg
  subst s₁
  rw [hv] at hrun
  cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun) <;> exact ⟨rfl, rfl⟩

theorem viewFVarIdx_run_rc' {s s' : σ} {h : Handle} {v : NodeE} {r : Option Nat}
    (hv : (IndCtx.store s).viewE? h = some v)
    (hrun : (Ind.viewFVarIdx h : AM σ (Option Nat)) s = .ok (r, s')) :
    s' = s ∧ r = (match v with | .fvar i _ => some i | _ => none) := by
  unfold Ind.viewFVarIdx at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_rc' hg
  subst s₁
  rw [hv] at hrun
  cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun) <;> exact ⟨rfl, rfl⟩

theorem viewBind_run_rc' {s s' : σ} {h : Handle} {v : NodeE} {r : Option (Handle × Handle)}
    (hv : (IndCtx.store s).viewE? h = some v)
    (hrun : (Ind.viewBind h : AM σ (Option (Handle × Handle))) s = .ok (r, s')) :
    s' = s ∧ r = (match v with
      | .lam t b => some (t, b)
      | .forallE t b => some (t, b)
      | _ => none) := by
  unfold Ind.viewBind at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_rc' hg
  subst s₁
  rw [hv] at hrun
  cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun) <;> exact ⟨rfl, rfl⟩

/-! ### The decode, inverted at a node -/

theorem denote_bvar_inv_rc' {st : Store} (hwf : st.WF) {h : Handle} {i : Nat} {e : Expr}
    (hw : st.viewE? h = some (.bvar i)) (he : st.decodeE h = some e) : e = .bvar i := by
  rw [decodeE_of_view hwf hw] at he; exact (Option.some.inj he).symm

theorem denote_fvar_inv_rc' {st : Store} (hwf : st.WF) {h : Handle} {k : Nat} {ty : Handle}
    {e : Expr} (hw : st.viewE? h = some (.fvar k ty)) (he : st.decodeE h = some e) :
    ∃ t, e = .fvar k t ∧ st.decodeE ty = some t := by
  rw [decodeE_of_view hwf hw] at he
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨t, ht, rfl⟩ := he; exact ⟨t, rfl, ht⟩

theorem denote_sort_inv_rc' {st : Store} (hwf : st.WF) {h : Handle} {u : Handle} {e : Expr}
    (hw : st.viewE? h = some (.sort u)) (he : st.decodeE h = some e) :
    ∃ l, e = .sort l ∧ st.decodeL u = some l := by
  rw [decodeE_of_view hwf hw] at he
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨l, hl, rfl⟩ := he; exact ⟨l, rfl, hl⟩

theorem denote_const_inv_rc' {st : Store} (hwf : st.WF) {h : Handle} {n us : Handle} {e : Expr}
    (hw : st.viewE? h = some (.const n us)) (he : st.decodeE h = some e) :
    ∃ nm ls, e = .const nm ls ∧ st.decodeN n = some nm ∧ st.decodeLs us = some ls := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt2_eq_some] at he
  obtain ⟨nm, ls, hn, hl, rfl⟩ := he; exact ⟨nm, ls, rfl, hn, hl⟩

/-- con-ron `denote_lit_inv`, at a natural-number literal node. -/
theorem denote_natLit_inv_rc' {st : Store} (hwf : st.WF) {h : Handle} {v : Nat} {e : Expr}
    (hw : st.viewE? h = some (.natLit v)) (he : st.decodeE h = some e) :
    e = .lit (.natVal v) := by
  rw [decodeE_of_view hwf hw] at he; exact (Option.some.inj he).symm

/-- con-ron `denote_lit_inv`, at a node over bytes (a string or a byte array literal). -/
theorem denote_strLit_inv_rc' {st : Store} (hwf : st.WF) {h : Handle} {x : Handle} {e : Expr}
    (hw : st.viewE? h = some (.strLit x)) (he : st.decodeE h = some e) :
    ∃ l, e = .lit l ∧ IsBytesLit x l := by
  obtain ⟨l, hl, rfl⟩ := decodeE_bytesLit hw he
  exact ⟨l, rfl, hl⟩

theorem denote_app_inv_rc' {st : Store} (hwf : st.WF) {h f a : Handle} {e : Expr}
    (hw : st.viewE? h = some (.app f a)) (he : st.decodeE h = some e) :
    ∃ ef ea, e = .app ef ea ∧ st.decodeE f = some ef ∧ st.decodeE a = some ea := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt2_eq_some] at he
  obtain ⟨x, y, hx, hy, rfl⟩ := he; exact ⟨x, y, rfl, hx, hy⟩

theorem denote_lam_inv_rc' {st : Store} (hwf : st.WF) {h ty b : Handle} {e : Expr}
    (hw : st.viewE? h = some (.lam ty b)) (he : st.decodeE h = some e) :
    ∃ et eb, e = .lam et eb ∧ st.decodeE ty = some et ∧ st.decodeE b = some eb := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt2_eq_some] at he
  obtain ⟨x, y, hx, hy, rfl⟩ := he; exact ⟨x, y, rfl, hx, hy⟩

theorem denote_forallE_inv_rc' {st : Store} (hwf : st.WF) {h ty b : Handle} {e : Expr}
    (hw : st.viewE? h = some (.forallE ty b)) (he : st.decodeE h = some e) :
    ∃ et eb, e = .forallE et eb ∧ st.decodeE ty = some et ∧ st.decodeE b = some eb := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt2_eq_some] at he
  obtain ⟨x, y, hx, hy, rfl⟩ := he; exact ⟨x, y, rfl, hx, hy⟩

theorem denote_letE_inv_rc' {st : Store} (hwf : st.WF) {h ty w b : Handle} {e : Expr}
    (hw : st.viewE? h = some (.letE ty w b)) (he : st.decodeE h = some e) :
    ∃ et ew eb, e = .letE et ew eb ∧ st.decodeE ty = some et ∧
      st.decodeE w = some ew ∧ st.decodeE b = some eb := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt3_eq_some] at he
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := he; exact ⟨x, y, z, rfl, hx, hy, hz⟩

theorem denote_proj_inv_rc' {st : Store} (hwf : st.WF) {h : Handle} {n : Handle} {i : Nat}
    {sub : Handle} {e : Expr} (hw : st.viewE? h = some (.proj n i sub))
    (he : st.decodeE h = some e) :
    ∃ nm es, e = .proj nm i es ∧ st.decodeN n = some nm ∧ st.decodeE sub = some es := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt2_eq_some] at he
  obtain ⟨x, y, hx, hy, rfl⟩ := he; exact ⟨x, y, rfl, hx, hy⟩

theorem viewE_of_decode_rc' {st : Store} {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    ∃ v, st.viewE? h = some v := by
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE.eq_def, hv] at hd; exact nomatch hd
  | some v => exact ⟨v, rfl⟩

theorem tagOf_run_rc' {s s' : σ} {h : Handle} {e : Expr} {t : Ind.ETag}
    (hwf : (IndCtx.store s).WF) (hd : (IndCtx.store s).decodeE h = some e)
    (hrun : (Ind.tagOf h : AM σ Ind.ETag) s = .ok (t, s')) : s' = s ∧ t = exprTag_rc' e := by
  obtain ⟨v, hv⟩ := viewE_of_decode_rc' hd
  unfold Ind.tagOf at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_rc' hg
  subst s₁
  rw [hv] at hrun
  cases v
  case bvar i =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; rw [denote_bvar_inv_rc' hwf hv hd]; exact ⟨rfl, rfl⟩
  case fvar k ty =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, rfl, _⟩ := denote_fvar_inv_rc' hwf hv hd; exact ⟨rfl, rfl⟩
  case sort u =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, rfl, _⟩ := denote_sort_inv_rc' hwf hv hd; exact ⟨rfl, rfl⟩
  case const n us =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, rfl, _, _⟩ := denote_const_inv_rc' hwf hv hd; exact ⟨rfl, rfl⟩
  case app f a =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, rfl, _, _⟩ := denote_app_inv_rc' hwf hv hd; exact ⟨rfl, rfl⟩
  case lam ty b =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, rfl, _, _⟩ := denote_lam_inv_rc' hwf hv hd; exact ⟨rfl, rfl⟩
  case forallE ty b =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, rfl, _, _⟩ := denote_forallE_inv_rc' hwf hv hd; exact ⟨rfl, rfl⟩
  case letE ty w b =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, _, rfl, _, _, _⟩ := denote_letE_inv_rc' hwf hv hd; exact ⟨rfl, rfl⟩
  case natLit k =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; rw [denote_natLit_inv_rc' hwf hv hd]; exact ⟨rfl, rfl⟩
  case strLit x =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, rfl, _⟩ := denote_strLit_inv_rc' hwf hv hd; exact ⟨rfl, rfl⟩
  case proj n i sub =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, rfl, _, _⟩ := denote_proj_inv_rc' hwf hv hd; exact ⟨rfl, rfl⟩

/-! ### The transports -/

theorem denote_ext_rc' {st st' : Store} {h : Handle} {e : Expr}
    (hd : st.decodeE h = some e) (hx : Store.Ext st st') : st'.decodeE h = some e :=
  decodeE_ext hx hd

theorem denoteN_ext_rc' {st st' : Store} {c : Handle} {x : ConLeche.Name}
    (hd : st.decodeN c = some x) (hx : Store.Ext st st') : st'.decodeN c = some x :=
  decodeN_ext hx hd

theorem denoteLs_ext_rc' {st st' : Store} {c : Handle} {us : List Level}
    (hd : st.decodeLs c = some us) (hx : Store.Ext st st') : st'.decodeLs c = some us :=
  decodeLs_ext hx hd

theorem denoteEList_ext_rc' {st st' : Store} (hx : Store.Ext st st') :
    ∀ (rs : List Handle) (xs : List Expr),
      denoteEList st rs = some xs → denoteEList st' rs = some xs
  | [], _, h => h
  | j :: js, xs, h => by
    simp only [denoteEList] at h ⊢
    cases hj : st.decodeE j with
    | none => rw [hj] at h; simp at h
    | some y =>
      cases hjs : denoteEList st js with
      | none => rw [hj, hjs] at h; simp at h
      | some ys =>
        rw [hj, hjs] at h
        rw [decodeE_ext hx hj, denoteEList_ext_rc' hx js ys hjs]
        exact h

theorem denoteNListE_ext_rc' {st st' : Store} (hx : Store.Ext st st')
    (hs : List Handle) (xs : List ConLeche.Name) (h : denoteNList st hs = some xs) :
    denoteNList st' hs = some xs := by
  induction hs generalizing xs with
  | nil => exact h
  | cons a as ih =>
    simp only [denoteNList] at h ⊢
    cases ha : st.decodeN a with
    | none => rw [ha] at h; simp at h
    | some y =>
      cases has : denoteNList st as with
      | none => rw [ha, has] at h; simp at h
      | some ys => rw [ha, has] at h; rw [decodeN_ext hx ha, ih ys has]; exact h

/-! ### The list facts -/

theorem denoteNList_length_rc' {st : Store} :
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

theorem denoteEList_length_rc' {st : Store} :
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

theorem denoteEList_getElem?_rc' {st : Store} :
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

theorem denoteNList_getElem?_rc' {st : Store} :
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

theorem beq_handle_eq_rc' {st : Store} (hwf : st.WF) {c n : Handle} {nm y : ConLeche.Name}
    (hn : st.decodeN c = some nm) (hy : st.decodeN n = some y) : (c == n) = (nm == y) :=
  (beq_decodeN hwf hn hy).symm

theorem beq_lshandle_eq_rc' {st : Store} (hwf : st.WF) {a b : Handle} {x y : List Level}
    (ha : st.decodeLs a = some x) (hb : st.decodeLs b = some y) : (a == b) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl; rw [ha] at hb; exact Option.some.inj hb
  · rintro rfl; exact decodeLs_inj hwf ha hb

theorem beq_of_denoteEList_rc' {st : Store} (hwf : st.WF) :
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

theorem contains_handle_eq_rc' {st : Store} (hwf : st.WF) {n : Handle} {nm : ConLeche.Name}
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
        simp only [List.contains_cons, beq_handle_eq_rc' hwf hn ha, ih has]

theorem findIdx_handle_eq_rc' {st : Store} (hwf : st.WF) {n : Handle} {nm : ConLeche.Name}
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
        simp only [List.findIdx?_cons, beq_handle_eq_rc' hwf ha hn, ih has]

theorem mapM_option_snoc_rc' {α β : Type} {f : α → Option β} :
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

theorem dKey_ext_rc' {st st' : Store} (hx : Store.Ext st st') {k : Ind.NestKey}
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
  rw [decodeN_ext hx h1, decodeLs_ext hx h2, denoteEList_ext_rc' hx _ _ h3]
  exact h

theorem mapM_option_ext_rc' {α β : Type} {f g : α → Option β}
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
        rw [h x y hx, mapM_option_ext_rc' h xs zs hxs]
        exact hm

theorem dHole_ext_rc' {st st' : Store} (hx : Store.Ext st st') {k : Ind.NestHole}
    {y : ConLeche.NestHole} (h : dHole st k = some y) : dHole st' k = some y := by
  simp only [dHole, Option.map_eq_some_iff] at h ⊢
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, dKey_ext_rc' hx hq, rfl⟩

theorem dProg_ext_rc' {st st' : Store} (hx : Store.Ext st st') {prog : List Ind.NestHole}
    {y : List ConLeche.NestHole} (h : dProg st prog = some y) : dProg st' prog = some y := by
  simp only [dProg, Option.map_eq_some_iff] at h ⊢
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, mapM_option_ext_rc' (fun _ _ hd => dHole_ext_rc' hx hd) _ _ hq, rfl⟩

theorem dCtx_ext_rc' (find? : ConLeche.Name → Option ConstantInfo) {st st' : Store}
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
  rw [denoteNListE_ext_rc' hx _ _ h1, denoteNListE_ext_rc' hx _ _ h2, denoteEList_ext_rc' hx _ _ h3,
    decodeL_ext hx h4,
    show k.formers.mapM (Store.decCV st') = some f from
      mapM_option_ext_rc' (fun _ _ hd => decCV_ext hx hd) _ _ h6,
    decodeLs_ext hx h5]
  exact h

theorem intern_run_rc' {s s' : σ} {v : Node} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : (Ind.intern v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern v = some (h, IndCtx.store s') := by
  unfold Ind.intern at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_rc' hg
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
    refine ⟨⟨⟨by rw [hst]; exact hwf'⟩, by rw [hst]; exact hX, fun P env V hK =>
      (hI (σ := σ)).grow hK (Kept.intern_grows hok.wf hk hi) hwf'⟩, by rw [hst]⟩

theorem internAppE_run_rc' {s s' : σ} {f a : Handle} {fP aP : Expr} {h : Handle}
    (hok : StateOK s) (hf : (IndCtx.store s).decodeE f = some fP)
    (ha : (IndCtx.store s).decodeE a = some aP)
    (hrun : (Ind.internAppE f a : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.app fP aP) := by
  obtain ⟨hs, hi⟩ := intern_run_rc' hok
    (by simp only [Store.KidsOK, hf, ha, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkApp_spec hok.wf hf ha hi).2.2⟩

theorem internLamE_run_rc' {s s' : σ} {ty b : Handle} {tyP bP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hb : (IndCtx.store s).decodeE b = some bP)
    (hrun : (Ind.internLamE ty b : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.lam tyP bP) := by
  obtain ⟨hs, hi⟩ := intern_run_rc' hok
    (by simp only [Store.KidsOK, ht, hb, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkLam_spec hok.wf ht hb hi).2.2⟩

theorem internForallEE_run_rc' {s s' : σ} {ty b : Handle} {tyP bP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hb : (IndCtx.store s).decodeE b = some bP)
    (hrun : (Ind.internForallEE ty b : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.forallE tyP bP) := by
  obtain ⟨hs, hi⟩ := intern_run_rc' hok
    (by simp only [Store.KidsOK, ht, hb, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkForallE_spec hok.wf ht hb hi).2.2⟩

theorem internLetEE_run_rc' {s s' : σ} {ty v b : Handle} {tyP vP bP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hv : (IndCtx.store s).decodeE v = some vP) (hb : (IndCtx.store s).decodeE b = some bP)
    (hrun : (Ind.internLetEE ty v b : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.letE tyP vP bP) := by
  obtain ⟨hs, hi⟩ := intern_run_rc' hok
    (by simp only [Store.KidsOK, ht, hv, hb, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkLetE_spec hok.wf ht hv hb hi).2.2⟩

theorem internProjE_run_rc' {s s' : σ} {n : Handle} {nm : ConLeche.Name} {i : Nat} {e : Handle}
    {eP : Expr} {h : Handle} (hok : StateOK s) (hn : (IndCtx.store s).decodeN n = some nm)
    (he : (IndCtx.store s).decodeE e = some eP)
    (hrun : (Ind.internProjE n i e : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.proj nm i eP) := by
  obtain ⟨hs, hi⟩ := intern_run_rc' hok
    (by simp only [Store.KidsOK, hn, he, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkProj_spec hok.wf hn he hi).2.2⟩

theorem internConstE_run_rc' {s s' : σ} {n : Handle} {nm : ConLeche.Name} {us : Handle}
    {usP : List Level} {h : Handle} (hok : StateOK s) (hn : (IndCtx.store s).decodeN n = some nm)
    (hus : (IndCtx.store s).decodeLs us = some usP)
    (hrun : (Ind.internConstE n us : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.const nm usP) := by
  obtain ⟨hs, hi⟩ := intern_run_rc' hok
    (by simp only [Store.KidsOK, hn, hus, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkConst_spec hok.wf hn hus hi).2.2⟩

theorem internSortE_run_rc' {s s' : σ} {u : Handle} {uP : Level} {h : Handle}
    (hok : StateOK s) (hu : (IndCtx.store s).decodeL u = some uP)
    (hrun : (Ind.internSortE u : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.sort uP) := by
  obtain ⟨hs, hi⟩ := intern_run_rc' hok (by simp only [Store.KidsOK, hu, Option.isSome_some]) hrun
  exact ⟨hs, (mkSort_spec hok.wf hu hi).2.2⟩

theorem internFVarE_run_rc' {s s' : σ} {k : Nat} {ty : Handle} {tyP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hrun : (Ind.internFVarE k ty : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.fvar k tyP) := by
  obtain ⟨hs, hi⟩ := intern_run_rc' hok (by simp only [Store.KidsOK, ht, Option.isSome_some]) hrun
  exact ⟨hs, (mkFVar_spec hok.wf ht hi).2.2⟩

theorem zeroLevel_run_rc' {s s' : σ} {u : Handle} (hok : StateOK s)
    (hrun : (Ind.zeroLevel : AM σ Handle) s = .ok (u, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeL u = some .zero := by
  obtain ⟨hs, hi⟩ := intern_run_rc' hok (by simp only [Store.KidsOK]) hrun
  exact ⟨hs, (mkLZero_spec hok.wf hi).2.2⟩

theorem mkAppN_run_rc' : ∀ (args : List Handle) (argsP : List Expr) {s s' : σ}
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
        obtain ⟨hstep1, hg⟩ := internAppE_run_rc' hok hf ha h1
        obtain ⟨hstep2, hr⟩ := ih xs hstep1.ok hg (denoteEList_ext_rc' hstep1.ext _ _ has) h2
        exact ⟨hstep1.trans hstep2, hr⟩

theorem PStep.of_grows_rc' {s : σ} {st' : Store} (hwf' : st'.WF)
    (hg : Kept.Grows (IndCtx.store s) st') : PStep s (IndCtx.setStore s st') := by
  have e := (hI (σ := σ)).store_set s st'
  refine ⟨⟨?_⟩, ?_, fun P env V hk => (hI (σ := σ)).grow hk hg hwf'⟩
  · rw [e]; exact hwf'
  · rw [e]; exact hg.ext

theorem runStoreW_run_rc' {α : Type} {f : Store → Option (α × Store)} {s s' : σ} {a : α}
    (hrun : (runStoreW f : AM σ α) s = .ok (a, s')) :
    ∃ st', f (IndCtx.store s) = some (a, st') ∧ s' = IndCtx.setStore s st' := by
  unfold runStoreW at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_run_rc' h1
  cases hf : f (IndCtx.store s₁) with
  | none => rw [hf] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨a', st'⟩ := p
    rw [hf] at h2
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
    have e3 := AM.modify_ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨st', rfl, e3⟩

theorem abstractRangeFast_run_rc' {fuel : Nat} {s s' : σ} {e r : Handle} {E : Expr} {d k c : Nat}
    (hok : StateOK s) (he : Store.decodeE (IndCtx.store s) e = some E)
    (hrun : abstractRangeFast fuel e d k c s = .ok (r, s')) :
    PStep s s' ∧ Store.decodeE (IndCtx.store s') r = some (E.abstractRange d k c) := by
  unfold abstractRangeFast at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run_rc' hrun
  obtain ⟨hwf', hg, hr⟩ := absRangeW_spec hok.wf he hf
  refine ⟨PStep.of_grows_rc' hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hr

theorem instantiate1Fast_run_rc' {fuel : Nat} {s s' : σ} {e v r : Handle} {E V : Expr} {d : Nat}
    (hok : StateOK s) (he : Store.decodeE (IndCtx.store s) e = some E)
    (hv : Store.decodeE (IndCtx.store s) v = some V)
    (hrun : instantiate1Fast fuel e v d s = .ok (r, s')) :
    PStep s s' ∧ Store.decodeE (IndCtx.store s') r = some (E.instantiate1 V d) := by
  unfold instantiate1Fast at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run_rc' hrun
  obtain ⟨hwf', hg, hr⟩ := inst1W_spec hok.wf he hv hf
  refine ⟨PStep.of_grows_rc' hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hr

theorem mapM_option_cons_inv_rc' {α β : Type} {f : α → Option β} {x : α} {xs : List α}
    {ys : List β} (h : (x :: xs).mapM f = some ys) :
    ∃ y ys', ys = y :: ys' ∧ f x = some y ∧ xs.mapM f = some ys' := by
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
      exact ⟨y, zs, h.symm, rfl, rfl⟩

theorem mapM_option_cons_rc' {α β : Type} {f : α → Option β} {x : α} {xs : List α}
    {y : β} {ys : List β} (hx : f x = some y) (hxs : xs.mapM f = some ys) :
    (x :: xs).mapM f = some (y :: ys) := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, hx, hxs,
    Option.bind_some]

theorem mapM_option_getElem?_bind_rc' {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ (j : Nat),
      ys[j]? = xs[j]?.bind f := by
  intro xs
  induction xs with
  | nil =>
    intro ys h j
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp
  | cons x xs ih =>
    intro ys h j
    obtain ⟨y, ys', rfl, hx, hxs⟩ := mapM_option_cons_inv_rc' h
    cases j with
    | zero => simp [hx]
    | succ j => simpa using ih hxs j

theorem DExt.list_rc' {α β : Type} {d : Store → α → Option β} (h : DExt d) :
    DExt (fun st (xs : List α) => xs.mapM (d st)) :=
  fun hx xs ys hm => mapM_option_ext_rc' (fun x y => h hx x y) xs ys hm

theorem denoteL_ext_rc' {st st' : Store} {c : Handle} {u : Level}
    (hd : st.decodeL c = some u) (hx : Store.Ext st st') : st'.decodeL c = some u :=
  decodeL_ext hx hd

theorem denoteCV_ext_rc' {st st' : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) (hx : Store.Ext st st') : Store.decCV st' cv = some c :=
  decCV_ext hx h

theorem denoteRules_ext_rc' {st st' : Store} (hx : Store.Ext st st') :
    ∀ (rs : List RecRuleH) (xs : List RecRule),
      denoteRules st rs = some xs → denoteRules st' rs = some xs := by
  intro rs xs h
  rw [denoteRules_eq_mapM] at h ⊢
  exact mapM_option_ext_rc' (fun _ _ hd => decRule_ext hx hd) rs xs h

theorem option_bind_ext_rc' {α β : Type} {o o' : Option α} {f : α → Option β} {y : β}
    (ho : ∀ a, o = some a → o' = some a) (h : o >>= f = some y) : o' >>= f = some y := by
  cases hc : o with
  | none => rw [hc] at h; exact nomatch h
  | some a => rw [hc] at h; rw [ho a hc]; exact h

theorem dCtor_ext_rc' : DExt dCtor := by
  intro st st' hx c y h
  simp only [dCtor, Option.map_eq_some_iff] at h ⊢
  obtain ⟨cv, hcv, rfl⟩ := h
  exact ⟨cv, denoteCV_ext_rc' hcv hx, rfl⟩

theorem dCtors_ext_rc' : DExt dCtors := dCtor_ext_rc'.list_rc'

theorem dMember_ext_rc' : DExt dMember := by
  intro st st' hx m y h
  simp only [dMember] at h ⊢
  refine option_bind_ext_rc' (fun a ha => denoteCV_ext_rc' ha hx) ?_
  cases hcv : Store.decCV st m.cvT with
  | none => rw [hcv] at h; exact nomatch h
  | some cv =>
    rw [hcv] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
    refine option_bind_ext_rc' (fun a ha => denoteCV_ext_rc' ha hx) ?_
    cases hdv : Store.decCV st m.declared with
    | none => rw [hdv] at h; exact nomatch h
    | some dv =>
      rw [hdv] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
      exact option_bind_ext_rc' (fun a ha => dCtors_ext_rc' hx _ a ha) h

theorem dRec_ext_rc' : DExt dRec := by
  intro st st' hx r y h
  simp only [dRec] at h ⊢
  refine option_bind_ext_rc' (fun a ha => denoteCV_ext_rc' ha hx) ?_
  cases hcv : Store.decCV st r.cvR with
  | none => rw [hcv] at h; exact nomatch h
  | some cv =>
    rw [hcv] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
    exact option_bind_ext_rc' (fun a ha => denoteRules_ext_rc' hx _ a ha) h

theorem dShape_ext_rc' : DExt dShape := by
  intro st st' hx p y h
  simp only [dShape] at h ⊢
  cases h1 : p.members.mapM (dMember st) with
  | none => rw [h1] at h; exact nomatch h
  | some ms =>
  cases h2 : p.recs.mapM (dRec st) with
  | none => rw [h1, h2] at h; exact nomatch h
  | some rs =>
  cases h3 : Store.decodeN st p.elim with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some el =>
  cases h4 : Store.decodeL st p.resSort with
  | none => rw [h1, h2, h3, h4] at h; exact nomatch h
  | some s =>
  rw [h1, h2, h3, h4] at h
  rw [show p.members.mapM (dMember st') = some ms from dMember_ext_rc'.list_rc' hx _ _ h1,
    show p.recs.mapM (dRec st') = some rs from dRec_ext_rc'.list_rc' hx _ _ h2, denoteN_ext_rc' h3 hx,
    denoteL_ext_rc' h4 hx]
  exact h

theorem dCtorNf_ext_rc' : DExt dCtorNf := by
  intro st st' hx k y h
  simp only [dCtorNf] at h ⊢
  cases h1 : Store.decodeN st k.ctor with
  | none => rw [h1] at h; exact nomatch h
  | some c =>
  cases h2 : Store.decodeLs st k.lvls with
  | none => rw [h1, h2] at h; exact nomatch h
  | some us =>
  cases h3 : denoteEList st k.ds with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some ds =>
  cases h4 : Store.decodeE st k.ty with
  | none => rw [h1, h2, h3, h4] at h; exact nomatch h
  | some ty =>
  rw [h1, h2, h3, h4] at h
  rw [denoteN_ext_rc' h1 hx, denoteLs_ext_rc' h2 hx, denoteEList_ext_rc' hx _ _ h3, denote_ext_rc' h4 hx]
  exact h

theorem dShape_inv_rc' {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    (h : dShape st p = some pP) :
    p.members.mapM (dMember st) = some pP.members ∧ p.recs.mapM (dRec st) = some pP.recs ∧
      p.nP = pP.nP ∧ Store.decodeN st p.elim = some pP.elim ∧
      Store.decodeL st p.resSort = some pP.resSort ∧ p.large = pP.large ∧
      p.isProp = pP.isProp := by
  simp only [dShape] at h
  cases h1 : p.members.mapM (dMember st) with
  | none => rw [h1] at h; exact nomatch h
  | some ms =>
  cases h2 : p.recs.mapM (dRec st) with
  | none => rw [h1, h2] at h; exact nomatch h
  | some rs =>
  cases h3 : Store.decodeN st p.elim with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some el =>
  cases h4 : Store.decodeL st p.resSort with
  | none => rw [h1, h2, h3, h4] at h; exact nomatch h
  | some so =>
  rw [h1, h2, h3, h4] at h
  obtain rfl := (Option.some.inj h).symm
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem dShape_flags_rc' {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    (h : dShape st p = some pP) : p.flags = pP.flags := by
  simp only [dShape] at h
  cases h1 : p.members.mapM (dMember st) with
  | none => rw [h1] at h; exact nomatch h
  | some ms =>
  cases h2 : p.recs.mapM (dRec st) with
  | none => rw [h1, h2] at h; exact nomatch h
  | some rs =>
  cases h3 : Store.decodeN st p.elim with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some el =>
  cases h4 : Store.decodeL st p.resSort with
  | none => rw [h1, h2, h3, h4] at h; exact nomatch h
  | some so =>
  rw [h1, h2, h3, h4] at h
  obtain rfl := (Option.some.inj h).symm
  rfl

theorem dMember_inv_rc' {st : Store} {m : Ind.MemberShape} {mP : ConLeche.MemberShape}
    (h : dMember st m = some mP) :
    Store.decCV st m.cvT = some mP.cvT ∧ m.nIdx = mP.nIdx ∧
      dCtors st m.ctors = some mP.ctors ∧
      Store.decCV st m.declared = some mP.declared := by
  simp only [dMember] at h
  cases h1 : Store.decCV st m.cvT with
  | none => rw [h1] at h; exact nomatch h
  | some cv =>
  cases h3 : Store.decCV st m.declared with
  | none => rw [h1, h3] at h; exact nomatch h
  | some dv =>
  cases h2 : dCtors st m.ctors with
  | none => rw [h1, h3, h2] at h; exact nomatch h
  | some cs =>
  rw [h1, h3, h2] at h
  obtain rfl := (Option.some.inj h).symm
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem dRec_inv_rc' {st : Store} {r : Ind.RecShape} {rP : ConLeche.RecShape}
    (h : dRec st r = some rP) :
    Store.decCV st r.cvR = some rP.cvR ∧ r.rP = rP.rP ∧ r.mI = rP.mI ∧
      r.tgt = rP.tgt ∧ denoteRules st r.rules = some rP.rules ∧ r.isK = rP.isK := by
  simp only [dRec] at h
  cases h1 : Store.decCV st r.cvR with
  | none => rw [h1] at h; exact nomatch h
  | some cv =>
  cases h2 : denoteRules st r.rules with
  | none => rw [h1, h2] at h; exact nomatch h
  | some rh =>
  rw [h1, h2] at h
  obtain rfl := (Option.some.inj h).symm
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- copy of M4a's `decCV_iff`, one direction. -/
theorem decCV_parts_rc' {st : Store} {cv : CValH} {v : ConstantVal} (h : st.decCV cv = some v) :
    st.decodeN cv.name = some v.name ∧ st.decNs cv.lps = some v.levelParams ∧
      st.decodeE cv.type = some v.type := by
  obtain ⟨n, ps, t⟩ := v
  simp only [Store.decCV] at h ⊢
  rcases h1 : st.decodeN cv.name with _ | a <;> rcases h2 : st.decNs cv.lps with _ | b <;>
    rcases h3 : st.decodeE cv.type with _ | c <;> simp_all

theorem decCV_name_rc' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) : Store.decodeN st cv.name = some c.name :=
  (decCV_parts_rc' h).1

theorem decCV_type_rc' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) : Store.decodeE st cv.type = some c.type :=
  (decCV_parts_rc' h).2.2

theorem decCV_lps_rc' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) : denoteNList st cv.lps = some c.levelParams := by
  rw [denoteNList_eq_mapM]; exact (decCV_parts_rc' h).2.1

theorem denoteEList_cons_inv_rc' {st : Store} {h : Handle} {hs : List Handle} {L : List Expr}
    (hd : denoteEList st (h :: hs) = some L) :
    ∃ x xs, st.decodeE h = some x ∧ denoteEList st hs = some xs ∧ L = x :: xs := by
  simp only [denoteEList] at hd
  cases h1 : st.decodeE h with
  | none => rw [h1] at hd; simp at hd
  | some x =>
    cases h2 : denoteEList st hs with
    | none => rw [h1, h2] at hd; simp at hd
    | some xs =>
      rw [h1, h2] at hd
      exact ⟨x, xs, rfl, rfl, (Option.some.inj hd).symm⟩

theorem denoteEList_cons_rc' {st : Store} {h : Handle} {hs : List Handle} {x : Expr}
    {xs : List Expr} (h1 : st.decodeE h = some x) (h2 : denoteEList st hs = some xs) :
    denoteEList st (h :: hs) = some (x :: xs) := by
  simp only [denoteEList, h1, h2]

theorem denoteEList_take_go_rc' {st : Store} :
    ∀ (n : Nat) {hs : List Handle} {xs : List Expr}, denoteEList st hs = some xs →
      denoteEList st (hs.take n) = some (xs.take n)
  | 0, hs, xs, _ => by simp [denoteEList]
  | n + 1, [], xs, h => by
    simp only [denoteEList, Option.some.injEq] at h
    subst h; simp [denoteEList]
  | n + 1, h :: hs, xs, hd => by
    obtain ⟨x, xs', h1, h2, rfl⟩ := denoteEList_cons_inv_rc' hd
    simp only [List.take_succ_cons]
    exact denoteEList_cons_rc' h1 (denoteEList_take_go_rc' n h2)

theorem denoteEList_take_rc' {st : Store} {hs : List Handle} {xs : List Expr}
    (h : denoteEList st hs = some xs) (n : Nat) : denoteEList st (hs.take n) = some (xs.take n) :=
  denoteEList_take_go_rc' n h

theorem denoteEList_drop_go_rc' {st : Store} :
    ∀ (n : Nat) {hs : List Handle} {xs : List Expr}, denoteEList st hs = some xs →
      denoteEList st (hs.drop n) = some (xs.drop n)
  | 0, hs, xs, h => by simpa using h
  | n + 1, [], xs, h => by
    simp only [denoteEList, Option.some.injEq] at h
    subst h; simp [denoteEList]
  | n + 1, h :: hs, xs, hd => by
    obtain ⟨x, xs', h1, h2, rfl⟩ := denoteEList_cons_inv_rc' hd
    simp only [List.drop_succ_cons]
    exact denoteEList_drop_go_rc' n h2

theorem denoteEList_drop_rc' {st : Store} {hs : List Handle} {xs : List Expr}
    (h : denoteEList st hs = some xs) (n : Nat) : denoteEList st (hs.drop n) = some (xs.drop n) :=
  denoteEList_drop_go_rc' n h

/-- Frame's `REL` (a `mapM` of the decode) is Compat's `denoteEList`. -/
theorem denote_of_REL_rc' {st : Store} {r : List Handle} {xs : List Expr} (h : REL xs st r) :
    denoteEList st r = some xs := by
  rw [denoteEList_eq_mapM]; exact h

theorem REL_of_denote_rc' {st : Store} {r : List Handle} {xs : List Expr}
    (h : denoteEList st r = some xs) : REL xs st r := by
  rw [denoteEList_eq_mapM] at h; exact h

/-- the decode is injective on handles of a well-formed store: a handle comparison is the
decoded terms' comparison. -/
theorem beq_of_denoteE_rc' {st : Store} (hwf : st.WF) {a b : Handle} {ea eb : Expr}
    (ha : st.decodeE a = some ea) (hb : st.decodeE b = some eb) : (a == b) = (ea == eb) :=
  (beq_decodeE hwf ha hb).symm

/-! #### The interns -/

theorem internS_run_rc' {s s' : σ} {x : String} {h : Handle} (hok : StateOK s)
    (hrun : (Ind.internS x : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeS (IndCtx.store s') h = some x := by
  obtain ⟨p, hi⟩ := intern_run_rc' (v := .s x) hok trivial hrun
  exact ⟨p, (internS_spec hok.wf hi).2.2⟩

theorem internNAnon_run_rc' {s s' : σ} {h : Handle} (hok : StateOK s)
    (hrun : (Ind.internNNode NodeN.anonymous : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeN (IndCtx.store s') h = some .anonymous := by
  obtain ⟨p, hi⟩ := intern_run_rc' (v := .n .anonymous) hok trivial hrun
  exact ⟨p, (mkNAnon_spec hok.wf hi).2.2⟩

theorem internNStr_run_rc' {s s' : σ} {p x h : Handle} {np : Name} {sx : String}
    (hok : StateOK s) (hp : Store.decodeN (IndCtx.store s) p = some np)
    (hx : Store.decodeS (IndCtx.store s) x = some sx)
    (hrun : (Ind.internNNode (.str p x) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeN (IndCtx.store s') h = some (.str np sx) := by
  have hk : (IndCtx.store s).KidsOK (.n (.str p x)) := by
    simp only [Store.KidsOK, hp, hx, Option.isSome_some, and_self]
  obtain ⟨q, hi⟩ := intern_run_rc' hok hk hrun
  exact ⟨q, (mkNStr_spec hok.wf hp hx hi).2.2⟩

theorem internNNum_run_rc' {s s' : σ} {p h : Handle} {k : Nat} {np : Name}
    (hok : StateOK s) (hp : Store.decodeN (IndCtx.store s) p = some np)
    (hrun : (Ind.internNNode (.num p k) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeN (IndCtx.store s') h = some (.num np k) := by
  have hk : (IndCtx.store s).KidsOK (.n (.num p k)) := by
    simp only [Store.KidsOK, hp, Option.isSome_some]
  obtain ⟨q, hi⟩ := intern_run_rc' hok hk hrun
  exact ⟨q, (mkNNum_spec hok.wf hp hi).2.2⟩

/-- con-ron `internStrN_run`: `n.str x`, the string interned first. -/
theorem internStrN_run_rc' {s s' : σ} {n h : Handle} {nm : Name} {x : String} (hok : StateOK s)
    (hn : Store.decodeN (IndCtx.store s) n = some nm)
    (hrun : (do Ind.internNNode (.str n (← Ind.internS x)) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeN (IndCtx.store s') h = some (nm.str x) := by
  obtain ⟨sh, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, hs⟩ := internS_run_rc' hok h1
  obtain ⟨p2, hd⟩ := internNStr_run_rc' p1.ok (decodeN_ext p1.ext hn) hs h2
  exact ⟨p1.trans p2, hd⟩

theorem internName_run_rc' : ∀ (n : Name) {s s' : σ} {h : Handle}, StateOK s →
    (Ind.internName n : AM σ Handle) s = .ok (h, s') →
    PStep s s' ∧ Store.decodeN (IndCtx.store s') h = some n
  | .anonymous, s, s', h, hok, hrun => by
    simp only [Ind.internName] at hrun
    exact internNAnon_run_rc' hok hrun
  | .str pre x, s, s', h, hok, hrun => by
    simp only [Ind.internName] at hrun
    obtain ⟨p, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, hp⟩ := internName_run_rc' pre hok h1
    obtain ⟨sh, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨p2, hs⟩ := internS_run_rc' p1.ok h3
    obtain ⟨p3, hd⟩ := internNStr_run_rc' p2.ok (decodeN_ext p2.ext hp) hs h4
    exact ⟨(p1.trans p2).trans p3, hd⟩
  | .num pre k, s, s', h, hok, hrun => by
    simp only [Ind.internName] at hrun
    obtain ⟨p, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, hp⟩ := internName_run_rc' pre hok h1
    obtain ⟨p2, hd⟩ := internNNum_run_rc' p1.ok hp h2
    exact ⟨p1.trans p2, hd⟩

/-- con-ron `pinEmptyLevels_spec`: the empty level list, interned. -/
theorem pinEmptyLevels_run_rc' {s s' : σ} {h : Handle} (hok : StateOK s)
    (hrun : (Ind.pinEmptyLevels : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeLs (IndCtx.store s') h = some [] := by
  have hk : (IndCtx.store s).KidsOK (.ls []) := fun _ hu => nomatch hu
  obtain ⟨p, hi⟩ := intern_run_rc' (v := .ls []) hok hk hrun
  exact ⟨p, (internLs_spec hok.wf rfl hi).2.2⟩

theorem internLevel_run_rc' : ∀ (u : Level) {s s' : σ} {h : Handle}, StateOK s →
    (Ind.internLevel u : AM σ Handle) s = .ok (h, s') →
    PStep s s' ∧ Store.decodeL (IndCtx.store s') h = some u
  | .zero, s, s', h, hok, hrun => by
    simp only [Ind.internLevel] at hrun
    obtain ⟨p, hi⟩ := intern_run_rc' (v := .l .zero) hok trivial hrun
    exact ⟨p, (mkLZero_spec hok.wf hi).2.2⟩
  | .succ u, s, s', h, hok, hrun => by
    simp only [Ind.internLevel] at hrun
    obtain ⟨a, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, ha⟩ := internLevel_run_rc' u hok h1
    have hk : (IndCtx.store s₁).KidsOK (.l (.succ a)) := by
      simp only [Store.KidsOK, ha, Option.isSome_some]
    obtain ⟨p2, hi⟩ := intern_run_rc' p1.ok hk h2
    exact ⟨p1.trans p2, (mkLSucc_spec p1.ok.wf ha hi).2.2⟩
  | .max u v, s, s', h, hok, hrun => by
    simp only [Ind.internLevel] at hrun
    obtain ⟨a, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, ha⟩ := internLevel_run_rc' u hok h1
    obtain ⟨b, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨p2, hb⟩ := internLevel_run_rc' v p1.ok h3
    have ha' := decodeL_ext p2.ext ha
    have hk : (IndCtx.store s₂).KidsOK (.l (.max a b)) := by
      simp only [Store.KidsOK, ha', hb, Option.isSome_some, and_self]
    obtain ⟨p3, hi⟩ := intern_run_rc' p2.ok hk h4
    exact ⟨(p1.trans p2).trans p3, (mkLMax_spec p2.ok.wf ha' hb hi).2.2⟩
  | .imax u v, s, s', h, hok, hrun => by
    simp only [Ind.internLevel] at hrun
    obtain ⟨a, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, ha⟩ := internLevel_run_rc' u hok h1
    obtain ⟨b, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨p2, hb⟩ := internLevel_run_rc' v p1.ok h3
    have ha' := decodeL_ext p2.ext ha
    have hk : (IndCtx.store s₂).KidsOK (.l (.imax a b)) := by
      simp only [Store.KidsOK, ha', hb, Option.isSome_some, and_self]
    obtain ⟨p3, hi⟩ := intern_run_rc' p2.ok hk h4
    exact ⟨(p1.trans p2).trans p3, (mkLIMax_spec p2.ok.wf ha' hb hi).2.2⟩
  | .param n, s, s', h, hok, hrun => by
    simp only [Ind.internLevel] at hrun
    obtain ⟨a, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, ha⟩ := internName_run_rc' n hok h1
    have hk : (IndCtx.store s₁).KidsOK (.l (.param a)) := by
      simp only [Store.KidsOK, ha, Option.isSome_some]
    obtain ⟨p2, hi⟩ := intern_run_rc' p1.ok hk h2
    exact ⟨p1.trans p2, (mkLParam_spec p1.ok.wf ha hi).2.2⟩

theorem internLevelList_run_rc' : ∀ (us : List Level) {s s' : σ} {hs : List Handle}, StateOK s →
    (us.mapM Ind.internLevel : AM σ (List Handle)) s = .ok (hs, s') →
    PStep s s' ∧ (IndCtx.store s').decodeLList hs = some us
  | [], s, s', hs, hok, hrun => by
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | u :: us, s, s', hs, hok, hrun => by
    simp only [List.mapM_cons] at hrun
    obtain ⟨h, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, hd⟩ := internLevel_run_rc' u hok h1
    obtain ⟨t, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨p2, ht⟩ := internLevelList_run_rc' us p1.ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    refine ⟨p1.trans p2, ?_⟩
    simp only [Store.decodeLList, decodeL_ext p2.ext hd, ht, opt2]

theorem internLevels_run_rc' {s s' : σ} {us : List Level} {h : Handle} (hok : StateOK s)
    (hrun : (Ind.internLevels us : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeLs (IndCtx.store s') h = some us := by
  unfold Ind.internLevels at hrun
  obtain ⟨hs, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, hd⟩ := internLevelList_run_rc' us hok h1
  have hk : (IndCtx.store s₁).KidsOK (.ls hs) := by
    have h0 := decodeLList_isSome (IndCtx.store s₁) hs
    rw [hd] at h0
    exact List.all_eq_true.mp h0.symm
  obtain ⟨p2, hi⟩ := intern_run_rc' (v := .ls hs) p1.ok hk h2
  exact ⟨p1.trans p2, (internLs_spec p1.ok.wf hd hi).2.2⟩

/-! #### The read-backs (state unchanged) -/

theorem readNameM_run_rc' {s s' : σ} {h : Handle} {n : Name}
    (hrun : (Ind.readNameM h : AM σ Name) s = .ok (n, s')) :
    s' = s ∧ Store.decodeN (IndCtx.store s) h = some n := by
  unfold Ind.readNameM at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_run_rc' h1
  cases hd : (IndCtx.store s₁).decodeN h with
  | none => rw [hd] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some m =>
    rw [hd] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨rfl, rfl⟩

theorem readNames_run_rc' : ∀ (ks : List Handle) {s s' : σ} {KS : List Name},
    (ks.mapM Ind.readNameM : AM σ (List Name)) s = .ok (KS, s') →
    s' = s ∧ denoteNList (IndCtx.store s) ks = some KS
  | [], s, s', KS, hrun => by
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩
  | k :: ks, s, s', KS, hrun => by
    simp only [List.mapM_cons] at hrun
    obtain ⟨n, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, hn⟩ := readNameM_run_rc' h1
    obtain ⟨ns, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨rfl, hns⟩ := readNames_run_rc' ks h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    refine ⟨rfl, ?_⟩
    simp only [denoteNList, hn, hns]

theorem readLevelsM_run_rc' {s s' : σ} {h : Handle} {us : List Level}
    (hrun : (Ind.readLevelsM h : AM σ (List Level)) s = .ok (us, s')) :
    s' = s ∧ Store.decodeLs (IndCtx.store s) h = some us := by
  unfold Ind.readLevelsM at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_run_rc' h1
  cases hd : (IndCtx.store s₁).decodeLs h with
  | none => rw [hd] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some m =>
    rw [hd] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨rfl, rfl⟩

theorem readExprM_run_rc' {s s' : σ} {h : Handle} {e : Expr}
    (hrun : (Ind.readExprM h : AM σ Expr) s = .ok (e, s')) :
    s' = s ∧ Store.decodeE (IndCtx.store s) h = some e := by
  unfold Ind.readExprM at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_run_rc' h1
  cases hd : (IndCtx.store s₁).decodeE h with
  | none => rw [hd] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some m =>
    rw [hd] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨rfl, rfl⟩

/-- con-ron `instLPFast_cstep`, at the pure frame: the model's reference walk reads its three
arguments back and interns con-leche's `instantiateLevelParams` of them. -/
theorem instLPFast_run_rc' {fuel : Nat} {s s' : σ} {ks : List Handle} {us e r : Handle}
    {KS : List Name} {US : List Level} {E : Expr} (hok : StateOK s)
    (hks : denoteNList (IndCtx.store s) ks = some KS)
    (hus : Store.decodeLs (IndCtx.store s) us = some US)
    (he : Store.decodeE (IndCtx.store s) e = some E)
    (hrun : (Ind.instLPFast fuel ks us e : AM σ Handle) s = .ok (r, s')) :
    PStep s s' ∧ Store.decodeE (IndCtx.store s') r = some (E.instantiateLevelParams KS US) := by
  exact instLPFast_run_nt hok hks hus he hrun

/-! #### The spine walks (read-only) -/

theorem exprTag_rc'_eq {e : Expr} {t : Ind.ETag} (h : (exprTag_rc' e == t) = true) :
    exprTag_rc' e = t := eq_of_beq h

theorem getAppFn_run_rc' : ∀ (fuel : Nat) {s s' : σ} {h r : Handle} {e : Expr}, StateOK s →
    (IndCtx.store s).decodeE h = some e → Ind.getAppFn fuel h s = .ok (r, s') →
    s' = s ∧ (IndCtx.store s).decodeE r = some e.getAppFn := by
  intro fuel
  induction fuel with
  | zero => intro s s' h r e _ _ hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro s s' h r e hok hd hrun
    rw [Ind.getAppFn] at hrun
    obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_run_rc' hok.wf hd h1
    cases e with
    | app ef ea =>
      obtain ⟨f, a, hv, -, -, hf, -⟩ := decodeE_app_inv hd
      simp only [exprTag_rc', beq_self_eq_true, ↓reduceIte] at h2
      obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, rfl⟩ := viewApp_run_rc' hv h3
      simp only [Expr.getAppFn]
      exact ih hok hf h4
    | _ =>
      rw [ite_eq_right (by simp [exprTag_rc'])] at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨rfl, hd⟩

theorem getAppArgs_run_rc' : ∀ (fuel : Nat) {s s' : σ} {h : Handle} {r : List Handle} {e : Expr},
    StateOK s → (IndCtx.store s).decodeE h = some e → Ind.getAppArgs fuel h s = .ok (r, s') →
    s' = s ∧ denoteEList (IndCtx.store s) r = some e.getAppArgs := by
  intro fuel
  induction fuel with
  | zero => intro s s' h r e _ _ hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro s s' h r e hok hd hrun
    rw [Ind.getAppArgs] at hrun
    obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_run_rc' hok.wf hd h1
    cases e with
    | app ef ea =>
      obtain ⟨f, a, hv, -, -, hf, ha⟩ := decodeE_app_inv hd
      simp only [exprTag_rc', beq_self_eq_true, ↓reduceIte] at h2
      obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, rfl⟩ := viewApp_run_rc' hv h3
      obtain ⟨as, s₃, h5, h6⟩ := AM.bind_ok h4
      obtain ⟨rfl, has⟩ := ih hok hf h5
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
      refine ⟨rfl, ?_⟩
      rw [denoteEList_eq_mapM] at has ⊢
      simp only [Expr.getAppArgs, List.mapM_append, has, List.mapM_cons, ha, List.mapM_nil]
      rfl
    | _ =>
      rw [ite_eq_right (by simp [exprTag_rc'])] at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨rfl, rfl⟩

@[expose] def RBP_rc' (p : List Expr × Expr) (st : Store) (q : List Handle × Handle) : Prop :=
  denoteEList st q.1 = some p.1 ∧ st.decodeE q.2 = some p.2

theorem stripPis_run_rc' : ∀ (k : Nat) {s s' : σ} {h : Handle} {e : Expr}
    {o : Option (List Handle × Handle)}, StateOK s → (IndCtx.store s).decodeE h = some e →
    Ind.stripPis k h s = .ok (o, s') →
    s' = s ∧ ROp RBP_rc' (e.stripPis k) (IndCtx.store s) o := by
  intro k
  induction k with
  | zero =>
    intro s s' h e o _ hd hrun
    rw [Ind.stripPis] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, ⟨([], e), rfl, rfl, hd⟩⟩
  | succ k ih =>
    intro s s' h e o hok hd hrun
    rw [Ind.stripPis] at hrun
    obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_run_rc' hok.wf hd h1
    cases e with
    | forallE et eb =>
      obtain ⟨ty, b, hv, -, -, ht, hb⟩ := decodeE_forallE_inv hd
      simp only [exprTag_rc', beq_self_eq_true, ↓reduceIte] at h2
      obtain ⟨ob, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, rfl⟩ := viewBind_run_rc' hv h3
      obtain ⟨o', s₃, h5, h6⟩ := AM.bind_ok h4
      obtain ⟨rfl, hr⟩ := ih hok hb h5
      cases o' with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
        refine ⟨rfl, ?_⟩
        show Expr.stripPis (k + 1) (.forallE et eb) = none
        simp only [Expr.stripPis, show Expr.stripPis k eb = none from hr, Option.map_none]
      | some p =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
        obtain ⟨q, hq, hq1, hq2⟩ := hr
        refine ⟨rfl, ⟨(et :: q.1, q.2), ?_, ?_, hq2⟩⟩
        · simp only [Expr.stripPis, hq, Option.map_some]
        · exact denoteEList_cons_rc' ht hq1
    | _ =>
      rw [ite_eq_right (by simp [exprTag_rc'])] at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨rfl, rfl⟩

/-! #### The two range walks (read-only; the memo is the walk's own) -/

/-- the memo of a model range walk: every recorded value is `g` of its decode. -/
@[expose] def RMemoOK_rc' (g : Expr → Nat) (memo : Std.HashMap Handle Nat) (st : Store) : Prop :=
  ∀ (k : Handle) (r : Nat), memo[k]? = some r → ∃ e, st.decodeE k = some e ∧ r = g e

theorem RMemoOK_rc'.empty {g : Expr → Nat} {st : Store} : RMemoOK_rc' g ∅ st := by
  intro k r h; simp at h

theorem RMemoOK_rc'.insert {g : Expr → Nat} {memo : Std.HashMap Handle Nat} {st : Store}
    (hm : RMemoOK_rc' g memo st) {h : Handle} {e : Expr} {r : Nat} (hd : st.decodeE h = some e)
    (heq : r = g e) : RMemoOK_rc' g (memo.insert h r) st := by
  intro k r' hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq
    cases hk
    rw [← eq_of_beq hbeq]
    exact ⟨e, hd, heq⟩
  · exact hm k r' hk

theorem bvarBoundGoSh_run_rc' : ∀ (fuel : Nat) (memo : Std.HashMap Handle Nat) {s s' : σ}
    {h : Handle} {e : Expr} {r : Nat × Std.HashMap Handle Nat}, StateOK s →
    (IndCtx.store s).decodeE h = some e → RMemoOK_rc' Expr.bvarBound memo (IndCtx.store s) →
    Ind.bvarBoundGoSh memo fuel h s = .ok (r, s') →
    s' = s ∧ r.1 = e.bvarBound ∧ RMemoOK_rc' Expr.bvarBound r.2 (IndCtx.store s) := by
  intro fuel
  induction fuel with
  | zero => intro memo s s' h e r _ _ _ hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro memo s s' h e r hok hd hm hrun
    rw [Ind.bvarBoundGoSh] at hrun
    revert hrun
    cases hlk : memo[h]? with
    | some r₀ =>
      intro hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      obtain ⟨e', he', hr⟩ := hm h r₀ hlk
      rw [hd] at he'
      cases Option.some.inj he'
      exact ⟨rfl, hr, hm⟩
    | none =>
      intro hrun
      obtain ⟨v, s₁, hv, h2⟩ := AM.bind_ok hrun
      obtain ⟨hs1, hw⟩ := view_run_rc' hv
      subst s₁
      have fin : ∀ {s₂ : σ} {q : Nat × Std.HashMap Handle Nat}, s₂ = s → q.1 = e.bvarBound →
          RMemoOK_rc' Expr.bvarBound q.2 (IndCtx.store s) →
          (pure (q.1, q.2.insert h q.1) : AM σ (Nat × Std.HashMap Handle Nat)) s₂
            = .ok (r, s') →
          s' = s ∧ r.1 = e.bvarBound ∧ RMemoOK_rc' Expr.bvarBound r.2 (IndCtx.store s) := by
        intro s₂ q hs hq hmq hz
        obtain ⟨hr, hs'⟩ := AM.pure_ok hz
        subst hr
        exact ⟨hs'.trans hs, hq, hmq.insert hd hq⟩
      have leaf : ∀ {b : Nat}, b = e.bvarBound →
          ((pure (b, memo) : AM σ (Nat × Std.HashMap Handle Nat)) >>=
            fun p => pure (p.1, p.2.insert h p.1)) s = .ok (r, s') →
          s' = s ∧ r.1 = e.bvarBound ∧ RMemoOK_rc' Expr.bvarBound r.2 (IndCtx.store s) := by
        intro b hb hz
        obtain ⟨q, s₂, k1, k2⟩ := AM.bind_ok hz
        obtain ⟨hq, hs2⟩ := AM.pure_ok k1
        subst hq
        exact fin hs2 hb hm k2
      cases v with
      | bvar j =>
        obtain rfl := denote_bvar_inv_rc' hok.wf hw hd
        exact leaf rfl h2
      | fvar k ty =>
        obtain ⟨t, rfl, -⟩ := denote_fvar_inv_rc' hok.wf hw hd
        exact leaf rfl h2
      | sort u =>
        obtain ⟨l, rfl, -⟩ := denote_sort_inv_rc' hok.wf hw hd
        exact leaf rfl h2
      | const n us =>
        obtain ⟨nn, lus, rfl, -, -⟩ := denote_const_inv_rc' hok.wf hw hd
        exact leaf rfl h2
      | natLit n =>
        obtain rfl := denote_natLit_inv_rc' hok.wf hw hd
        exact leaf rfl h2
      | strLit x =>
        obtain ⟨l, rfl, -⟩ := denote_strLit_inv_rc' hok.wf hw hd
        exact leaf rfl h2
      | app f a =>
        obtain ⟨ef, ea, rfl, hf, ha⟩ := denote_app_inv_rc' hok.wf hw hd
        dsimp only at h2
        obtain ⟨q1, s₃, k1, k2⟩ := AM.bind_ok h2
        obtain ⟨hs3, hq1, hm1⟩ := ih memo hok hf hm k1
        subst s₃
        obtain ⟨rf, m1⟩ := q1
        dsimp only at k2 hq1 hm1
        obtain ⟨q2, s₄, k3, k4⟩ := AM.bind_ok k2
        obtain ⟨hs4, hq2, hm2⟩ := ih m1 hok ha hm1 k3
        subst s₄
        obtain ⟨ra, m2⟩ := q2
        dsimp only at k4 hq2 hm2
        obtain ⟨q, s₅, k5, k6⟩ := AM.bind_ok k4
        obtain ⟨hq, hs5⟩ := AM.pure_ok k5
        subst hq
        exact fin hs5 (by simp only [Expr.bvarBound, hq1, hq2]) hm2 k6
      | lam ty b =>
        obtain ⟨et, eb, rfl, ht, hb⟩ := denote_lam_inv_rc' hok.wf hw hd
        dsimp only at h2
        obtain ⟨q1, s₃, k1, k2⟩ := AM.bind_ok h2
        obtain ⟨hs3, hq1, hm1⟩ := ih memo hok ht hm k1
        subst s₃
        obtain ⟨rt, m1⟩ := q1
        dsimp only at k2 hq1 hm1
        obtain ⟨q2, s₄, k3, k4⟩ := AM.bind_ok k2
        obtain ⟨hs4, hq2, hm2⟩ := ih m1 hok hb hm1 k3
        subst s₄
        obtain ⟨rb, m2⟩ := q2
        dsimp only at k4 hq2 hm2
        obtain ⟨q, s₅, k5, k6⟩ := AM.bind_ok k4
        obtain ⟨hq, hs5⟩ := AM.pure_ok k5
        subst hq
        exact fin hs5 (by simp only [Expr.bvarBound, hq1, hq2]) hm2 k6
      | forallE ty b =>
        obtain ⟨et, eb, rfl, ht, hb⟩ := denote_forallE_inv_rc' hok.wf hw hd
        dsimp only at h2
        obtain ⟨q1, s₃, k1, k2⟩ := AM.bind_ok h2
        obtain ⟨hs3, hq1, hm1⟩ := ih memo hok ht hm k1
        subst s₃
        obtain ⟨rt, m1⟩ := q1
        dsimp only at k2 hq1 hm1
        obtain ⟨q2, s₄, k3, k4⟩ := AM.bind_ok k2
        obtain ⟨hs4, hq2, hm2⟩ := ih m1 hok hb hm1 k3
        subst s₄
        obtain ⟨rb, m2⟩ := q2
        dsimp only at k4 hq2 hm2
        obtain ⟨q, s₅, k5, k6⟩ := AM.bind_ok k4
        obtain ⟨hq, hs5⟩ := AM.pure_ok k5
        subst hq
        exact fin hs5 (by simp only [Expr.bvarBound, hq1, hq2]) hm2 k6
      | letE ty w b =>
        obtain ⟨et, ev, eb, rfl, ht, hv', hb⟩ := denote_letE_inv_rc' hok.wf hw hd
        dsimp only at h2
        obtain ⟨q1, s₃, k1, k2⟩ := AM.bind_ok h2
        obtain ⟨hs3, hq1, hm1⟩ := ih memo hok ht hm k1
        subst s₃
        obtain ⟨rt, m1⟩ := q1
        dsimp only at k2 hq1 hm1
        obtain ⟨q2, s₄, k3, k4⟩ := AM.bind_ok k2
        obtain ⟨hs4, hq2, hm2⟩ := ih m1 hok hv' hm1 k3
        subst s₄
        obtain ⟨rv, m2⟩ := q2
        dsimp only at k4 hq2 hm2
        obtain ⟨q3, s₅, k5, k6⟩ := AM.bind_ok k4
        obtain ⟨hs5, hq3, hm3⟩ := ih m2 hok hb hm2 k5
        subst s₅
        obtain ⟨rb, m3⟩ := q3
        dsimp only at k6 hq3 hm3
        obtain ⟨q, s₆, k7, k8⟩ := AM.bind_ok k6
        obtain ⟨hq, hs6⟩ := AM.pure_ok k7
        subst hq
        exact fin hs6 (by simp only [Expr.bvarBound, hq1, hq2, hq3]) hm3 k8
      | proj sn k sub =>
        obtain ⟨nn, es, rfl, -, hs⟩ := denote_proj_inv_rc' hok.wf hw hd
        dsimp only at h2
        obtain ⟨q, s₃, k1, k2⟩ := AM.bind_ok h2
        obtain ⟨hs3, hq, hmq⟩ := ih memo hok hs hm k1
        subst s₃
        exact fin rfl (by simp only [Expr.bvarBound, hq]) hmq k2

theorem fvarRangeGoSh_run_rc' : ∀ (fuel : Nat) (memo : Std.HashMap Handle Nat) {s s' : σ}
    {h : Handle} {e : Expr} {r : Nat × Std.HashMap Handle Nat}, StateOK s →
    (IndCtx.store s).decodeE h = some e → RMemoOK_rc' Expr.fvarRange memo (IndCtx.store s) →
    Ind.fvarRangeGoSh memo fuel h s = .ok (r, s') →
    s' = s ∧ r.1 = e.fvarRange ∧ RMemoOK_rc' Expr.fvarRange r.2 (IndCtx.store s) := by
  intro fuel
  induction fuel with
  | zero => intro memo s s' h e r _ _ _ hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro memo s s' h e r hok hd hm hrun
    rw [Ind.fvarRangeGoSh] at hrun
    revert hrun
    cases hlk : memo[h]? with
    | some r₀ =>
      intro hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      obtain ⟨e', he', hr⟩ := hm h r₀ hlk
      rw [hd] at he'
      cases Option.some.inj he'
      exact ⟨rfl, hr, hm⟩
    | none =>
      intro hrun
      obtain ⟨v, s₁, hv, h2⟩ := AM.bind_ok hrun
      obtain ⟨hs1, hw⟩ := view_run_rc' hv
      subst s₁
      have fin : ∀ {s₂ : σ} {q : Nat × Std.HashMap Handle Nat}, s₂ = s → q.1 = e.fvarRange →
          RMemoOK_rc' Expr.fvarRange q.2 (IndCtx.store s) →
          (pure (q.1, q.2.insert h q.1) : AM σ (Nat × Std.HashMap Handle Nat)) s₂
            = .ok (r, s') →
          s' = s ∧ r.1 = e.fvarRange ∧ RMemoOK_rc' Expr.fvarRange r.2 (IndCtx.store s) := by
        intro s₂ q hs hq hmq hz
        obtain ⟨hr, hs'⟩ := AM.pure_ok hz
        subst hr
        exact ⟨hs'.trans hs, hq, hmq.insert hd hq⟩
      have leaf : ∀ {b : Nat}, b = e.fvarRange →
          ((pure (b, memo) : AM σ (Nat × Std.HashMap Handle Nat)) >>=
            fun p => pure (p.1, p.2.insert h p.1)) s = .ok (r, s') →
          s' = s ∧ r.1 = e.fvarRange ∧ RMemoOK_rc' Expr.fvarRange r.2 (IndCtx.store s) := by
        intro b hb hz
        obtain ⟨q, s₂, k1, k2⟩ := AM.bind_ok hz
        obtain ⟨hq, hs2⟩ := AM.pure_ok k1
        subst hq
        exact fin hs2 hb hm k2
      cases v with
      | bvar j =>
        obtain rfl := denote_bvar_inv_rc' hok.wf hw hd
        exact leaf rfl h2
      | fvar k ty =>
        obtain ⟨t, rfl, -⟩ := denote_fvar_inv_rc' hok.wf hw hd
        exact leaf rfl h2
      | sort u =>
        obtain ⟨l, rfl, -⟩ := denote_sort_inv_rc' hok.wf hw hd
        exact leaf rfl h2
      | const n us =>
        obtain ⟨nn, lus, rfl, -, -⟩ := denote_const_inv_rc' hok.wf hw hd
        exact leaf rfl h2
      | natLit n =>
        obtain rfl := denote_natLit_inv_rc' hok.wf hw hd
        exact leaf rfl h2
      | strLit x =>
        obtain ⟨l, rfl, -⟩ := denote_strLit_inv_rc' hok.wf hw hd
        exact leaf rfl h2
      | app f a =>
        obtain ⟨ef, ea, rfl, hf, ha⟩ := denote_app_inv_rc' hok.wf hw hd
        dsimp only at h2
        obtain ⟨q1, s₃, k1, k2⟩ := AM.bind_ok h2
        obtain ⟨hs3, hq1, hm1⟩ := ih memo hok hf hm k1
        subst s₃
        obtain ⟨rf, m1⟩ := q1
        dsimp only at k2 hq1 hm1
        obtain ⟨q2, s₄, k3, k4⟩ := AM.bind_ok k2
        obtain ⟨hs4, hq2, hm2⟩ := ih m1 hok ha hm1 k3
        subst s₄
        obtain ⟨ra, m2⟩ := q2
        dsimp only at k4 hq2 hm2
        obtain ⟨q, s₅, k5, k6⟩ := AM.bind_ok k4
        obtain ⟨hq, hs5⟩ := AM.pure_ok k5
        subst hq
        exact fin hs5 (by simp only [Expr.fvarRange, hq1, hq2]) hm2 k6
      | lam ty b =>
        obtain ⟨et, eb, rfl, ht, hb⟩ := denote_lam_inv_rc' hok.wf hw hd
        dsimp only at h2
        obtain ⟨q1, s₃, k1, k2⟩ := AM.bind_ok h2
        obtain ⟨hs3, hq1, hm1⟩ := ih memo hok ht hm k1
        subst s₃
        obtain ⟨rt, m1⟩ := q1
        dsimp only at k2 hq1 hm1
        obtain ⟨q2, s₄, k3, k4⟩ := AM.bind_ok k2
        obtain ⟨hs4, hq2, hm2⟩ := ih m1 hok hb hm1 k3
        subst s₄
        obtain ⟨rb, m2⟩ := q2
        dsimp only at k4 hq2 hm2
        obtain ⟨q, s₅, k5, k6⟩ := AM.bind_ok k4
        obtain ⟨hq, hs5⟩ := AM.pure_ok k5
        subst hq
        exact fin hs5 (by simp only [Expr.fvarRange, hq1, hq2]) hm2 k6
      | forallE ty b =>
        obtain ⟨et, eb, rfl, ht, hb⟩ := denote_forallE_inv_rc' hok.wf hw hd
        dsimp only at h2
        obtain ⟨q1, s₃, k1, k2⟩ := AM.bind_ok h2
        obtain ⟨hs3, hq1, hm1⟩ := ih memo hok ht hm k1
        subst s₃
        obtain ⟨rt, m1⟩ := q1
        dsimp only at k2 hq1 hm1
        obtain ⟨q2, s₄, k3, k4⟩ := AM.bind_ok k2
        obtain ⟨hs4, hq2, hm2⟩ := ih m1 hok hb hm1 k3
        subst s₄
        obtain ⟨rb, m2⟩ := q2
        dsimp only at k4 hq2 hm2
        obtain ⟨q, s₅, k5, k6⟩ := AM.bind_ok k4
        obtain ⟨hq, hs5⟩ := AM.pure_ok k5
        subst hq
        exact fin hs5 (by simp only [Expr.fvarRange, hq1, hq2]) hm2 k6
      | letE ty w b =>
        obtain ⟨et, ev, eb, rfl, ht, hv', hb⟩ := denote_letE_inv_rc' hok.wf hw hd
        dsimp only at h2
        obtain ⟨q1, s₃, k1, k2⟩ := AM.bind_ok h2
        obtain ⟨hs3, hq1, hm1⟩ := ih memo hok ht hm k1
        subst s₃
        obtain ⟨rt, m1⟩ := q1
        dsimp only at k2 hq1 hm1
        obtain ⟨q2, s₄, k3, k4⟩ := AM.bind_ok k2
        obtain ⟨hs4, hq2, hm2⟩ := ih m1 hok hv' hm1 k3
        subst s₄
        obtain ⟨rv, m2⟩ := q2
        dsimp only at k4 hq2 hm2
        obtain ⟨q3, s₅, k5, k6⟩ := AM.bind_ok k4
        obtain ⟨hs5, hq3, hm3⟩ := ih m2 hok hb hm2 k5
        subst s₅
        obtain ⟨rb, m3⟩ := q3
        dsimp only at k6 hq3 hm3
        obtain ⟨q, s₆, k7, k8⟩ := AM.bind_ok k6
        obtain ⟨hq, hs6⟩ := AM.pure_ok k7
        subst hq
        exact fin hs6 (by simp only [Expr.fvarRange, hq1, hq2, hq3]) hm3 k8
      | proj sn k sub =>
        obtain ⟨nn, es, rfl, -, hs⟩ := denote_proj_inv_rc' hok.wf hw hd
        dsimp only at h2
        obtain ⟨q, s₃, k1, k2⟩ := AM.bind_ok h2
        obtain ⟨hs3, hq, hmq⟩ := ih memo hok hs hm k1
        subst s₃
        exact fin rfl (by simp only [Expr.fvarRange, hq]) hmq k2

/-- con-ron `bvarB_pstep`: M1's
header field, or on the saturated branch the memoized walk; read-only. -/
theorem bvarB_pstep_rc' {fuel : Nat} {s₀ s' : σ} {e : Handle} {eP : Expr}
    {r : Nat} (hok : StateOK s₀) (hd : Store.decodeE (IndCtx.store s₀) e = some eP)
    (hrun : Ind.bvarB fuel e s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ (IndCtx.store s') = (IndCtx.store s₀) ∧ r = Expr.bvarB eP := by
  rw [Expr.bvarB_eq]
  unfold Ind.bvarB at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := getStore_run_rc' h1
  rw [hst1, hs1] at h2
  revert h2
  cases hv : (IndCtx.store s₀).viewE? e with
  | none => intro h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some w =>
    intro h2
    obtain ⟨hle, hlt⟩ := lbr_spec hok.wf hd
    dsimp only at h2
    split at h2
    · rename_i hsat
      obtain ⟨p, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, hp, -⟩ := bvarBoundGoSh_run_rc' fuel ∅ hok hd RMemoOK_rc'.empty h3
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
      exact ⟨PStep.refl hok, rfl, hp⟩
    · rename_i hsat
      have hne : (IndCtx.store s₀).lbr e ≠ satLbr := by simpa using hsat
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨PStep.refl hok, rfl, hlt (Nat.lt_of_le_of_ne hle hne)⟩

/-- con-ron `fvarB_pstep`: the model's memoized walk always (M1 keeps no range field);
read-only. -/
theorem fvarB_pstep_rc' {fuel : Nat} {s₀ s' : σ} {e : Handle} {eP : Expr}
    {r : Nat} (hok : StateOK s₀) (hd : Store.decodeE (IndCtx.store s₀) e = some eP)
    (hrun : Ind.fvarB fuel e s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ (IndCtx.store s') = (IndCtx.store s₀) ∧ r = Expr.fvarB eP := by
  rw [Expr.fvarB_eq]
  unfold Ind.fvarB at hrun
  obtain ⟨p, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hp, -⟩ := fvarRangeGoSh_run_rc' fuel ∅ hok hd RMemoOK_rc'.empty h1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
  exact ⟨PStep.refl hok, rfl, hp⟩

/-! #### The knot's entry points, at the core grade (from the law `hI`) -/

/-- con-ron `infer_crun`. -/
theorem infer_crun_rc' {env : Env} {fe : EnvV} (henv : EnvWF env) {s s' : σ} {μ : CheckMode}
    {fuel d : Nat} {h r : Handle} {e : Expr} (hok : CheckOK Pf env fe s)
    (hd : Store.decodeE (IndCtx.store s) h = some e) (hw : Expr.WScoped d e)
    (hrun : (Ind.inferTypeCore μ fe fuel d h : AM σ Handle) s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ ∃ v, Store.decodeE (IndCtx.store s') r = some v ∧
      Expr.WScoped d v ∧ FOk ((pureOps .verified).inferType env d e) v := by
  obtain ⟨hk', hx, v, hv, hwv, hF⟩ := (hI (σ := σ)).infer henv hok.kok hd hw hrun
  exact ⟨⟨⟨⟨(hI (σ := σ)).wf hk'⟩, hk', hok.ext⟩, hx⟩, v, hv, hwv, hF⟩

/-- con-ron `defeq_crun`. -/
theorem defeq_crun_rc' {env : Env} {fe : EnvV} (henv : EnvWF env) {s s' : σ} {μ : CheckMode}
    {fuel d : Nat} {a b : Handle} {ea eb : Expr} {x : Bool} (hok : CheckOK Pf env fe s)
    (ha : Store.decodeE (IndCtx.store s) a = some ea)
    (hb : Store.decodeE (IndCtx.store s) b = some eb)
    (hwa : Expr.WScoped d ea) (hwb : Expr.WScoped d eb)
    (hrun : (Ind.isDefEqCore μ fe fuel d a b : AM σ Bool) s = .ok (x, s')) :
    CoreStep Pf env fe s s' ∧ FOk ((pureOps .verified).isDefEq env d ea eb) x := by
  obtain ⟨hk', hx, hF⟩ := (hI (σ := σ)).defeq henv hok.kok ha hb hwa hwb hrun
  exact ⟨⟨⟨⟨(hI (σ := σ)).wf hk'⟩, hk', hok.ext⟩, hx⟩, hF⟩

/-- con-ron `lvlEq?_crun`. -/
theorem lvlEq?_crun_rc' {env : Env} {fe : EnvV} {s s' : σ} {u v : Handle} {lu lv : Level}
    {r : Option Bool} (hok : CheckOK Pf env fe s)
    (hu : Store.decodeL (IndCtx.store s) u = some lu)
    (hv : Store.decodeL (IndCtx.store s) v = some lv)
    (hrun : (Ind.lvlEq? u v : AM σ (Option Bool)) s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ r = some (Level.isEquiv lu lv) := by
  obtain ⟨hk', hx, hr⟩ := (hI (σ := σ)).isEquivL hok.kok hu hv hrun
  exact ⟨⟨⟨⟨(hI (σ := σ)).wf hk'⟩, hk', hok.ext⟩, hx⟩, hr⟩

/-- con-ron `denoteCIList_mono`. -/
theorem denoteCIList_mono_rc' {st st' : Store} (hx : Store.Ext st st') :
    ∀ (cs : List CInfoH) (xs : List ConstantInfo),
      denoteCIList st cs = some xs → denoteCIList st' cs = some xs := by
  intro cs xs h
  rw [denoteCIList_eq_mapM] at h ⊢
  exact mapM_option_ext_rc' (fun _ _ hd => decCI_ext hx hd) cs xs h

theorem viewLs_run_rc' {s s' : σ} {h : Handle} {r : List Handle}
    (hrun : (Ind.viewLs h : AM σ (List Handle)) s = .ok (r, s')) :
    s' = s ∧ (IndCtx.store s).viewLs? h = some r := by
  unfold Ind.viewLs at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_rc' hg
  subst s₁
  cases hw : (IndCtx.store s).viewLs? h with
  | none => rw [hw] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hw] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

theorem find?_run_rc' {s s' : σ} {fe : EnvV} {n : Handle} {o : Option CInfoH}
    (hrun : (EnvV.find? fe n : AM σ (Option CInfoH)) s = .ok (o, s')) :
    s' = s ∧ o = EnvV.findV (IndCtx.store s) fe n := by
  unfold EnvV.find? at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_run_rc' h1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
  exact ⟨rfl, rfl⟩

/-- copy of PosWalks' `mapM_option_getElem?`: `Option`'s `mapM` at an index, as the `Option`
lift. -/
theorem mapM_option_getElem?_rc' {α β : Type} {f : α → Option β} {st : Store} :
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

theorem denoteLList_eq_decodeLList_rc' (st : Store) :
    ∀ hs : List Handle, denoteLList st hs = st.decodeLList hs
  | [] => rfl
  | h :: hs => by
    simp only [denoteLList, Store.decodeLList, denoteLList_eq_decodeLList_rc' st hs]
    cases st.decodeL h <;> cases st.decodeLList hs <;> rfl

/-- con-ron `denoteLs_of_view`: a level-list handle's node, read back as the list. -/
theorem decLs_of_view_rc' {st : Store} {h : Handle} {lv : List Handle} {us : List Level}
    (hv : st.viewLs? h = some lv) (hd : st.decodeLs h = some us) : st.decLs lv = some us := by
  obtain ⟨hs, hv', -, hl⟩ := decodeLs_inv hd
  rw [hv] at hv'; cases Option.some.inj hv'
  unfold Store.decLs
  rw [← denoteLList_eq_mapM, denoteLList_eq_decodeLList_rc']; exact hl

theorem exprTag_const_rc' {e : Expr} (h : (exprTag_rc' e == Ind.ETag.const) = true) :
    ∃ n us, e = .const n us := by
  cases e <;> first | exact ⟨_, _, rfl⟩ | (simp [exprTag_rc'] at h)

/-- copy of PosWalks' `mapM_RE_P`: `List.mapM` of an expression map over a denoting handle list. -/
theorem mapM_RE_P_rc' {F : Handle → AM σ Handle} {G : Expr → Expr} (Q : Store → Prop)
    (hQ : ∀ {st st' : Store}, Store.Ext st st' → Q st → Q st')
    (hF : ∀ (e : Handle) (eP : Expr),
      PSpecP σ (fun st => Q st ∧ Store.decodeE st e = some eP) (F e) (RE (G eP))) :
    ∀ (xs : List Handle) (xsP : List Expr),
      PSpecP σ (fun st => Q st ∧ denoteEList st xs = some xsP) (xs.mapM F)
        (REL (xsP.map G)) := by
  intro xs
  induction xs with
  | nil =>
    intro xsP s₀ s' r hok hpre hrun
    obtain ⟨-, hx⟩ := hpre
    simp only [denoteEList, Option.some.injEq] at hx
    subst hx
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons x xs ih =>
    intro xsP s₀ s' r hok hpre hrun
    obtain ⟨hq, hx⟩ := hpre
    obtain ⟨xP, xsP', h1, h2, rfl⟩ := denoteEList_cons_inv_rc' hx
    simp only [List.mapM_cons] at hrun
    obtain ⟨y, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hy⟩ := hF x xP s₀ s1 y hok ⟨hq, h1⟩ k1
    obtain ⟨ys, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hys⟩ := ih xsP' s1 s2 ys p1.ok
      ⟨hQ p1.ext hq, denoteEList_ext_rc' p1.ext _ _ h2⟩ k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1.trans p2, ?_⟩
    apply REL_of_denote_rc'
    simp only [List.map_cons]
    exact denoteEList_cons_rc' (decodeE_ext p2.ext hy) (denote_of_REL_rc' hys)

/-- con-ron `beq_nhandleList_eq`: a name-handle-list `==` is the names' (M1's `beq_decodeN`). -/
theorem beq_nhandleList_eq_rc' {st : Store} (hwf : st.WF) :
    ∀ {as bs : List Handle} {xs ys : List ConLeche.Name},
      denoteNList st as = some xs → denoteNList st bs = some ys → (as == bs) = (xs == ys) := by
  intro as
  induction as with
  | nil =>
    intro bs xs ys ha hb
    simp only [denoteNList, Option.some.injEq] at ha
    subst ha
    cases bs with
    | nil => simp only [denoteNList, Option.some.injEq] at hb; subst hb; rfl
    | cons b bs' =>
      simp only [denoteNList] at hb
      cases h1 : st.decodeN b <;> cases h2 : denoteNList st bs' <;> rw [h1, h2] at hb <;>
        simp at hb
      subst hb; rfl
  | cons a as ih =>
    intro bs xs ys ha hb
    simp only [denoteNList] at ha
    cases h1 : st.decodeN a with
    | none => rw [h1] at ha; simp at ha
    | some x =>
      cases h2 : denoteNList st as with
      | none => rw [h1, h2] at ha; simp at ha
      | some xs' =>
        rw [h1, h2] at ha
        obtain rfl := Option.some.inj ha
        cases bs with
        | nil => simp only [denoteNList, Option.some.injEq] at hb; subst hb; rfl
        | cons b bs' =>
          simp only [denoteNList] at hb
          cases h3 : st.decodeN b with
          | none => rw [h3] at hb; simp at hb
          | some y =>
            cases h4 : denoteNList st bs' with
            | none => rw [h3, h4] at hb; simp at hb
            | some ys' =>
              rw [h3, h4] at hb
              obtain rfl := Option.some.inj hb
              simp only [List.cons_beq_cons, beq_handle_eq_rc' hwf h1 h3, ih h2 h4]

/-- con-ron `nameNodup_spec`: the model's handle test is con-leche's name test. -/
theorem nameNodup_spec_rc' {st : Store} (hwf : st.WF) :
    ∀ (hs : List Handle) (ns : List ConLeche.Name), denoteNList st hs = some ns →
      Ind.nameNodup hs = ConLeche.Name.nodup ns
  | [], ns, h => by
    simp only [denoteNList, Option.some.injEq] at h
    subst h; rfl
  | a :: as, ns, h => by
    simp only [denoteNList] at h
    cases h1 : st.decodeN a with
    | none => rw [h1] at h; exact nomatch h
    | some y =>
      cases h2 : denoteNList st as with
      | none => rw [h1, h2] at h; exact nomatch h
      | some ys =>
        rw [h1, h2] at h
        obtain rfl := (Option.some.inj h).symm
        simp only [Ind.nameNodup, ConLeche.Name.nodup, contains_handle_eq_rc' hwf h1 h2,
          nameNodup_spec_rc' hwf as ys h2]

/-- con-ron `dCtors_names`: a denoted constructor list's names, denoted. -/
theorem dCtors_names_rc' {st : Store} :
    ∀ {cs : List (CValH × Nat)} {csP : List (ConstantVal × Nat)}, dCtors st cs = some csP →
      denoteNList st (cs.map (·.1.name)) = some (csP.map (·.1.name))
  | [], csP, h => by
    simp only [dCtors, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | c :: cs, csP, h => by
    simp only [dCtors] at h
    obtain ⟨cP, csP', rfl, hc, hcs⟩ := mapM_option_cons_inv_rc' h
    simp only [dCtor, Option.map_eq_some_iff] at hc
    obtain ⟨v, hv, rfl⟩ := hc
    have ih := dCtors_names_rc' (st := st) (cs := cs) hcs
    simp only [List.map_cons, denoteNList, decCV_name_rc' hv, ih]

theorem unwrapOr_ok_rc' {α : Type} {o : Option α} {e : Ind.CheckError} {a : α}
    {s s' : σ} (h : Ind.unwrapOr o e s = .ok (a, s')) : o = some a ∧ s' = s := by
  cases o with
  | none => exact absurd h (fun hc => AM.fail_ok hc)
  | some x =>
    simp only [Ind.unwrapOr] at h
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    exact ⟨rfl, rfl⟩

theorem liftFueled_ok_rc' {α : Type} {w : String} {o : Option α} {a : α}
    {s s' : σ} (h : Ind.liftFueled w o s = .ok (a, s')) : o = some a ∧ s' = s := by
  cases o with
  | none => exact absurd h (fun hc => AM.fail_ok hc)
  | some x =>
    simp only [Ind.liftFueled] at h
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    exact ⟨rfl, rfl⟩

/-- con-ron `allM_E_pstep`: `List.allM` of a pure-grade test over a denoting list. -/
theorem allM_E_pstep_rc' {f : Handle → AM σ Bool} {F : Expr → Bool} (Q : Store → Prop)
    (hQx : ∀ {st st' : Store}, Store.Ext st st' → Q st → Q st')
    (hf : ∀ (e : Handle) (eP : Expr) (s₀ s' : σ) (b : Bool), StateOK s₀ →
      Q (IndCtx.store s₀) → Store.decodeE (IndCtx.store s₀) e = some eP → f e s₀ = .ok (b, s') →
      PStep s₀ s' ∧ b = F eP) :
    ∀ (hs : List Handle) (xs : List Expr) (s₀ s' : σ) (b : Bool),
      StateOK s₀ → Q (IndCtx.store s₀) → denoteEList (IndCtx.store s₀) hs = some xs →
      hs.allM f s₀ = .ok (b, s') → PStep s₀ s' ∧ b = xs.all F := by
  intro hs
  induction hs with
  | nil =>
    intro xs s₀ s' b hok _ h hrun
    simp only [denoteEList, Option.some.injEq] at h
    subst h
    rw [List.allM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons e es ih =>
    intro xs s₀ s' b hok hq h hrun
    simp only [denoteEList] at h
    cases he : Store.decodeE (IndCtx.store s₀) e with
    | none => rw [he] at h; simp at h
    | some eP =>
      cases hes : denoteEList (IndCtx.store s₀) es with
      | none => rw [he, hes] at h; simp at h
      | some esP =>
        rw [he, hes] at h
        obtain rfl := (Option.some.inj h).symm
        rw [List.allM_cons] at hrun
        obtain ⟨c, s1, k1, z1⟩ := AM.bind_ok hrun
        obtain ⟨p1, hc⟩ := hf e eP s₀ s1 c hok hq he k1
        cases c with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at z1
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
          refine ⟨p1, ?_⟩
          simp only [List.all_cons, ← hc, Bool.false_and]
        | true =>
          simp only [↓reduceIte] at z1
          obtain ⟨p2, hb⟩ := ih esP s1 s' b p1.ok (hQx p1.ext hq)
            (denoteEList_ext_rc' p1.ext _ _ hes) z1
          refine ⟨p1.trans p2, ?_⟩
          simp only [List.all_cons, ← hc, Bool.true_and, hb]

/-- con-ron `anyM_E_pstep`: `List.anyM` of a pure-grade test over a denoting list. -/
theorem anyM_E_pstep_rc' {f : Handle → AM σ Bool} {F : Expr → Bool} (Q : Store → Prop)
    (hQx : ∀ {st st' : Store}, Store.Ext st st' → Q st → Q st')
    (hf : ∀ (e : Handle) (eP : Expr) (s₀ s' : σ) (b : Bool), StateOK s₀ →
      Q (IndCtx.store s₀) → Store.decodeE (IndCtx.store s₀) e = some eP → f e s₀ = .ok (b, s') →
      PStep s₀ s' ∧ b = F eP) :
    ∀ (hs : List Handle) (xs : List Expr) (s₀ s' : σ) (b : Bool),
      StateOK s₀ → Q (IndCtx.store s₀) → denoteEList (IndCtx.store s₀) hs = some xs →
      hs.anyM f s₀ = .ok (b, s') → PStep s₀ s' ∧ b = xs.any F := by
  intro hs
  induction hs with
  | nil =>
    intro xs s₀ s' b hok _ h hrun
    simp only [denoteEList, Option.some.injEq] at h
    subst h
    rw [List.anyM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons e es ih =>
    intro xs s₀ s' b hok hq h hrun
    simp only [denoteEList] at h
    cases he : Store.decodeE (IndCtx.store s₀) e with
    | none => rw [he] at h; simp at h
    | some eP =>
      cases hes : denoteEList (IndCtx.store s₀) es with
      | none => rw [he, hes] at h; simp at h
      | some esP =>
        rw [he, hes] at h
        obtain rfl := (Option.some.inj h).symm
        rw [List.anyM_cons] at hrun
        obtain ⟨c, s1, k1, z1⟩ := AM.bind_ok hrun
        obtain ⟨p1, hc⟩ := hf e eP s₀ s1 c hok hq he k1
        cases c with
        | true =>
          simp only [↓reduceIte] at z1
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
          refine ⟨p1, ?_⟩
          simp only [List.any_cons, ← hc, Bool.true_or]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at z1
          obtain ⟨p2, hb⟩ := ih esP s1 s' b p1.ok (hQx p1.ext hq)
            (denoteEList_ext_rc' p1.ext _ _ hes) z1
          refine ⟨p1.trans p2, ?_⟩
          simp only [List.any_cons, ← hc, Bool.false_or, hb]

end BaseRC

/-! ## The class record, denoted -/

@[expose] def dMajor (st : Store) (m : Ind.TargetMajor) : Option ConLeche.TargetMajor := do
  let ind ← Store.decodeN st m.ind
  let lvls ← Store.decodeLs st m.lvls
  let ds ← denoteEList st m.ds
  let ctors ← dCtors st m.ctors
  let nfs ← m.nfs.mapM (dCtorNf st)
  let pfvs ← denoteEList st m.pfvs
  pure ⟨ind, lvls, ds, m.nPc, m.nIdx, ctors, m.member, nfs, pfvs⟩

theorem dMajor_ext : DExt dMajor := by
  intro st st' hx m y h
  simp only [dMajor] at h ⊢
  cases h1 : Store.decodeN st m.ind with
  | none => rw [h1] at h; exact nomatch h
  | some a =>
  cases h2 : Store.decodeLs st m.lvls with
  | none => rw [h1, h2] at h; exact nomatch h
  | some b =>
  cases h3 : denoteEList st m.ds with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some c =>
  cases h4 : dCtors st m.ctors with
  | none => rw [h1, h2, h3, h4] at h; exact nomatch h
  | some d =>
  cases h5 : m.nfs.mapM (dCtorNf st) with
  | none => rw [h1, h2, h3, h4, h5] at h; exact nomatch h
  | some e =>
  cases h6 : denoteEList st m.pfvs with
  | none => rw [h1, h2, h3, h4, h5, h6] at h; exact nomatch h
  | some f =>
  rw [h1, h2, h3, h4, h5, h6] at h
  rw [denoteN_ext_rc' h1 hx, denoteLs_ext_rc' h2 hx, denoteEList_ext_rc' hx _ _ h3,
    dCtors_ext_rc' hx _ _ h4, show m.nfs.mapM (dCtorNf st') = some e from
      dCtorNf_ext_rc'.list_rc' hx _ _ h5, denoteEList_ext_rc' hx _ _ h6]
  exact h

theorem dMajor_inv {st : Store} {m : Ind.TargetMajor} {mP : ConLeche.TargetMajor}
    (h : dMajor st m = some mP) :
    Store.decodeN st m.ind = some mP.ind ∧ Store.decodeLs st m.lvls = some mP.lvls ∧
      denoteEList st m.ds = some mP.ds ∧ m.nPc = mP.nPc ∧ m.nIdx = mP.nIdx ∧
      dCtors st m.ctors = some mP.ctors ∧ m.member = mP.member ∧
      m.nfs.mapM (dCtorNf st) = some mP.nfs ∧
      denoteEList st m.pfvs = some mP.pfvs := by
  simp only [dMajor] at h
  cases h1 : Store.decodeN st m.ind with
  | none => rw [h1] at h; exact nomatch h
  | some a =>
  cases h2 : Store.decodeLs st m.lvls with
  | none => rw [h1, h2] at h; exact nomatch h
  | some b =>
  cases h3 : denoteEList st m.ds with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some c =>
  cases h4 : dCtors st m.ctors with
  | none => rw [h1, h2, h3, h4] at h; exact nomatch h
  | some d =>
  cases h5 : m.nfs.mapM (dCtorNf st) with
  | none => rw [h1, h2, h3, h4, h5] at h; exact nomatch h
  | some e =>
  cases h6 : denoteEList st m.pfvs with
  | none => rw [h1, h2, h3, h4, h5, h6] at h; exact nomatch h
  | some f =>
  rw [h1, h2, h3, h4, h5, h6] at h
  obtain rfl := (Option.some.inj h).symm
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The member abstraction (`targetAbs`) -/

def TAMemoOK (names : List ConLeche.Name) (lvls : List Level) (holes : List Expr)
    (tbl : Std.HashMap Handle Handle) (st : Store) : Prop :=
  ∀ (k v : Handle), tbl[k]? = some v →
    ∃ e, Store.decodeE st k = some e ∧ Store.decodeE st v = some (ConLeche.targetAbs names lvls holes e)

theorem TAMemoOK.empty {names : List ConLeche.Name} {lvls : List Level}
    {holes : List Expr} {st : Store} : TAMemoOK names lvls holes ∅ st := by
  intro k v h; simp at h

theorem TAMemoOK.ext {names : List ConLeche.Name} {lvls : List Level}
    {holes : List Expr} {tbl : Std.HashMap Handle Handle} {st st' : Store}
    (hx : Store.Ext st st') (h : TAMemoOK names lvls holes tbl st) :
    TAMemoOK names lvls holes tbl st' := by
  intro k v hk
  obtain ⟨e, h1, h2⟩ := h k v hk
  exact ⟨e, denote_ext_rc' h1 hx, denote_ext_rc' h2 hx⟩

theorem TAMemoOK.insert {names : List ConLeche.Name} {lvls : List Level}
    {holes : List Expr} {tbl : Std.HashMap Handle Handle} {st : Store}
    (hm : TAMemoOK names lvls holes tbl st) {h r : Handle} {hP : Expr}
    (hd : Store.decodeE st h = some hP)
    (hr : Store.decodeE st r = some (ConLeche.targetAbs names lvls holes hP)) :
    TAMemoOK names lvls holes (tbl.insert h r) st := by
  intro k v hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq
    cases hk
    rw [← eq_of_beq hbeq]
    exact ⟨hP, hd, hr⟩
  · exact hm k v hk

def TAArgs (names : List Handle) (lvls : Handle) (holes : List Handle)
    (namesP : List ConLeche.Name) (lvlsP : List Level) (holesP : List Expr)
    (st : Store) : Prop :=
  denoteNList st names = some namesP ∧ Store.decodeLs st lvls = some lvlsP ∧
    denoteEList st holes = some holesP

theorem TAArgs.ext {names : List Handle} {lvls : Handle} {holes : List Handle}
    {namesP : List ConLeche.Name} {lvlsP : List Level} {holesP : List Expr}
    {st st' : Store} (hx : Store.Ext st st')
    (h : TAArgs names lvls holes namesP lvlsP holesP st) :
    TAArgs names lvls holes namesP lvlsP holesP st' :=
  ⟨denoteNListE_ext_rc' hx _ _ h.1, denoteLs_ext_rc' h.2.1 hx, denoteEList_ext_rc' hx _ _ h.2.2⟩

theorem targetAbsGo_spec (names : List Handle) (lvls : Handle) (holes : List Handle)
    (namesP : List ConLeche.Name) (lvlsP : List Level) (holesP : List Expr) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle) (hP : Expr),
    PSpec σ (fun st => TAArgs names lvls holes namesP lvlsP holesP st ∧
        Store.decodeE st h = some hP ∧ TAMemoOK namesP lvlsP holesP memo st)
      (Ind.targetAbsGo names lvls holes memo fuel h)
      (fun st r => Store.decodeE st r.1 = some (ConLeche.targetAbs namesP lvlsP holesP hP) ∧
        TAMemoOK namesP lvlsP holesP r.2 st) := by
  intro fuel
  induction fuel with
  | zero =>
    intro memo h hP s₀ s' r hok _ hrun
    simp only [Ind.targetAbsGo] at hrun
    exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro memo h hP s₀ s' r hok hp hrun
    obtain ⟨hA, hd, hm⟩ := hp
    simp only [Ind.targetAbsGo] at hrun
    obtain ⟨v, s₁, hv, h2⟩ := AM.bind_ok hrun
    obtain ⟨hv0, hw⟩ := view_run_rc' hv
    rw [hv0] at h2
    have fin : ∀ {s₂ s₃ : σ} {rr : Handle} {mm : Std.HashMap Handle Handle}
        {r' : Handle × Std.HashMap Handle Handle},
        PStep s₀ s₂ → Store.decodeE (IndCtx.store s₂) rr = some (ConLeche.targetAbs namesP lvlsP holesP hP) →
        TAMemoOK namesP lvlsP holesP mm (IndCtx.store s₂) →
        (pure ((rr, mm.insert h rr) : Handle × Std.HashMap Handle Handle) :
            AM σ (Handle × Std.HashMap Handle Handle)) s₂ = .ok (r', s₃) →
        PStep s₀ s₃ ∧ Store.decodeE (IndCtx.store s₃) r'.1 = some (ConLeche.targetAbs namesP lvlsP holesP hP) ∧
          TAMemoOK namesP lvlsP holesP r'.2 (IndCtx.store s₃) := by
      intro s₂ s₃ rr mm r' hs hb hmm hz
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hz
      exact ⟨hs, hb, TAMemoOK.insert hmm (denote_ext_rc' hd hs.ext) hb⟩
    have hit : ∀ {s₃ : σ} {r₀ : Handle} {r' : Handle × Std.HashMap Handle Handle},
        memo[h]? = some r₀ →
        (pure ((r₀, memo) : Handle × Std.HashMap Handle Handle) :
            AM σ (Handle × Std.HashMap Handle Handle)) s₀ = .ok (r', s₃) →
        PStep s₀ s₃ ∧ Store.decodeE (IndCtx.store s₃) r'.1 = some (ConLeche.targetAbs namesP lvlsP holesP hP) ∧
          TAMemoOK namesP lvlsP holesP r'.2 (IndCtx.store s₃) := by
      intro s₃ r₀ r' hlk hz
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hz
      obtain ⟨e, he, hre⟩ := hm h r₀ hlk
      obtain rfl := Option.some.inj (hd.symm.trans he)
      exact ⟨PStep.refl hok, hre, hm⟩
    cases v
    case bvar j =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain rfl := denote_bvar_inv_rc' hok.wf hw hd
      exact ⟨PStep.refl hok, hd, hm⟩
    case sort u =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨l, rfl, _⟩ := denote_sort_inv_rc' hok.wf hw hd
      exact ⟨PStep.refl hok, hd, hm⟩
    case natLit l =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain rfl := denote_natLit_inv_rc' hok.wf hw hd
      exact ⟨PStep.refl hok, hd, hm⟩
    case strLit l =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨_, rfl, _⟩ := denote_strLit_inv_rc' hok.wf hw hd
      exact ⟨PStep.refl hok, hd, hm⟩
    case fvar k ty =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨t, rfl, _⟩ := denote_fvar_inv_rc' hok.wf hw hd
      exact ⟨PStep.refl hok, hd, hm⟩
    case const n us =>
      obtain ⟨nm, ls, rfl, hn, hl⟩ := denote_const_inv_rc' hok.wf hw hd
      obtain ⟨hnames, hlvls, hholes⟩ := hA
      have hbeq : (us == lvls) = (ls == lvlsP) := beq_lshandle_eq_rc' hok.wf hl hlvls
      have hfi := findIdx_handle_eq_rc' hok.wf hn hnames
      simp only [ConLeche.targetAbs]
      dsimp only at h2
      rw [hbeq] at h2
      by_cases hls : (ls == lvlsP) = true
      · rw [ite_eq_left hls] at h2
        rw [ite_eq_left hls]
        rw [hfi] at h2
        cases ht : namesP.findIdx? (· == nm) with
        | some t =>
          rw [ht] at h2
          dsimp only at h2 ⊢
          obtain ⟨hnone, hsome⟩ := denoteEList_getElem?_rc' hholes t
          cases hg : holes[t]? with
          | none =>
            rw [hg] at h2
            obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
            have hn' : holesP[t]? = none := hnone.1 hg
            refine ⟨PStep.refl hok, ?_, hm⟩
            simp only [List.getD_eq_getElem?_getD, hn', Option.getD_none]
            exact hd
          | some x =>
            rw [hg] at h2
            obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
            obtain ⟨xP, hxP, hx⟩ := hsome x hg
            refine ⟨PStep.refl hok, ?_, hm⟩
            simp only [List.getD_eq_getElem?_getD, hxP, Option.getD_some]
            exact hx
        | none =>
          rw [ht] at h2
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
          exact ⟨PStep.refl hok, hd, hm⟩
      · rw [ite_eq_right hls] at h2
        rw [ite_eq_right hls]
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
        exact ⟨PStep.refl hok, hd, hm⟩
    case app f a =>
      obtain ⟨ef, ea, rfl, hf, ha⟩ := denote_app_inv_rc' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨a2, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo f ef _ _ (a2, m1) hok ⟨hA, hf, hm⟩ hc1
        obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
        obtain ⟨b2, m2⟩ := p2
        obtain ⟨hsB, hrB, hmB⟩ := ih m1 a ea _ _ (b2, m2) hsA.ok
          ⟨hA.ext hsA.ext, denote_ext_rc' ha hsA.ext, hmA⟩ hc2
        obtain ⟨q, sc, hc3, hn3⟩ := AM.bind_ok hn2
        obtain ⟨hsC, hq⟩ := internAppE_run_rc' hsB.ok (denote_ext_rc' hrA hsB.ext) hrB hc3
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin ((hsA.trans hsB).trans hsC) (by rw [hq]; rfl) (hmB.ext hsC.ext) hz
    case lam ty b =>
      obtain ⟨et, eb, rfl, hty, hbd⟩ := denote_lam_inv_rc' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨a2, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo ty et _ _ (a2, m1) hok ⟨hA, hty, hm⟩ hc1
        obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
        obtain ⟨b2, m2⟩ := p2
        obtain ⟨hsB, hrB, hmB⟩ := ih m1 b eb _ _ (b2, m2) hsA.ok
          ⟨hA.ext hsA.ext, denote_ext_rc' hbd hsA.ext, hmA⟩ hc2
        obtain ⟨q, sc, hc3, hn3⟩ := AM.bind_ok hn2
        obtain ⟨hsC, hq⟩ := internLamE_run_rc' hsB.ok (denote_ext_rc' hrA hsB.ext) hrB hc3
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin ((hsA.trans hsB).trans hsC) (by rw [hq]; rfl) (hmB.ext hsC.ext) hz
    case forallE ty b =>
      obtain ⟨et, eb, rfl, hty, hbd⟩ := denote_forallE_inv_rc' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨a2, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo ty et _ _ (a2, m1) hok ⟨hA, hty, hm⟩ hc1
        obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
        obtain ⟨b2, m2⟩ := p2
        obtain ⟨hsB, hrB, hmB⟩ := ih m1 b eb _ _ (b2, m2) hsA.ok
          ⟨hA.ext hsA.ext, denote_ext_rc' hbd hsA.ext, hmA⟩ hc2
        obtain ⟨q, sc, hc3, hn3⟩ := AM.bind_ok hn2
        obtain ⟨hsC, hq⟩ := internForallEE_run_rc' hsB.ok (denote_ext_rc' hrA hsB.ext) hrB hc3
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin ((hsA.trans hsB).trans hsC) (by rw [hq]; rfl) (hmB.ext hsC.ext) hz
    case letE lt lv lb =>
      obtain ⟨et, ev, eb, rfl, hty, hval, hbd⟩ := denote_letE_inv_rc' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨a2, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo lt et _ _ (a2, m1) hok ⟨hA, hty, hm⟩ hc1
        obtain ⟨p2, sb, hc2, hn2⟩ := AM.bind_ok hn1
        obtain ⟨b2, m2⟩ := p2
        obtain ⟨hsB, hrB, hmB⟩ := ih m1 lv ev _ _ (b2, m2) hsA.ok
          ⟨hA.ext hsA.ext, denote_ext_rc' hval hsA.ext, hmA⟩ hc2
        have hAB := hsA.trans hsB
        obtain ⟨p3, sc, hc3, hn3⟩ := AM.bind_ok hn2
        obtain ⟨c2, m3⟩ := p3
        obtain ⟨hsC, hrC, hmC⟩ := ih m2 lb eb _ _ (c2, m3) hsB.ok
          ⟨hA.ext hAB.ext, denote_ext_rc' hbd hAB.ext, hmB⟩ hc3
        obtain ⟨q, sd, hc4, hn4⟩ := AM.bind_ok hn3
        obtain ⟨hsD, hq⟩ := internLetEE_run_rc' hsC.ok
          (denote_ext_rc' hrA (hsB.ext.trans hsC.ext)) (denote_ext_rc' hrB hsC.ext) hrC hc4
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn4
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin ((hAB.trans hsC).trans hsD) (by rw [hq]; rfl) (hmC.ext hsD.ext) hz
    case proj pn pk psub =>
      obtain ⟨nm, es, rfl, hn, hsub⟩ := denote_proj_inv_rc' hok.wf hw hd
      cases hlk : memo[h]? with
      | some r₀ => rw [hlk] at h2; exact hit hlk h2
      | none =>
        rw [hlk] at h2
        obtain ⟨p1, sa, hc1, hn1⟩ := AM.bind_ok h2
        obtain ⟨a2, m1⟩ := p1
        obtain ⟨hsA, hrA, hmA⟩ := ih memo psub es _ _ (a2, m1) hok ⟨hA, hsub, hm⟩ hc1
        obtain ⟨q, sc, hc3, hn3⟩ := AM.bind_ok hn1
        obtain ⟨hsC, hq⟩ := internProjE_run_rc' hsA.ok (denoteN_ext_rc' hn hsA.ext) hrA hc3
        obtain ⟨y, sy, hy, hz⟩ := AM.bind_ok hn3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hy
        exact fin (hsA.trans hsC) (by rw [hq]; rfl) (hmA.ext hsC.ext) hz

theorem targetAbs_spec (names : List Handle) (lvls : Handle) (holes : List Handle)
    (namesP : List ConLeche.Name) (lvlsP : List Level) (holesP : List Expr)
    (e : Handle) (eP : Expr) :
    PSpec σ (fun st => TAArgs names lvls holes namesP lvlsP holesP st ∧
        Store.decodeE st e = some eP)
      (Ind.targetAbs names lvls holes e)
      (RE (ConLeche.targetAbs namesP lvlsP holesP eP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hA, hd⟩ := hp
  simp only [Ind.targetAbs] at hrun
  obtain ⟨q, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hstep, hr, _⟩ := targetAbsGo_spec names lvls holes namesP lvlsP holesP
    Ind.coreWalkFuel ∅ e eP s₀ s₁ q hok ⟨hA, hd, TAMemoOK.empty⟩ h1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
  exact ⟨hstep, hr⟩

/-! ## The holes -/

theorem targetHoles_cons (ty : Expr) (tys : List Expr) (base : Nat) :
    ConLeche.targetHoles (ty :: tys) base =
      .fvar base ty :: ConLeche.targetHoles tys (base + 1) := by
  simp only [ConLeche.targetHoles, List.length_cons, List.range_succ_eq_map,
    List.map_cons, List.map_map, Nat.add_zero, List.getD_cons_zero]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp, List.getD_cons_succ]
  congr 1
  omega

theorem targetHoles_spec : ∀ (tys : List Handle) (tysP : List Expr) (base : Nat),
    PSpec σ (fun st => denoteEList st tys = some tysP)
      (Ind.targetHoles tys base) (REL (ConLeche.targetHoles tysP base)) := by
  intro tys
  induction tys with
  | nil =>
    intro tysP base s₀ s' r hok hd hrun
    simp only [denoteEList, Option.some.injEq] at hd
    subst hd
    simp only [Ind.targetHoles] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons ty tys ih =>
    intro tysP base s₀ s' r hok hd hrun
    simp only [denoteEList] at hd
    cases h1 : Store.decodeE (IndCtx.store s₀) ty with
    | none => rw [h1] at hd; simp at hd
    | some tyP =>
    cases h2 : denoteEList (IndCtx.store s₀) tys with
    | none => rw [h1, h2] at hd; simp at hd
    | some rest =>
    rw [h1, h2] at hd
    obtain rfl := (Option.some.inj hd).symm
    simp only [Ind.targetHoles] at hrun
    obtain ⟨v, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hv⟩ := internFVarE_run_rc' hok h1 k1
    obtain ⟨vs, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hvs⟩ := ih rest (base + 1) s1 s2 vs p1.ok (denoteEList_ext_rc' p1.ext _ _ h2) k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1.trans p2, ?_⟩
    show (v :: vs).mapM (Store.decodeE (IndCtx.store s')) = _
    rw [targetHoles_cons]
    simp only [List.mapM_cons, denote_ext_rc' hv p2.ext, hvs]
    rfl

theorem targetMajorDefault_spec :
    PSpecP σ (fun _ => True) Ind.targetMajorDefault
      (fun st r => dMajor st r = some (default : ConLeche.TargetMajor)) := by
  intro s₀ s' r hok _ hrun
  simp only [Ind.targetMajorDefault] at hrun
  obtain ⟨a, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, ha⟩ := internNAnon_run_rc' hok k1
  obtain ⟨ls, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨p2, hls⟩ := pinEmptyLevels_run_rc' p1.ok k2
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
  refine ⟨p1.trans p2, ?_⟩
  simp only [dMajor, decodeN_ext p2.ext ha, hls]
  rfl

theorem targetMajorAt_spec (ms : List Ind.TargetMajor) (msP : List ConLeche.TargetMajor)
    (c : Nat) :
    PSpecP σ (fun st => ms.mapM (dMajor st) = some msP) (Ind.targetMajorAt ms c)
      (fun st r => dMajor st r = some (msP.getD c default)) := by
  intro s₀ s' r hok hms hrun
  simp only [Ind.targetMajorAt] at hrun
  have hj := mapM_option_getElem?_rc' (st := (IndCtx.store s₀)) hms c
  rw [List.getD_eq_getElem?_getD]
  cases hc : ms[c]? with
  | none =>
    rw [hc] at hrun hj
    have : msP[c]? = none := hj
    rw [this, Option.getD_none]
    exact targetMajorDefault_spec s₀ s' r hok trivial hrun
  | some m =>
    rw [hc] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    rw [hc] at hj
    obtain ⟨mP, hmP, hd⟩ := hj
    rw [hmP, Option.getD_some]
    exact ⟨PStep.refl hok, hd⟩

/-! ## The two `FvMap` readbacks -/

theorem eraseFVarTys_spec (e : Handle) (eP : Expr) :
    PSpecP σ (fun st => Store.decodeE st e = some eP) (Ind.eraseFVarTys e)
      (RE (Expr.eraseFVarTys eP)) := by
  intro s₀ s' r hok hd hrun
  simp only [Ind.eraseFVarTys] at hrun
  exact replaceFVars_spec .erase _ e eP s₀ s' r hok ⟨rfl, hd⟩ hrun

theorem targetCanonParams_spec (pfvs : List Handle) (pfvsP : List Expr) (e : Handle)
    (eP : Expr) :
    PSpecP σ (fun st => denoteEList st pfvs = some pfvsP ∧ Store.decodeE st e = some eP)
      (Ind.targetCanonParams pfvs e) (RE (ConLeche.targetCanonParams pfvsP eP)) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hpf, hd⟩ := hpre
  simp only [Ind.targetCanonParams] at hrun
  exact replaceFVars_spec (.canon pfvs) _ e eP s₀ s' r hok ⟨⟨pfvsP, hpf, rfl⟩, hd⟩ hrun

/-! ## The knot and the cutoffs, in run form -/

namespace RC

theorem pspecP_core {env : Env} {fe : EnvV} {α : Type}
    {P : Store → Prop} {c : AM σ α} {R : Store → α → Prop} (h : PSpecP σ P c R)
    {s₀ s' : σ} {r : α} (hok : CheckOK Pf env fe s₀) (hp : P (IndCtx.store s₀))
    (hrun : c s₀ = .ok (r, s')) : CoreStep Pf env fe s₀ s' ∧ R (IndCtx.store s') r := by
  obtain ⟨hs, hr⟩ := h s₀ s' r hok.state hp hrun
  exact ⟨hs.toCore hok, hr⟩

theorem pspec_core {env : Env} {fe : EnvV} {α : Type}
    {P : Store → Prop} {c : AM σ α} {R : Store → α → Prop} (h : PSpec σ P c R)
    {s₀ s' : σ} {r : α} (hok : CheckOK Pf env fe s₀) (hp : P (IndCtx.store s₀))
    (hrun : c s₀ = .ok (r, s')) : CoreStep Pf env fe s₀ s' ∧ R (IndCtx.store s') r := by
  obtain ⟨hs, hr⟩ := h s₀ s' r hok.state hp hrun
  exact ⟨hs.toCore hok, hr⟩

theorem closed4_bind_run {β : Type} {k : Bool → AM σ β} {s₀ s' : σ} {a b : Handle}
    {aP bP : Expr} {n : Nat} {r : β}
    (hok : StateOK s₀) (ha : Store.decodeE (IndCtx.store s₀) a = some aP)
    (hb : Store.decodeE (IndCtx.store s₀) b = some bP)
    (hrun : (bvarB coreWalkFuel a >>= fun x =>
      if (x != 0) = true then (pure false >>= k) else
      (bvarB coreWalkFuel b >>= fun y =>
        if (y != 0) = true then (pure false >>= k) else
        (fvarB coreWalkFuel a >>= fun z =>
          if z > n then (pure false >>= k) else
          (fvarB coreWalkFuel b >>= fun w => pure (decide (w ≤ n)) >>= k)))) s₀
        = .ok (r, s')) :
    ∃ s₁, PStep s₀ s₁ ∧ k (aP.bvarB == 0 && bP.bvarB == 0 && decide (aP.fvarB ≤ n) &&
      decide (bP.fvarB ≤ n)) s₁ = .ok (r, s') := by
  obtain ⟨x1, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, -, rfl⟩ := bvarB_pstep_rc' hok ha k1
  by_cases c1 : (aP.bvarB != 0) = true
  · rw [ite_eq_left c1] at z1
    refine ⟨s1, p1, ?_⟩
    have e : (aP.bvarB == 0 && bP.bvarB == 0 && decide (aP.fvarB ≤ n) &&
      decide (bP.fvarB ≤ n)) = false := by
      simp only [bne_iff_ne, ne_eq] at c1
      simp [c1]
    rw [e]; exact z1
  · rw [ite_eq_right c1] at z1
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at c1
    obtain ⟨x2, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, -, rfl⟩ := bvarB_pstep_rc' p1.ok (denote_ext_rc' hb p1.ext) k2
    by_cases c2 : (bP.bvarB != 0) = true
    · rw [ite_eq_left c2] at z2
      refine ⟨s2, p1.trans p2, ?_⟩
      have e : (aP.bvarB == 0 && bP.bvarB == 0 && decide (aP.fvarB ≤ n) &&
        decide (bP.fvarB ≤ n)) = false := by
        simp only [bne_iff_ne, ne_eq] at c2
        simp [c1, c2]
      rw [e]; exact z2
    · rw [ite_eq_right c2] at z2
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at c2
      obtain ⟨x3, s3, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨p3, -, rfl⟩ := fvarB_pstep_rc' (p1.trans p2).ok
        (denote_ext_rc' ha (p1.trans p2).ext) k3
      by_cases c3 : aP.fvarB > n
      · rw [ite_eq_left c3] at z3
        refine ⟨s3, (p1.trans p2).trans p3, ?_⟩
        have : ¬ aP.fvarB ≤ n := by omega
        have e : (aP.bvarB == 0 && bP.bvarB == 0 && decide (aP.fvarB ≤ n) &&
          decide (bP.fvarB ≤ n)) = false := by simp [c1, c2, this]
        rw [e]; exact z3
      · rw [ite_eq_right c3] at z3
        obtain ⟨x4, s4, k4, z4⟩ := AM.bind_ok z3
        have p123 := (p1.trans p2).trans p3
        obtain ⟨p4, -, rfl⟩ := fvarB_pstep_rc' p123.ok (denote_ext_rc' hb p123.ext) k4
        refine ⟨s4, p123.trans p4, ?_⟩
        have : aP.fvarB ≤ n := by omega
        have e : (aP.bvarB == 0 && bP.bvarB == 0 && decide (aP.fvarB ≤ n) &&
          decide (bP.fvarB ≤ n)) = decide (bP.fvarB ≤ n) := by simp [c1, c2, this]
        rw [e]; exact z4

/-! ### The block's shape, taken apart -/

theorem ctors_any_name {st : Store} (hwf : Store.WF st) {n : Handle} {nP : ConLeche.Name}
    (hn : Store.decodeN st n = some nP) :
    ∀ {cs : List (CValH × Nat)} {csP : List (ConstantVal × Nat)},
      dCtors st cs = some csP → cs.any (·.1.name == n) = csP.any (·.1.name == nP) := by
  intro cs
  induction cs with
  | nil => intro csP h; simp only [dCtors, List.mapM_nil] at h; cases h; rfl
  | cons c cs ih =>
    intro csP h
    simp only [dCtors, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hc : dCtor st c with
    | none => rw [hc] at h; simp at h
    | some cP =>
      rw [hc] at h
      cases hcs : cs.mapM (dCtor st) with
      | none => rw [hcs] at h; simp at h
      | some rest =>
        rw [hcs] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [dCtor, Option.map_eq_some_iff] at hc
        obtain ⟨cv, hcv, rfl⟩ := hc
        simp only [List.any_cons, beq_handle_eq_rc' hwf (decCV_name_rc' hcv) hn, ih hcs]

theorem dCtorNf_inv {st : Store} {n : Ind.NestCtorNf} {nP : ConLeche.NestCtorNf}
    (h : dCtorNf st n = some nP) :
    Store.decodeN st n.ctor = some nP.ctor ∧ Store.decodeLs st n.lvls = some nP.lvls ∧
      denoteEList st n.ds = some nP.ds ∧ Store.decodeE st n.ty = some nP.ty := by
  simp only [dCtorNf] at h
  cases h1 : Store.decodeN st n.ctor with
  | none => rw [h1] at h; exact nomatch h
  | some c =>
  cases h2 : Store.decodeLs st n.lvls with
  | none => rw [h1, h2] at h; exact nomatch h
  | some us =>
  cases h3 : denoteEList st n.ds with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some ds =>
  cases h4 : Store.decodeE st n.ty with
  | none => rw [h1, h2, h3, h4] at h; exact nomatch h
  | some ty =>
  rw [h1, h2, h3, h4] at h
  obtain rfl := (Option.some.inj h).symm
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem lvlsEq?_run {env : Env} {fe : EnvV} {s₀ s' : σ}
    {us vs : Handle} {usP vsP : List Level} {r : Option Bool}
    (hok : CheckOK Pf env fe s₀) (hu : Store.decodeLs (IndCtx.store s₀) us = some usP)
    (hv : Store.decodeLs (IndCtx.store s₀) vs = some vsP)
    (hrun : Ind.lvlsEq? us vs s₀ = .ok (r, s')) :
    CoreStep Pf env fe s₀ s' ∧ r = some (Level.isEquivList usP vsP) := by
  exact lvlsEq?_crun_nt hok hu hv hrun

end RC

/-! ## The class match, per component -/

theorem targetParamsDefEq_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env) (d : Nat)
    (names : List Handle) (lvls : Handle) (holes pfvs : List Handle)
    (namesP : List ConLeche.Name) (lvlsP : List Level) (holesP pfvsP : List Expr)
    (habs : ∀ e, Expr.WScoped d e → Expr.WScoped d (ConLeche.targetAbs namesP lvlsP holesP e))
    (hp : ∀ x ∈ pfvsP, Expr.WScoped d x) :
    ∀ (as bs : List Handle) (asP bsP : List Expr),
    CSpecF σ Pf env fe
      (fun st => TAArgs names lvls holes namesP lvlsP holesP st ∧
        denoteEList st pfvs = some pfvsP ∧
        denoteEList st as = some asP ∧ denoteEList st bs = some bsP)
      (Ind.targetParamsDefEq .verified fe d names lvls holes pfvs as bs)
      (fun _ r v => r = v)
      (ConLeche.targetParamsDefEq (pureOps .verified) env d
        (ConLeche.targetAbs namesP lvlsP holesP) pfvsP asP bsP) := by
  intro as
  induction as with
  | nil =>
    intro bs asP bsP s₀ s' r hok hpre hrun
    obtain ⟨-, -, has, hbs⟩ := hpre
    simp only [denoteEList, Option.some.injEq] at has
    subst has
    cases bs with
    | nil =>
      simp only [denoteEList, Option.some.injEq] at hbs
      subst hbs
      simp only [Ind.targetParamsDefEq] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨CoreStep.refl hok, true, rfl, by
        simp only [ConLeche.targetParamsDefEq]; exact FOk.pure true⟩
    | cons b bs =>
      obtain ⟨y, ys, -, -, rfl⟩ := denoteEList_cons_inv_rc' hbs
      simp only [Ind.targetParamsDefEq] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨CoreStep.refl hok, false, rfl, by
        simp only [ConLeche.targetParamsDefEq]; exact FOk.pure false⟩
  | cons a as ih =>
    intro bs asP bsP s₀ s' r hok hpre hrun
    obtain ⟨hA, hpf, has, hbs⟩ := hpre
    obtain ⟨aP, asP', ha, has', rfl⟩ := denoteEList_cons_inv_rc' has
    cases bs with
    | nil =>
      simp only [denoteEList, Option.some.injEq] at hbs
      subst hbs
      simp only [Ind.targetParamsDefEq] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨CoreStep.refl hok, false, rfl, by
        simp only [ConLeche.targetParamsDefEq]; exact FOk.pure false⟩
    | cons b bs =>
    obtain ⟨bP, bsP', hb, hbs', rfl⟩ := denoteEList_cons_inv_rc' hbs
    have hlen : pfvs.length = pfvsP.length := denoteEList_length_rc' hpf
    simp only [Ind.targetParamsDefEq] at hrun
    obtain ⟨s1, p1, z1⟩ := RC.closed4_bind_run hok.state ha hb hrun
    generalize hcl : (aP.bvarB == 0 && bP.bvarB == 0 && decide (aP.fvarB ≤ pfvs.length) &&
      decide (bP.fvarB ≤ pfvs.length)) = cl at z1
    have c1 := p1.toCore hok
    rw [ConLeche.targetParamsDefEq]
    rw [hlen] at hcl
    by_cases hc : cl = true
    · rw [hc] at z1 hcl
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at z1
      rw [ite_eq_left hcl]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcl
      obtain ⟨⟨⟨_, _⟩, hfa⟩, hfb⟩ := hcl
      have hwa : Expr.WScoped d (ConLeche.targetAbs namesP lvlsP holesP
          (ConLeche.targetCanonParams pfvsP aP)) :=
        habs _ (targetCanonParams_WScoped hp aP (Expr.fvarsBelow_iff.mpr (Expr.fvarB_eq aP ▸ hfa)))
      have hwb : Expr.WScoped d (ConLeche.targetAbs namesP lvlsP holesP
          (ConLeche.targetCanonParams pfvsP bP)) :=
        habs _ (targetCanonParams_WScoped hp bP (Expr.fvarsBelow_iff.mpr (Expr.fvarB_eq bP ▸ hfb)))
      obtain ⟨ac, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨c2, hac⟩ := RC.pspecP_core (targetCanonParams_spec pfvs pfvsP a aP) c1.ok
        ⟨denoteEList_ext_rc' c1.ext _ _ hpf, denote_ext_rc' ha c1.ext⟩ k2
      obtain ⟨a', s3, k3, z3⟩ := AM.bind_ok z2
      have c12 := c1.trans c2
      obtain ⟨c3, ha'⟩ := RC.pspec_core (targetAbs_spec names lvls holes namesP lvlsP holesP
        ac _) c2.ok ⟨hA.ext c12.ext, hac⟩ k3
      have c13 := c12.trans c3
      obtain ⟨bc, s4, k4, z4⟩ := AM.bind_ok z3
      obtain ⟨c4, hbc⟩ := RC.pspecP_core (targetCanonParams_spec pfvs pfvsP b bP) c3.ok
        ⟨denoteEList_ext_rc' c13.ext _ _ hpf, denote_ext_rc' hb c13.ext⟩ k4
      have c14 := c13.trans c4
      obtain ⟨b', s5, k5, z5⟩ := AM.bind_ok z4
      obtain ⟨c5, hb'⟩ := RC.pspec_core (targetAbs_spec names lvls holes namesP lvlsP holesP
        bc _) c4.ok ⟨hA.ext c14.ext, hbc⟩ k5
      have c15 := c14.trans c5
      have ha'5 := denote_ext_rc' ha' (c4.ext.trans c5.ext)
      have hbeq := beq_of_denoteE_rc' c5.ok.state.wf ha'5 hb'
      by_cases he : (a' == b') = true
      · rw [ite_eq_left he] at z5
        rw [he] at hbeq
        rw [ite_eq_left hbeq.symm]
        obtain ⟨c6, v, rfl, hv⟩ := ih bs asP' bsP' s5 s' r c5.ok
          ⟨hA.ext c15.ext, denoteEList_ext_rc' c15.ext _ _ hpf, denoteEList_ext_rc' c15.ext _ _ has',
            denoteEList_ext_rc' c15.ext _ _ hbs'⟩ z5
        exact ⟨c15.trans c6, r, rfl, hv⟩
      · rw [ite_eq_right he] at z5
        have hne : ¬ (ConLeche.targetAbs namesP lvlsP holesP (ConLeche.targetCanonParams pfvsP aP)
            == ConLeche.targetAbs namesP lvlsP holesP (ConLeche.targetCanonParams pfvsP bP))
              = true := by rw [← hbeq]; exact he
        rw [ite_eq_right hne]
        obtain ⟨t1, s6, k6, z6⟩ := AM.bind_ok z5
        obtain ⟨c6, v1, -, -, hF1⟩ := infer_crun_rc' henv c5.ok ha'5 hwa k6
        obtain ⟨t2, s7, k7, z7⟩ := AM.bind_ok z6
        obtain ⟨c7, v2, -, -, hF2⟩ := infer_crun_rc' henv c6.ok (denote_ext_rc' hb' c6.ext) hwb k7
        obtain ⟨q, s8, k8, z8⟩ := AM.bind_ok z7
        have c57 := c6.trans c7
        obtain ⟨c8, hF3⟩ := defeq_crun_rc' henv c7.ok (denote_ext_rc' ha'5 c57.ext)
          (denote_ext_rc' hb' c57.ext) hwa hwb k8
        have c18 := (c15.trans c57).trans c8
        cases q with
        | true =>
          simp only [↓reduceIte] at z8
          obtain ⟨c9, v, rfl, hv⟩ := ih bs asP' bsP' s8 s' r c8.ok
            ⟨hA.ext c18.ext, denoteEList_ext_rc' c18.ext _ _ hpf, denoteEList_ext_rc' c18.ext _ _ has',
              denoteEList_ext_rc' c18.ext _ _ hbs'⟩ z8
          refine ⟨c18.trans c9, r, rfl, ?_⟩
          exact FOk.bind hF1 (FOk.bind hF2 (FOk.bind hF3 (by simpa using hv)))
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at z8
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z8
          refine ⟨c18, false, rfl, ?_⟩
          exact FOk.bind hF1 (FOk.bind hF2 (FOk.bind hF3 (by simpa using FOk.pure false)))
    · have hc' : cl = false := by simpa using hc
      rw [hc'] at z1 hcl
      simp only [Bool.not_false, ↓reduceIte] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      rw [ite_eq_right (by rw [hcl]; simp)]
      exact ⟨c1, false, rfl, FOk.pure false⟩

theorem targetClassMatch_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape)
    (formerTys pfvs : List Handle) (formerTysP pfvsP : List Expr)
    (us lvls : Handle) (usP lvlsP : List Level) (ds eds : List Handle) (dsP edsP : List Expr)
    (hformer : ∀ t ∈ formerTysP, Expr.WScoped 0 t)
    (hp : ∀ x ∈ pfvsP, Expr.WScoped pfvsP.length x) :
    CSpecF σ Pf env fe
      (fun st => dShape st p = some pP ∧ denoteEList st formerTys = some formerTysP ∧
        denoteEList st pfvs = some pfvsP ∧ Store.decodeLs st us = some usP ∧
        denoteEList st ds = some dsP ∧ Store.decodeLs st lvls = some lvlsP ∧
        denoteEList st eds = some edsP)
      (Ind.targetClassMatch .verified fe p formerTys pfvs us ds lvls eds)
      (fun _ r v => r = v)
      (ConLeche.targetClassMatch (pureOps .verified) env pP formerTysP pfvsP usP dsP lvlsP edsP) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hsh, hft, hpf, hus, hds, hlv, heds⟩ := hpre
  simp only [Ind.targetClassMatch] at hrun
  obtain ⟨q, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨c1, rfl⟩ := RC.lvlsEq?_run hok hus hlv k1
  simp only [ConLeche.targetClassMatch]
  cases hq : Level.isEquivList usP lvlsP with
  | false =>
    rw [hq] at z1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    exact ⟨c1, false, rfl, by simp; exact FOk.pure false⟩
  | true =>
      rw [hq] at z1
      dsimp only at z1
      obtain ⟨bl, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨c2, hbl⟩ := RC.pspec_core (paramLevels_spec p.lps pP.lps) c1.ok
        (denoteNListE_ext_rc' c1.ext _ _ (BlockShape.lps_spec hsh)) k2
      have c12 := c1.trans c2
      obtain ⟨hs, s3, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨c3, hhs⟩ := RC.pspec_core (targetHoles_spec formerTys formerTysP pfvs.length)
        c2.ok (denoteEList_ext_rc' c12.ext _ _ hft) k3
      have c13 := c12.trans c3
      have hlen : pfvs.length = pfvsP.length := denoteEList_length_rc' hpf
      rw [hlen] at hhs z3
      obtain ⟨c4, v, rfl, hv⟩ := targetParamsDefEq_spec fe henv
        (pfvsP.length + formerTysP.length) p.memberNames bl hs pfvs pP.memberNames
        (pP.lps.map Level.param) (ConLeche.targetHoles formerTysP pfvsP.length) pfvsP
        (targetAbs_WScoped (Cached.targetHoles_WScoped hformer pfvsP.length))
        (fun x hx => (hp x hx).mono (by omega)) ds eds dsP edsP s3 s' r c3.ok
        ⟨⟨denoteNListE_ext_rc' c13.ext _ _ (BlockShape.memberNames_spec hsh),
            denoteLs_ext_rc' hbl c3.ext, by rw [denoteEList_eq_mapM]; exact hhs⟩,
          denoteEList_ext_rc' c13.ext _ _ hpf, denoteEList_ext_rc' c13.ext _ _ hds,
          denoteEList_ext_rc' c13.ext _ _ heds⟩ (by rw [← denoteEList_length_rc' hft]; exact z3)
      exact ⟨c13.trans c4, r, rfl, by simpa using hv⟩

theorem targetMajorNfs_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape)
    (formerTys pfvs : List Handle) (formerTysP pfvsP : List Expr)
    (us : Handle) (usP : List Level) (ds : List Handle) (dsP : List Expr)
    (ctors : List (CValH × Nat)) (ctorsP : List (ConstantVal × Nat))
    (hformer : ∀ t ∈ formerTysP, Expr.WScoped 0 t)
    (hp : ∀ x ∈ pfvsP, Expr.WScoped pfvsP.length x) :
    ∀ (es : List Ind.NestCtorNf) (esP : List ConLeche.NestCtorNf),
    CSpecF σ Pf env fe
      (fun st => dShape st p = some pP ∧ denoteEList st formerTys = some formerTysP ∧
        denoteEList st pfvs = some pfvsP ∧ Store.decodeLs st us = some usP ∧
        denoteEList st ds = some dsP ∧ dCtors st ctors = some ctorsP ∧
        es.mapM (dCtorNf st) = some esP)
      (Ind.targetMajorNfs .verified fe p formerTys pfvs us ds ctors es)
      (fun st r v => r.mapM (dCtorNf st) = some v)
      (ConLeche.targetMajorNfs (pureOps .verified) env pP formerTysP pfvsP usP dsP ctorsP esP) := by
  intro es
  induction es with
  | nil =>
    intro esP s₀ s' r hok hpre hrun
    obtain ⟨-, -, -, -, -, -, hes⟩ := hpre
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hes
    subst hes
    simp only [Ind.targetMajorNfs] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, [], rfl, by simp only [ConLeche.targetMajorNfs]; exact FOk.pure _⟩
  | cons e es ih =>
    intro esP s₀ s' r hok hpre hrun
    obtain ⟨hsh, hft, hpf, hus, hds, hcs, hes⟩ := hpre
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hes
    cases he : dCtorNf (IndCtx.store s₀) e with
    | none => rw [he] at hes; simp at hes
    | some eP =>
    rw [he] at hes
    cases hes' : es.mapM (dCtorNf (IndCtx.store s₀)) with
    | none => rw [hes'] at hes; simp at hes
    | some esP' =>
    rw [hes'] at hes
    simp only [Option.bind_some, Option.some.injEq] at hes
    subst hes
    simp only [Ind.targetMajorNfs] at hrun
    obtain ⟨rest, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨c1, v, hv, hF⟩ := ih esP' s₀ s1 rest hok ⟨hsh, hft, hpf, hus, hds, hcs, hes'⟩ k1
    obtain ⟨hctor, hlv, hed, -⟩ := RC.dCtorNf_inv (dCtorNf_ext_rc' c1.ext _ _ he)
    have hany := RC.ctors_any_name c1.ok.state.wf hctor (dCtors_ext_rc' c1.ext _ _ hcs)
    simp only [ConLeche.targetMajorNfs]
    by_cases ha : (ctors.any (·.1.name == e.ctor)) = true
    · rw [ite_eq_left ha] at z1
      have ha' : (ctorsP.any (·.1.name == eP.ctor)) = true := by rw [← hany]; exact ha
      obtain ⟨m, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨c2, w, rfl, hW⟩ := targetClassMatch_spec fe henv p pP formerTys pfvs
        formerTysP pfvsP us e.lvls usP eP.lvls ds e.ds dsP eP.ds hformer hp s1 s2 m c1.ok
        ⟨dShape_ext_rc' c1.ext _ _ hsh, denoteEList_ext_rc' c1.ext _ _ hft,
          denoteEList_ext_rc' c1.ext _ _ hpf, denoteLs_ext_rc' hus c1.ext,
          denoteEList_ext_rc' c1.ext _ _ hds, hlv, hed⟩ k2
      have hv2 : rest.mapM (dCtorNf (IndCtx.store s2)) = some v := dCtorNf_ext_rc'.list_rc' c2.ext _ _ hv
      have he2 : dCtorNf (IndCtx.store s2) e = some eP := dCtorNf_ext_rc' (c1.ext.trans c2.ext) _ _ he
      cases m with
      | true =>
        simp only [↓reduceIte] at z2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
        refine ⟨c1.trans c2, eP :: v, ?_, ?_⟩
        · simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, he2, hv2,
            Option.bind_some]
        · exact FOk.bind hF (by rw [ite_eq_left ha']; exact FOk.bind hW (by simp; exact FOk.pure _))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at z2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
        refine ⟨c1.trans c2, v, hv2, ?_⟩
        exact FOk.bind hF (by rw [ite_eq_left ha']; exact FOk.bind hW (by simp; exact FOk.pure _))
    · rw [ite_eq_right ha] at z1
      have ha' : ¬ (ctorsP.any (·.1.name == eP.ctor)) = true := by rw [← hany]; exact ha
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      exact ⟨c1, v, hv, FOk.bind hF (by rw [ite_eq_right ha']; exact FOk.pure _)⟩

/-! ## A class's constructors, and the telescope reader -/

theorem targetCtorAt_spec {env : Env} (fe : EnvV)
    (M : Ind.TargetMajor) (MP : ConLeche.TargetMajor) (c : CValH)
    (cP : ConstantVal) :
    CSpec σ Pf env fe (fun st => dMajor st M = some MP ∧ Store.decCV st c = some cP)
      (Ind.targetCtorAt M c) (RE (ConLeche.targetCtorAt MP cP)) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hM, hc⟩ := hpre
  obtain ⟨-, hlv, -, -, -, -, hmem, -, -⟩ := dMajor_inv hM
  simp only [Ind.targetCtorAt] at hrun
  simp only [ConLeche.targetCtorAt, ← hmem]
  cases hm : M.member with
  | some t =>
    rw [hm] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, decCV_type_rc' hc⟩
  | none =>
    rw [hm] at hrun
    obtain ⟨p, hr⟩ := instLPFast_run_rc' hok.state (decCV_lps_rc' hc) hlv (decCV_type_rc' hc) hrun
    exact ⟨p.toCore hok, hr⟩

theorem targetPiDomsWith_spec : ∀ (xs : List Handle) (xsP : List Expr) (e : Handle) (eP : Expr),
    PSpec σ (fun st => denoteEList st xs = some xsP ∧ Store.decodeE st e = some eP)
      (Ind.targetPiDomsWith xs e) (ROp REL (ConLeche.targetPiDomsWith xsP eP)) := by
  intro xs
  induction xs with
  | nil =>
    intro xsP e eP s₀ s' r hok hpre hrun
    obtain ⟨hx, -⟩ := hpre
    simp only [denoteEList, Option.some.injEq] at hx
    subst hx
    simp only [Ind.targetPiDomsWith] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, [], rfl, rfl⟩
  | cons x xs ih =>
    intro xsP e eP s₀ s' r hok hpre hrun
    obtain ⟨hx, hd⟩ := hpre
    obtain ⟨xP, xsP', hxP, hxsP, rfl⟩ := denoteEList_cons_inv_rc' hx
    simp only [Ind.targetPiDomsWith] at hrun
    obtain ⟨t, s₀', ht, hrun⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_run_rc' hok.wf hd ht
    cases eP with
    | forallE dP bP =>
      obtain ⟨d, b, hv, -, -, hdd, hbd⟩ := decodeE_forallE_inv hd
      simp only [exprTag_rc', beq_self_eq_true, ↓reduceIte] at hrun
      obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
      obtain ⟨rfl, rfl⟩ := viewBind_run_rc' hv h1
      dsimp only at h2
      obtain ⟨b', s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨p2, hb'⟩ := instantiate1Fast_run_rc' hok hbd hxP h3
      obtain ⟨q, s₃, h5, h6⟩ := AM.bind_ok h4
      obtain ⟨p3, hq⟩ := ih xsP' b' _ s₂ s₃ q p2.ok
        ⟨denoteEList_ext_rc' p2.ext _ _ hxsP, hb'⟩ h5
      simp only [ConLeche.targetPiDomsWith]
      cases q with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
        refine ⟨p2.trans p3, ?_⟩
        show _ = none
        have : ConLeche.targetPiDomsWith xsP' (bP.instantiate1 xP) = none := hq
        rw [this]; rfl
      | some ds =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
        obtain ⟨dsP, hdsP, hdsR⟩ := hq
        refine ⟨p2.trans p3, dP :: dsP, ?_, ?_⟩
        · have : ConLeche.targetPiDomsWith xsP' (bP.instantiate1 xP) = some dsP := hdsP
          rw [this]; rfl
        · show (d :: ds).mapM _ = _
          simp only [List.mapM_cons, denote_ext_rc' hdd (p2.ext.trans p3.ext), hdsR]
          try rfl
    | _ =>
      rw [ite_eq_right (by simp [exprTag_rc'])] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨PStep.refl hok, rfl⟩

/-! ## An outside class, typed -/

theorem targetPinTys_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env) (d : Nat) :
    ∀ (xs : List Handle) (xsP : List Expr), (∀ x ∈ xsP, Expr.WScoped d x) →
    CSpecF σ Pf env fe (fun st => denoteEList st xs = some xsP)
      (Ind.targetPinTys .verified fe d xs) (fun _ _ _ => True)
      (ConLeche.targetPinTys (pureOps .verified) env d xsP) := by
  intro xs
  induction xs with
  | nil =>
    intro xsP _ s₀ s' r hok hx hrun
    simp only [denoteEList, Option.some.injEq] at hx
    subst hx
    simp only [Ind.targetPinTys] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, (), trivial, by simp only [ConLeche.targetPinTys]; exact FOk.pure ()⟩
  | cons x xs ih =>
    intro xsP hw s₀ s' r hok hx hrun
    obtain ⟨xP, xsP', hxP, hxsP, rfl⟩ := denoteEList_cons_inv_rc' hx
    simp only [Ind.targetPinTys] at hrun
    obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨c1, v, -, -, hF⟩ := infer_crun_rc' henv hok hxP (hw xP (by simp)) k1
    obtain ⟨c2, u, -, hG⟩ := ih xsP' (fun y hy => hw y (by simp [hy])) s1 s' r c1.ok
      (denoteEList_ext_rc' c1.ext _ _ hxsP) z1
    exact ⟨c1.trans c2, (), trivial, by
      simp only [ConLeche.targetPinTys]; exact FOk.bind hF (by cases u; exact hG)⟩

theorem targetMajorPins_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env) (rP : Nat)
    (M : Ind.TargetMajor) (MP : ConLeche.TargetMajor)
    (hds : MP.member = none → ∀ x ∈ MP.ds, Expr.WScoped rP x) :
    CSpecF σ Pf env fe (fun st => dMajor st M = some MP)
      (Ind.targetMajorPins .verified fe rP M) (fun _ _ _ => True)
      (ConLeche.targetMajorPins (pureOps .verified) (mkFEnv env) rP MP) := by
  intro s₀ s' r hok hM hrun
  obtain ⟨hind, hlv, hdsd, -, -, -, hmem, -, -⟩ := dMajor_inv hM
  simp only [Ind.targetMajorPins] at hrun
  simp only [ConLeche.targetMajorPins, ← hmem]
  cases hm : M.member with
  | some t =>
    rw [hm] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, (), trivial, by simp; exact FOk.pure ()⟩
  | none =>
    rw [hm] at hrun
    have hw := hds (by rw [← hmem, hm])
    obtain ⟨u, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨c1, u', -, hF1⟩ := targetPinTys_spec fe henv rP M.ds MP.ds hw s₀ s1 u hok hdsd k1
    obtain ⟨c2, _, _, hF2⟩ := familyKeyCheck_specF henv rP M.ind MP.ind M.lvls MP.lvls
      M.ds MP.ds hw s1 s' r c1.ok
      ⟨denoteN_ext_rc' hind c1.ext, denoteLs_ext_rc' hlv c1.ext, denoteEList_ext_rc' c1.ext _ _ hdsd⟩ z1
    refine ⟨c1.trans c2, (), trivial, ?_⟩
    simp only [Option.isNone_none, ↓reduceIte, mkFEnv_env, mkFEnv_find?_fun]
    exact FOk.bind hF1 (by cases u'; exact hF2)

theorem targetOutsideInst_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (I : Handle) (IP : ConLeche.Name) (us : Handle) (usP : List Level) (ds : List Handle)
    (dsP : List Expr) :
    CSpecF σ Pf env fe
      (fun st => Store.decodeN st I = some IP ∧ Store.decodeLs st us = some usP ∧
        denoteEList st ds = some dsP)
      (Ind.targetOutsideInst .verified fe I us ds)
      (fun st r v => r.1 = v.1 ∧ Store.decodeL st r.2 = some v.2)
      (ConLeche.targetOutsideInst (pureOps .verified) (mkFEnv env) IP usP dsP) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hIn, hus, hds⟩ := hpre
  simp only [Ind.targetOutsideInst] at hrun
  obtain ⟨oc, s₀', kf, hrun⟩ := AM.bind_ok hrun
  obtain ⟨hs0, rfl⟩ := find?_run_rc' kf
  rw [hs0] at hrun
  cases hf : EnvV.findV (IndCtx.store s₀) fe I with
  | none => rw [hf] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some ci =>
  rw [hf] at hrun
  cases ci with
  | indInfo cvI caps =>
    obtain ⟨c, hc, he⟩ := find_some_rel (s := s₀)
      ⟨(hI (σ := σ)).view hok.kok, ⟨Pf, env, fe, hok.kok, rfl⟩⟩ hIn hf
    obtain ⟨cvIP, capsP, hcv, hcaps, rfl⟩ := denoteCI_indInfo_inv hc
    have hwsT : Expr.WScoped 0 cvIP.type :=
      Expr.WScoped.of_not_hasFvar (henv.consts _ (Env.find?_mem he)).1
    dsimp only at hrun
    obtain ⟨tyI, s0, k0, z0⟩ := AM.bind_ok hrun
    obtain ⟨c0, tyIP, htyI, hFt⟩ := familyTelescope_specF henv cvI cvIP caps capsP hwsT
      s₀ s0 tyI hok ⟨hcv, hcaps⟩ k0
    obtain ⟨tl, s1, k1, z1⟩ := AM.bind_ok z0
    obtain ⟨p1', htl⟩ := instLPFast_run_rc' c0.ok.state
      (denoteNListE_ext_rc' c0.ext _ _ (decCV_lps_rc' hcv)) (denoteLs_ext_rc' hus c0.ext) htyI k1
    have c1 := c0.trans (p1'.toCore c0.ok)
    obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, ho⟩ := (instPisWith_spec ds dsP tl _) s1 s2 o c1.ok.state
      ⟨denoteEList_ext_rc' c1.ext _ _ hds, htl⟩ k2
    have c2 := c1.trans (p2.toCore c1.ok)
    cases o with
    | none => exact absurd z2 (fun hc => AM.fail_ok hc)
    | some ty =>
    obtain ⟨tyP, htyP, hty⟩ := ho
    dsimp only at z2
    obtain ⟨pb, s3, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨ibs, sh⟩ := pb
    obtain ⟨p3, hibs, hsh⟩ := piBinders_spec _ ty tyP s2 s3 _ c2.ok.state hty k3
    have c3 := c2.trans (p3.toCore c2.ok)
    dsimp only at z3
    obtain ⟨v, s4, k4, z4⟩ := AM.bind_ok z3
    obtain ⟨hs4, hv⟩ := view_run_rc' k4
    rw [hs4] at z4
    cases v with
    | sort l =>
      obtain ⟨lP, hlP, hl⟩ := denote_sort_inv_rc' c3.ok.state.wf hv hsh
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z4
      refine ⟨c3, ((Expr.piBinders tyP).1.length, lP), ⟨?_, hl⟩, ?_⟩
      · exact denoteEList_length_rc' hibs
      · unfold ConLeche.targetOutsideInst
        rw [mkFEnv_find?_fun, he]
        dsimp only
        refine FOk.bind (by rw [mkFEnv_env]; exact hFt) ?_
        rw [htyP]
        dsimp only
        rw [hlP]
        exact FOk.pure _
    | _ => exact absurd z4 (fun hc => AM.fail_ok hc)
  | _ => exact absurd hrun (fun hc => AM.fail_ok hc)

/-! ## Two scope tests, in run form -/

namespace RC

theorem hasFvarFast_pstep {fuel : Nat} {s₀ s' : σ} {e : Handle} {eP : Expr}
    {r : Bool} (hok : StateOK s₀) (hd : Store.decodeE (IndCtx.store s₀) e = some eP)
    (hrun : Ind.hasFvarFast fuel e s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ r = eP.hasFvar := by
  unfold Ind.hasFvarFast at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_run_rc' h1
  cases hv : (IndCtx.store s₁).viewE? e with
  | none => rw [hv] at h2; exact absurd h2 (fun h => AM.fail_ok h)
  | some w =>
    rw [hv] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨PStep.refl hok, hasFV_spec hok.wf hd⟩

theorem looseBVarsBoundedFast_pstep {fuel k : Nat} {s₀ s' : σ} {e : Handle}
    {eP : Expr} {r : Bool} (hok : StateOK s₀) (hd : Store.decodeE (IndCtx.store s₀) e = some eP)
    (hrun : Ind.looseBVarsBoundedFast fuel k e s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ r = eP.looseBVarsBounded k := by
  unfold Ind.looseBVarsBoundedFast at hrun
  obtain ⟨b, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, -, rfl⟩ := bvarB_pstep_rc' hok hd h1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
  refine ⟨p1, ?_⟩
  rw [Expr.bvarB_eq]
  cases hb : eP.looseBVarsBounded k
  · exact decide_eq_false (fun hc => by rw [Expr.looseBVarsBounded_iff.mpr hc] at hb; cases hb)
  · exact decide_eq_true (Expr.looseBVarsBounded_iff.mp hb)

end RC

/-! ## The generated family's records -/

namespace RC

theorem recAt_eq {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    (h : dShape st p = some pP) (m : Nat) :
    p.majorIdxAt m = pP.majorIdxAt m ∧ p.rulePrefixAt m = pP.rulePrefixAt m := by
  have hrs := (dShape_inv_rc' h).2.1
  have hj := mapM_option_getElem?_rc' (st := st) hrs m
  simp only [Ind.BlockShape.majorIdxAt, Ind.BlockShape.rulePrefixAt,
    ConLeche.BlockShape.majorIdxAt, ConLeche.BlockShape.rulePrefixAt,
    List.getD_eq_getElem?_getD]
  cases hr : p.recs[m]? with
  | none =>
    rw [hr] at hj
    have : pP.recs[m]? = none := hj
    rw [this]; exact ⟨rfl, rfl⟩
  | some rc =>
    rw [hr] at hj
    obtain ⟨rcP, hrcP, hd⟩ := hj
    obtain ⟨-, h1, h2, -, -⟩ := dRec_inv_rc' hd
    rw [hrcP]
    exact ⟨h2, h1⟩

theorem recs_any_tgt {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    (h : dShape st p = some pP) :
    p.recs.any (fun rc => !(rc.tgt < p.k)) = pP.recs.any (fun rc => !(rc.tgt < pP.k)) := by
  obtain ⟨hms, hrs, -⟩ := dShape_inv_rc' h
  have hk : p.k = pP.k := by
    simp only [Ind.BlockShape.k, ConLeche.BlockShape.k, ConLeche.option_mapM_length hms]
  rw [hk]
  generalize pP.k = K
  clear hk hms h
  generalize p.recs = rs at hrs
  generalize pP.recs = rsP at hrs
  induction rs generalizing rsP with
  | nil => simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hrs; subst hrs; rfl
  | cons r rs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hrs
    cases h1 : dRec st r with
    | none => rw [h1] at hrs; simp at hrs
    | some rP =>
    rw [h1] at hrs
    cases h2 : rs.mapM (dRec st) with
    | none => rw [h2] at hrs; simp at hrs
    | some rest =>
    rw [h2] at hrs
    simp only [Option.bind_some, Option.some.injEq] at hrs
    subst hrs
    simp only [List.any_cons, (dRec_inv_rc' h1).2.2.2.1, ih rest h2]

end RC

theorem abstractPrefix_run : ∀ (k c : Nat) (e : Handle) (eP : Expr) (s₀ s' : σ) (r : Handle),
    StateOK s₀ → Store.decodeE (IndCtx.store s₀) e = some eP → Ind.abstractPrefix k c e s₀ = .ok (r, s') →
    PStep s₀ s' ∧ Store.decodeE (IndCtx.store s') r = some (Expr.abstractPrefix k c eP) := by
  intro k c e eP s₀ s' r hok he hrun
  simp only [Ind.abstractPrefix] at hrun
  obtain ⟨p, hr⟩ := abstractRangeFast_run_rc' hok he hrun
  refine ⟨p, ?_⟩
  rw [hr, ← Expr.abstractPrefixC_eq, Expr.abstractPrefixC, Expr.abstractRangeC_spec]

theorem abstractPrefixList_run (rP : Nat) : ∀ (ds : List Handle) (dsP : List Expr)
    (s₀ s' : σ) (r : List Handle),
    StateOK s₀ → denoteEList (IndCtx.store s₀) ds = some dsP →
    Ind.abstractPrefixList rP ds s₀ = .ok (r, s') →
    PStep s₀ s' ∧ denoteEList (IndCtx.store s') r = some (dsP.map (Expr.abstractPrefix rP 0)) := by
  intro ds
  induction ds with
  | nil =>
    intro dsP s₀ s' r hok hd hrun
    simp only [denoteEList, Option.some.injEq] at hd
    subst hd
    simp only [Ind.abstractPrefixList] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons d ds ih =>
    intro dsP s₀ s' r hok hd hrun
    simp only [denoteEList] at hd
    cases h1 : Store.decodeE (IndCtx.store s₀) d with
    | none => rw [h1] at hd; simp at hd
    | some dP =>
    cases h2 : denoteEList (IndCtx.store s₀) ds with
    | none => rw [h1, h2] at hd; simp at hd
    | some rest =>
    rw [h1, h2] at hd
    obtain rfl := (Option.some.inj hd).symm
    simp only [Ind.abstractPrefixList] at hrun
    obtain ⟨x, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hx⟩ := abstractPrefix_run rP 0 d dP s₀ s1 x hok h1 k1
    obtain ⟨xs, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hxs⟩ := ih rest s1 s2 xs p1.ok (denoteEList_ext_rc' p1.ext _ _ h2) k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1.trans p2, ?_⟩
    simp only [denoteEList, denote_ext_rc' hx p2.ext, hxs, List.map_cons]

theorem auxRuleFire_run (M : Ind.TargetMajor) (MP : ConLeche.TargetMajor) (rP : Nat)
    (s₀ s' : σ) (r : RecRuleFireH) (hok : StateOK s₀) (hM : dMajor (IndCtx.store s₀) M = some MP)
    (hrun : Ind.auxRuleFire M rP s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ Store.decFire (IndCtx.store s') r = some (ConLeche.auxRuleFire MP rP) := by
  obtain ⟨-, hlv, hds, -⟩ := dMajor_inv hM
  simp only [Ind.auxRuleFire] at hrun
  obtain ⟨lv, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hv⟩ := viewLs_run_rc' k1
  rw [hs1] at z1
  have hll := decLs_of_view_rc' hv hlv
  obtain ⟨ps, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨p2, hps⟩ := abstractPrefixList_run rP M.ds MP.ds s₀ s2 ps hok hds k2
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
  refine ⟨p2, ?_⟩
  have hll' : Store.decLs (IndCtx.store s') lv = some MP.lvls := by
    unfold Store.decLs at hll ⊢
    exact mapM_option_ext_rc' (fun _ _ hd => decodeL_ext p2.ext hd) _ _ hll
  have hps' : Store.decEs (IndCtx.store s') ps = some (MP.ds.map (Expr.abstractPrefix rP 0)) := by
    unfold Store.decEs; rw [← denoteEList_eq_mapM]; exact hps
  simp only [Store.decFire, ConLeche.auxRuleFire, hll', hps']
  try rfl

theorem recKExpected_eq {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    {M : Ind.TargetMajor} {MP : ConLeche.TargetMajor}
    (hp : dShape st p = some pP) (hM : dMajor st M = some MP) :
    Ind.recKExpected p M = ConLeche.recKExpected pP MP := by
  obtain ⟨-, -, -, -, -, hctors, hmem, -, -⟩ := dMajor_inv hM
  have hfl := BlockShape.flagsAt_spec hp 0
  simp only [Ind.recKExpected, ConLeche.recKExpected, ← hmem]
  cases hm : M.member with
  | none => rfl
  | some t =>
    cases hc : M.ctors with
    | nil =>
      rw [hc] at hctors
      simp only [dCtors, List.mapM_nil, Option.pure_def, Option.some.injEq] at hctors
      rw [← hctors]
    | cons c rest =>
      rw [hc] at hctors
      obtain ⟨cP, restP, hcsP, hcP, hrestP⟩ := mapM_option_cons_inv_rc' hctors
      rw [hcsP]
      cases rest with
      | cons c' rest' =>
        obtain ⟨_, _, rfl, -, -⟩ := mapM_option_cons_inv_rc' hrestP
        rfl
      | nil =>
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hrestP
        subst hrestP
        simp only [dCtor, Option.map_eq_some_iff] at hcP
        obtain ⟨cv, -, rfl⟩ := hcP
        simp only [hfl]

theorem blockNestedBit_eq {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    (h : dShape st p = some pP) (kinds : List (List (List Ind.NestFieldKind))) :
    Ind.blockNestedBit p kinds =
      ConLeche.blockNestedBit pP (kinds.map (·.map (·.map kindOf))) := by
  have hflat : Ind.nestKindsFlat kinds =
      ConLeche.nestKindsFlat (kinds.map (·.map (·.map kindOf))) := by
    simp only [Ind.nestKindsFlat, ConLeche.nestKindsFlat, List.all_map, Function.comp_def,
      kindOf_flat]
  simp only [Ind.blockNestedBit, ConLeche.blockNestedBit, hflat, RC.recs_any_tgt h]
  cases ConLeche.nestKindsFlat (kinds.map (·.map (·.map kindOf))) <;> simp

/-! ## A checked recursor, denoted -/

@[expose] def dRecOut (st : Store) (t : CValH × Ind.TargetMajor × List Handle) :
    Option (ConstantVal × ConLeche.TargetMajor × List Expr) := do
  let cv ← Store.decCV st t.1
  let M ← dMajor st t.2.1
  let rh ← denoteEList st t.2.2
  pure (cv, M, rh)

theorem dRecOut_ext : DExt dRecOut := by
  intro st st' hx t y h
  simp only [dRecOut] at h ⊢
  cases h1 : Store.decCV st t.1 with
  | none => rw [h1] at h; exact nomatch h
  | some a =>
  cases h2 : dMajor st t.2.1 with
  | none => rw [h1, h2] at h; exact nomatch h
  | some b =>
  cases h3 : denoteEList st t.2.2 with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some c =>
  rw [h1, h2, h3] at h
  rw [denoteCV_ext_rc' h1 hx, dMajor_ext hx _ _ h2, denoteEList_ext_rc' hx _ _ h3]
  exact h

namespace RC

theorem dRecOut_inv {st : Store} {t : CValH × Ind.TargetMajor × List Handle}
    {tP : ConstantVal × ConLeche.TargetMajor × List Expr} (h : dRecOut st t = some tP) :
    Store.decCV st t.1 = some tP.1 ∧ dMajor st t.2.1 = some tP.2.1 ∧
      denoteEList st t.2.2 = some tP.2.2 := by
  simp only [dRecOut] at h
  cases h1 : Store.decCV st t.1 with
  | none => rw [h1] at h; exact nomatch h
  | some a =>
  cases h2 : dMajor st t.2.1 with
  | none => rw [h1, h2] at h; exact nomatch h
  | some b =>
  cases h3 : denoteEList st t.2.2 with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some c =>
  rw [h1, h2, h3] at h
  obtain rfl := (Option.some.inj h).symm
  exact ⟨rfl, rfl, rfl⟩

end RC

/-! ## Node agreement (K.53′) -/

theorem targetK53_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape) (formerTys : List Handle)
    (formerTysP : List Expr) (Mc : Ind.TargetMajor) (McP : ConLeche.TargetMajor)
    (tele : List Handle) (teleP : List Expr)
    (majDom f : Handle) (majDomP fP : Expr)
    (hformer : ∀ t ∈ formerTysP, Expr.WScoped 0 t) (hMc : Cached.TargetMajScoped McP) :
    CSpecF σ Pf env fe
      (fun st => dShape st p = some pP ∧ denoteEList st formerTys = some formerTysP ∧
        dMajor st Mc = some McP ∧ denoteEList st tele = some teleP ∧
        Store.decodeE st majDom = some majDomP ∧ Store.decodeE st f = some fP)
      (Ind.targetK53 .verified fe p formerTys Mc tele majDom f) (fun _ r v => r = v)
      (ConLeche.targetK53 (pureOps .verified) env pP formerTysP McP teleP majDomP fP) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hsh, hft, hMc', htele, hmd, hf⟩ := hpre
  obtain ⟨-, hMlv, hMds, hMnpc, -, -, -, -, hMpf⟩ := dMajor_inv hMc'
  have hlen : tele.length = teleP.length := denoteEList_length_rc' htele
  simp only [Ind.targetK53] at hrun
  simp only [ConLeche.targetK53]
  obtain ⟨q, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hq⟩ := stripPis_run_rc' _ hok.state hf k1
  rw [hs1] at z1
  rw [← hlen]
  cases q with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    rw [show fP.stripPis tele.length = none from hq]
    exact ⟨CoreStep.refl hok, false, rfl, FOk.pure false⟩
  | some q =>
  obtain ⟨teleW, leafW⟩ := q
  obtain ⟨⟨twP, lwP⟩, hsx, htw, hlw⟩ := hq
  rw [hsx]
  dsimp only at z1 htw hlw ⊢
  obtain ⟨ew, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨c2, hew⟩ := RC.pspecP_core (mapM_RE_P_rc' (fun _ => True) (fun _ h => h)
    (fun e eP => fun s₀ s' r hok hpre hrun =>
      eraseFVarTys_spec e eP s₀ s' r hok hpre.2 hrun) _ _) hok ⟨trivial, htw⟩ k2
  obtain ⟨et, s3, k3, z3⟩ := AM.bind_ok z2
  obtain ⟨c3, het⟩ := RC.pspecP_core (mapM_RE_P_rc' (fun _ => True) (fun _ h => h)
    (fun e eP => fun s₀ s' r hok hpre hrun =>
      eraseFVarTys_spec e eP s₀ s' r hok hpre.2 hrun) _ _) c2.ok
    ⟨trivial, denoteEList_ext_rc' c2.ext _ _ htele⟩ k3
  have c13 := c2.trans c3
  have hb1 := beq_of_denoteEList_rc' c3.ok.state.wf
    (denoteEList_ext_rc' c3.ext _ _ (denote_of_REL_rc' hew)) (denote_of_REL_rc' het)
  by_cases cb : (ew != et) = true
  · rw [ite_eq_left cb] at z3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
    rw [ite_eq_left (by rw [bne, ← hb1]; exact cb)]
    exact ⟨c13, false, rfl, FOk.pure false⟩
  · rw [ite_eq_right cb] at z3
    rw [ite_eq_right (by rw [bne, ← hb1]; exact cb)]
    have hlw3 := denote_ext_rc' hlw c13.ext
    have hmd3 := denote_ext_rc' hmd c13.ext
    have hwf3 := c3.ok.state.wf
    obtain ⟨lh, s4, k4, z4⟩ := AM.bind_ok z3
    obtain ⟨hs4, hlh⟩ := getAppFn_run_rc' _ c3.ok.state hlw3 k4
    rw [hs4] at z4
    obtain ⟨mh, s5, k5, z5⟩ := AM.bind_ok z4
    obtain ⟨hs5, hmh⟩ := getAppFn_run_rc' _ c3.ok.state hmd3 k5
    rw [hs5] at z5
    obtain ⟨t1, s5a, k5a, z5a⟩ := AM.bind_ok z5
    obtain ⟨hs5a, rfl⟩ := tagOf_run_rc' hwf3 hlh k5a
    rw [hs5a] at z5a
    obtain ⟨t2, s5b, k5b, z5b⟩ := AM.bind_ok z5a
    obtain ⟨hs5b, rfl⟩ := tagOf_run_rc' hwf3 hmh k5b
    rw [hs5b] at z5b
    by_cases ct : (exprTag_rc' lwP.getAppFn == ETag.const &&
        exprTag_rc' majDomP.getAppFn == ETag.const) = true
    · rw [ite_eq_left ct] at z5b
      simp only [Bool.and_eq_true] at ct
      obtain ⟨ct1, ct2⟩ := ct
      obtain ⟨I'P, us'P, hg1⟩ := exprTag_const_rc' ct1
      obtain ⟨IP, usP, hg2⟩ := exprTag_const_rc' ct2
      rw [hg1] at hlh
      rw [hg2] at hmh
      obtain ⟨I', us', hv1, -, -, hI', hus'⟩ := decodeE_const_inv hlh
      obtain ⟨I, us, hv2, -, -, hI, -⟩ := decodeE_const_inv hmh
      obtain ⟨o1, s6, k6, z6⟩ := AM.bind_ok z5b
      obtain ⟨rfl, rfl⟩ := viewConst_run_rc' hv1 k6
      dsimp only at z6
      obtain ⟨o2, s7, k7, z7⟩ := AM.bind_ok z6
      obtain ⟨rfl, rfl⟩ := viewConst_run_rc' hv2 k7
      dsimp only at z7
      rw [hg1, hg2]
      dsimp only
      obtain ⟨la, s8, k8, z8⟩ := AM.bind_ok z7
      obtain ⟨hs8, hla⟩ := getAppArgs_run_rc' _ c3.ok.state hlw3 k8
      rw [hs8] at z8
      obtain ⟨ma, s9, k9, z9⟩ := AM.bind_ok z8
      obtain ⟨hs9, hma⟩ := getAppArgs_run_rc' _ c3.ok.state hmd3 k9
      rw [hs9] at z9
      have hII := beq_handle_eq_rc' hwf3 hI' hI
      have hll : la.length = lwP.getAppArgs.length := denoteEList_length_rc' hla
      have hml : ma.length = majDomP.getAppArgs.length := denoteEList_length_rc' hma
      have hcA : (I' == I && la.length == ma.length) =
          (I'P == IP && lwP.getAppArgs.length == majDomP.getAppArgs.length) := by
        rw [hII, hll, hml]
      by_cases cA : (!(I' == I && la.length == ma.length)) = true
      · rw [ite_eq_left cA] at z9
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z9
        refine ⟨c13, false, rfl, ?_⟩
        have cA0 : (I'P == IP && lwP.getAppArgs.length == majDomP.getAppArgs.length) = false := by
          rw [← hcA]
          cases hb : (I' == I && la.length == ma.length) with
          | false => rfl
          | true => rw [hb] at cA; exact absurd cA (by decide)
        rw [ite_eq_right (by rw [cA0]; simp)]
        exact FOk.pure false
      · rw [ite_eq_right cA] at z9
        have cA' : (I'P == IP && lwP.getAppArgs.length == majDomP.getAppArgs.length) = true := by
          rw [← hcA]
          cases hb : (I' == I && la.length == ma.length) with
          | true => rfl
          | false => rw [hb] at cA; exact absurd (by decide) cA
        obtain ⟨le, s10, k10, z10⟩ := AM.bind_ok z9
        obtain ⟨c10, hle⟩ := RC.pspecP_core (mapM_RE_P_rc' (fun _ => True) (fun _ h => h)
          (fun e eP => fun s₀ s' r hok hpre hrun =>
            eraseFVarTys_spec e eP s₀ s' r hok hpre.2 hrun) _ _) c3.ok
          ⟨trivial, denoteEList_drop_rc' hla McP.nPc⟩ (by rw [hMnpc] at k10; exact k10)
        obtain ⟨me, s11, k11, z11⟩ := AM.bind_ok z10
        obtain ⟨c11, hme⟩ := RC.pspecP_core (mapM_RE_P_rc' (fun _ => True) (fun _ h => h)
          (fun e eP => fun s₀ s' r hok hpre hrun =>
            eraseFVarTys_spec e eP s₀ s' r hok hpre.2 hrun) _ _) c10.ok
          ⟨trivial, denoteEList_ext_rc' c10.ext _ _ (denoteEList_drop_rc' hma McP.nPc)⟩
          (by rw [hMnpc] at k11; exact k11)
        have c311 := c10.trans c11
        have hb2 := beq_of_denoteEList_rc' c11.ok.state.wf
          (denoteEList_ext_rc' c11.ext _ _ (denote_of_REL_rc' hle)) (denote_of_REL_rc' hme)
        by_cases cB : (le != me) = true
        · rw [ite_eq_left cB] at z11
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z11
          refine ⟨c13.trans c311, false, rfl, ?_⟩
          have cB0 : ((lwP.getAppArgs.drop McP.nPc).map Expr.eraseFVarTys ==
              (majDomP.getAppArgs.drop McP.nPc).map Expr.eraseFVarTys) = false := by
            rw [← hb2]; simpa using cB
          rw [ite_eq_right (by rw [cA', cB0]; simp)]
          exact FOk.pure false
        · rw [ite_eq_right cB] at z11
          have cB' : ((lwP.getAppArgs.drop McP.nPc).map Expr.eraseFVarTys ==
              (majDomP.getAppArgs.drop McP.nPc).map Expr.eraseFVarTys) = true := by
            rw [← hb2]; simpa using cB
          have c111 := c13.trans c311
          obtain ⟨hd, s12, k12, z12⟩ := AM.bind_ok z11
          obtain ⟨p12, hhd⟩ := internConstE_run_rc' c11.ok.state
            (denoteN_ext_rc' hI' c311.ext) (denoteLs_ext_rc' hus' c311.ext) k12
          have c12 := c111.trans (p12.toCore c111.ok)
          obtain ⟨app, s13, k13, z13⟩ := AM.bind_ok z12
          have hlp := denoteEList_ext_rc' (c311.ext.trans p12.ext) _ _ (denoteEList_take_rc' hla Mc.nPc)
          obtain ⟨p13, happ⟩ := mkAppN_run_rc' _ _ c12.ok.state hhd hlp k13
          have c13' := c12.trans (p13.toCore c12.ok)
          obtain ⟨b, s14, k14, z14⟩ := AM.bind_ok z13
          obtain ⟨p14, rfl⟩ := nestOcc_spec p.memberNames pP.memberNames 0 0 app _ s13 s14 b
            c13'.ok.state ⟨denoteNListE_ext_rc' c13'.ext _ _ (BlockShape.memberNames_spec hsh), happ⟩ k14
          have c14 := c13'.trans (p14.toCore c13'.ok)
          rw [hMnpc] at z14
          by_cases cC : (Expr.mkAppN (.const I'P us'P) (lwP.getAppArgs.take McP.nPc)).nestOcc
              pP.memberNames 0 0 = true
          · rw [ite_eq_left cC] at z14
            rw [ite_eq_left (by rw [cA', cB', cC]; rfl)]
            obtain ⟨c15, v, rfl, hv⟩ := targetClassMatch_spec fe henv p pP formerTys Mc.pfvs
              formerTysP McP.pfvs Mc.lvls us' McP.lvls us'P Mc.ds (la.take McP.nPc) McP.ds
              (lwP.getAppArgs.take McP.nPc) hformer hMc.1 s14 s' r c14.ok
              ⟨dShape_ext_rc' c14.ext _ _ hsh, denoteEList_ext_rc' c14.ext _ _ hft,
                denoteEList_ext_rc' c14.ext _ _ hMpf, denoteLs_ext_rc' hMlv c14.ext,
                denoteEList_ext_rc' c14.ext _ _ hMds,
                denoteLs_ext_rc' hus' (c311.ext.trans (p12.ext.trans (p13.ext.trans p14.ext))),
                denoteEList_ext_rc' (c311.ext.trans
                  (p12.ext.trans (p13.ext.trans p14.ext))) _ _ (denoteEList_take_rc' hla McP.nPc)⟩
              z14
            exact ⟨c14.trans c15, r, rfl, hv⟩
          · rw [ite_eq_right cC] at z14
            obtain ⟨rfl, rfl⟩ := AM.pure_ok z14
            have cC0 : (Expr.mkAppN (.const I'P us'P) (lwP.getAppArgs.take McP.nPc)).nestOcc
                pP.memberNames 0 0 = false := by simpa using cC
            rw [ite_eq_right (by rw [cA', cB', cC0]; simp)]
            exact ⟨c14, false, rfl, FOk.pure false⟩
    · rw [ite_eq_right ct] at z5b
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z5b
      refine ⟨c13, false, rfl, ?_⟩
      cases hg1 : lwP.getAppFn with
      | const I' us' =>
        cases hg2 : majDomP.getAppFn with
        | const I us =>
          exact absurd (by simp [hg1, hg2, exprTag_rc'] : (exprTag_rc' lwP.getAppFn == ETag.const &&
            exprTag_rc' majDomP.getAppFn == ETag.const) = true) ct
        | _ => exact FOk.pure false
      | _ => exact FOk.pure false

/-! ## The recursor records' pins -/

namespace RC

theorem failBindOk {α β : Type} {e : Ind.CheckError} {k : α → AM σ β} {s s' : σ} {r : β}
    (h : ((Ind.fail e : AM σ α) >>= k) s = .ok (r, s')) : False := by
  obtain ⟨a, s1, h1, -⟩ := AM.bind_ok h
  exact AM.fail_ok h1

theorem nodup_of : ∀ {xs : List ConLeche.Name}, ConLeche.Name.nodup xs = true →
    decide xs.Nodup = true := by
  intro xs
  induction xs with
  | nil => intro _; decide
  | cons x xs ih =>
    intro h
    simp only [ConLeche.Name.nodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := h
    have := of_decide_eq_true (ih h2)
    simp only [decide_eq_true_eq, List.nodup_cons]
    refine ⟨fun hm => ?_, this⟩
    rw [List.contains_iff_mem.mpr hm] at h1
    exact absurd h1 (by decide)

theorem filter_recs {st : Store} (q : Nat → Bool) :
    ∀ {rs : List Ind.RecShape} {rsP : List ConLeche.RecShape},
      rs.mapM (dRec st) = some rsP →
      (rs.filter (fun rc => q rc.tgt)).mapM (dRec st) = some (rsP.filter (fun rc => q rc.tgt)) := by
  intro rs
  induction rs with
  | nil =>
    intro rsP h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | cons r rs ih =>
    intro rsP h
    obtain ⟨rP, rsP', rfl, hr, hrs⟩ := mapM_option_cons_inv_rc' h
    have ht := (dRec_inv_rc' hr).2.2.2.1
    simp only [List.filter_cons, ht]
    cases q rP.tgt with
    | true => exact mapM_option_cons_rc' hr (ih hrs)
    | false => exact ih hrs

theorem ctors3_names {st : Store} :
    ∀ {cs : List (CValH × Nat × Nat)} {csP : List (ConstantVal × Nat × Nat)},
      denoteCtors3 st cs = some csP →
      denoteNList st (cs.map (·.1.name)) = some (csP.map (·.1.name)) := by
  intro cs
  induction cs with
  | nil => intro csP h; simp only [denoteCtors3, Option.some.injEq] at h; subst h; rfl
  | cons c cs ih =>
    intro csP h
    obtain ⟨cv, a, b⟩ := c
    simp only [denoteCtors3] at h
    cases hcv : Store.decCV st cv with
    | none => rw [hcv] at h; simp at h
    | some cP =>
    cases hcs : denoteCtors3 st cs with
    | none => rw [hcv, hcs] at h; simp at h
    | some rest =>
    rw [hcv, hcs] at h
    obtain rfl := (Option.some.inj h).symm
    simp only [List.map_cons, denoteNList, decCV_name_rc' hcv, ih hcs]

theorem recAuxNames_run (n₀ : Handle) (n0P : ConLeche.Name) :
    ∀ (is : List Nat) (s₀ s' : σ) (r : List Handle), StateOK s₀ →
      Store.decodeN (IndCtx.store s₀) n₀ = some n0P →
      (is.mapM (fun i => do internNNode (.str n₀ (← internS s!"rec_{i + 1}"))) : AM σ (List Handle))
        s₀ = .ok (r, s') →
      PStep s₀ s' ∧ denoteNList (IndCtx.store s') r =
        some (is.map fun i => n0P.str (toString "rec_" ++ toString (i + 1))) := by
  intro is
  induction is with
  | nil =>
    intro s₀ s' r hok _ hrun
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons i is ih =>
    intro s₀ s' r hok hn hrun
    simp only [List.mapM_cons] at hrun
    obtain ⟨x, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hx⟩ := internStrN_run_rc' hok hn k1
    obtain ⟨xs, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hxs⟩ := ih s1 s2 xs p1.ok (denoteN_ext_rc' hn p1.ext) k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1.trans p2, ?_⟩
    show denoteNList _ (x :: xs) = _
    simp only [List.map_cons, denoteNList, denoteN_ext_rc' hx p2.ext, hxs]

end RC

theorem targetRecPins_spec (p : Ind.BlockShape) (pP : ConLeche.BlockShape)
    (block : List CInfoH) (blockP : List ConstantInfo) :
    PSpecP σ (fun st => dShape st p = some pP ∧ denoteCIList st block = some blockP)
      (Ind.targetRecPins p block)
      (fun _ _ => FOk (ConLeche.targetRecPins (m := CheckM) pP blockP) ()) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hsh, hblk⟩ := hpre
  obtain ⟨hmems, hrecs, -⟩ := dShape_inv_rc' hsh
  have hk : p.k = pP.k := BlockShape.k_spec hsh
  simp only [Ind.targetRecPins] at hrun
  by_cases c1 : Ind.blockRecLpsOk p = true
  case neg => rw [ite_eq_right c1] at hrun; exact absurd hrun RC.failBindOk
  rw [ite_eq_left c1] at hrun
  have hL : ConLeche.blockRecLpsOk pP = true := by rw [← blockRecLpsOk_spec hok.wf hsh]; exact c1
  have z1 := hrun
  obtain ⟨u, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨p2, rfl⟩ := blockRecNamesUnreserved_spec pP p.recs _ _ u hok hrecs k2
  by_cases c2 : ConLeche.blockRecNamesUnreserved pP = true
  case neg => rw [ite_eq_right c2] at z2; exact absurd z2 RC.failBindOk
  rw [ite_eq_left c2] at z2
  have hU := c2
  have z3 := z2
  obtain ⟨u3, s4, k4, z4⟩ := AM.bind_ok z3
  have hown := RC.filter_recs (fun t => decide (t < pP.k))
    (mapM_option_ext_rc' (fun x y h => dRec_ext_rc' p2.ext x y h) _ _ hrecs)
  rw [← hk] at hown
  obtain ⟨p4, rfl⟩ := blockRecNameSetOk_spec p.members
    (p.recs.filter fun rc => decide (rc.tgt < p.k))
    { pP with recs := pP.recs.filter fun rc => decide (rc.tgt < pP.k) } _ _ u3 p2.ok
    ⟨mapM_option_ext_rc' (fun x y h => dMember_ext_rc' p2.ext x y h) _ _ hmems,
      by rw [hk] at hown ⊢; exact hown⟩ k4
  by_cases c3 : ConLeche.blockRecNameSetOk
      { pP with recs := pP.recs.filter fun rc => decide (rc.tgt < pP.k) } = true
  case neg => rw [ite_eq_right c3] at z4; exact absurd z4 RC.failBindOk
  rw [ite_eq_left c3] at z4
  have hS := c3
  have z5 := z4
  have p24 := p2.trans p4
  clear hown
  cases hm : p.members with
  | nil =>
    rw [hm] at z5
    have hmP : pP.members = [] := by
      rw [hm] at hmems
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hmems
      exact hmems.symm
    obtain ⟨y, s6, k6, z6⟩ := AM.bind_ok z5
    obtain ⟨p6, hy⟩ := internNAnon_run_rc' p24.ok k6
    have hn0 : Store.decodeN (IndCtx.store s6) y =
        some ((pP.memberNames.head?).getD ConLeche.Name.anonymous) := by
      rw [hy]; simp [ConLeche.BlockShape.memberNames, hmP]
    generalize hg0 : (pP.memberNames.head?).getD ConLeche.Name.anonymous = n0P at hn0
    have p06 := p24.trans p6
    obtain ⟨want, sB, kB, zB⟩ := AM.bind_ok z6
    obtain ⟨pB, hwant⟩ := RC.recAuxNames_run y n0P
      (List.range (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs).length) _ sB want
      p06.ok hn0 kB
    have pAB := p06.trans pB
    have hrecsB := mapM_option_ext_rc' (fun x y h => dRec_ext_rc' pAB.ext x y h) _ _ hrecs
    have hgot := recShapeNames_go (RC.filter_recs (fun t => !decide (t < pP.k)) hrecsB)
    rw [← hk] at hgot
    have hlen1 := denoteNList_length_rc' _ _ hgot
    have hlen2 := denoteNList_length_rc' _ _ hwant
    have hlenF : (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs).length =
        (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs).length := by
      have := ConLeche.option_mapM_length (RC.filter_recs (fun t => !decide (t < pP.k)) hrecs)
      rw [← hk] at this ⊢; exact this.symm
    have hA : (((List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).length == want.length &&
          want.all (fun x => (List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).contains x)) &&
          (List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).all
            (fun x => want.contains x)) =
        (((List.map (fun x => x.cvR.name) (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs)).length ==
            (List.map (fun i => n0P.str (toString "rec_" ++ toString (i + 1)))
              (List.range (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs).length)).length &&
          (List.map (fun i => n0P.str (toString "rec_" ++ toString (i + 1)))
              (List.range (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs).length)).all
            (fun x => (List.map (fun x => x.cvR.name)
              (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs)).contains x)) &&
          (List.map (fun x => x.cvR.name) (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs)).all
            (fun x => (List.map (fun i => n0P.str (toString "rec_" ++ toString (i + 1)))
              (List.range (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs).length)).contains x)) := by
      rw [hlen1, hlen2, all_contains_eq pB.ok.wf hgot hwant, all_contains_eq pB.ok.wf hwant hgot,
        hlenF, hk]
    by_cases cA : (((List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).length == want.length &&
          want.all (fun x => (List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).contains x)) &&
          (List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).all
            (fun x => want.contains x)) = true
    case neg => rw [ite_eq_right cA] at zB; exact absurd zB RC.failBindOk
    rw [ite_eq_left cA] at zB
    rw [hA] at cA
    have zC := zB
    have hnames := recShapeNames_go hrecsB
    have hnd := nameNodup_spec_rc' pB.ok.wf _ _ hnames
    by_cases cN : nameNodup (List.map (fun x => x.cvR.name) p.recs) = true
    case neg => rw [ite_eq_right cN] at zC; exact absurd zC RC.failBindOk
    rw [ite_eq_left cN] at zC
    rw [hnd] at cN
    have zD := zC
    have hsp := blockSplit_spec (IndCtx.store sB) block blockP (denoteCIList_mono_rc' pAB.ext _ _ hblk)
    cases hbs : Ind.blockSplit block with
    | none => rw [hbs] at zD; exact absurd zD (fun hc => AM.fail_ok hc)
    | some q =>
    rw [hbs] at zD hsp
    obtain ⟨cvTs, cs, rs⟩ := q
    obtain ⟨⟨cvTsP, csP, rsP⟩, hq, hcv, hcs, hrs⟩ := hsp
    dsimp only at zD
    have hC : (cvTs.length == p.k && rs.length == p.recs.length &&
          List.map (fun x => x.fst.name) p.allCtors == List.map (fun x => x.fst.name) cs) =
        (cvTsP.length == pP.k && rsP.length == pP.recs.length &&
          List.map (fun x => x.fst.name) pP.allCtors == List.map (fun x => x.fst.name) csP) := by
      rw [ConLeche.option_mapM_length hcv, ConLeche.option_mapM_length hrs, hk, ConLeche.option_mapM_length hrecs,
        beq_nhandleList_eq_rc' pB.ok.wf
          (dCtors_names_rc' (dCtors_ext_rc' pAB.ext _ _ (BlockShape.allCtors_spec hsh)))
          (RC.ctors3_names hcs)]
    by_cases cC : (cvTs.length == p.k && rs.length == p.recs.length &&
          List.map (fun x => x.fst.name) p.allCtors == List.map (fun x => x.fst.name) cs) = true
    · rw [ite_eq_left cC] at zD
      obtain ⟨-, rfl⟩ := AM.pure_ok zD
      rw [hC] at cC
      refine ⟨pAB, ?_⟩
      simp only [ConLeche.targetRecPins, hg0]
      rw [ite_eq_left hL, ite_eq_left hU, ite_eq_left hS, ite_eq_left cA, ite_eq_left (of_decide_eq_true (RC.nodup_of cN)), hq]
      dsimp only
      rw [ite_eq_left cC]
      rfl
    · rw [ite_eq_right cC] at zD; exact absurd zD (fun hc => AM.fail_ok hc)
  | cons ms rest =>
    rw [hm] at z5 hmems
    obtain ⟨mP, msP', hmP, hmsP, -⟩ := mapM_option_cons_inv_rc' hmems
    obtain ⟨y, s6, k6, z6⟩ := AM.bind_ok z5
    obtain ⟨rfl, hs6⟩ := AM.pure_ok k6
    subst hs6
    have hn0 : Store.decodeN (IndCtx.store s6) ms.cvT.name =
        some ((pP.memberNames.head?).getD ConLeche.Name.anonymous) := by
      rw [denoteN_ext_rc' (decCV_name_rc' (dMember_inv_rc' hmsP).1) p24.ext]
      simp [ConLeche.BlockShape.memberNames, hmP]
    generalize hg0 : (pP.memberNames.head?).getD ConLeche.Name.anonymous = n0P at hn0
    have p06 := p24
    obtain ⟨want, sB, kB, zB⟩ := AM.bind_ok z6
    obtain ⟨pB, hwant⟩ := RC.recAuxNames_run ms.cvT.name n0P
      (List.range (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs).length) _ sB want
      p06.ok hn0 kB
    have pAB := p06.trans pB
    have hrecsB := mapM_option_ext_rc' (fun x y h => dRec_ext_rc' pAB.ext x y h) _ _ hrecs
    have hgot := recShapeNames_go (RC.filter_recs (fun t => !decide (t < pP.k)) hrecsB)
    rw [← hk] at hgot
    have hlen1 := denoteNList_length_rc' _ _ hgot
    have hlen2 := denoteNList_length_rc' _ _ hwant
    have hlenF : (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs).length =
        (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs).length := by
      have := ConLeche.option_mapM_length (RC.filter_recs (fun t => !decide (t < pP.k)) hrecs)
      rw [← hk] at this ⊢; exact this.symm
    have hA : (((List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).length == want.length &&
          want.all (fun x => (List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).contains x)) &&
          (List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).all
            (fun x => want.contains x)) =
        (((List.map (fun x => x.cvR.name) (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs)).length ==
            (List.map (fun i => n0P.str (toString "rec_" ++ toString (i + 1)))
              (List.range (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs).length)).length &&
          (List.map (fun i => n0P.str (toString "rec_" ++ toString (i + 1)))
              (List.range (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs).length)).all
            (fun x => (List.map (fun x => x.cvR.name)
              (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs)).contains x)) &&
          (List.map (fun x => x.cvR.name) (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs)).all
            (fun x => (List.map (fun i => n0P.str (toString "rec_" ++ toString (i + 1)))
              (List.range (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs).length)).contains x)) := by
      rw [hlen1, hlen2, all_contains_eq pB.ok.wf hgot hwant, all_contains_eq pB.ok.wf hwant hgot,
        hlenF, hk]
    by_cases cA : (((List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).length == want.length &&
          want.all (fun x => (List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).contains x)) &&
          (List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).all
            (fun x => want.contains x)) = true
    case neg => rw [ite_eq_right cA] at zB; exact absurd zB RC.failBindOk
    rw [ite_eq_left cA] at zB
    rw [hA] at cA
    have zC := zB
    have hnames := recShapeNames_go hrecsB
    have hnd := nameNodup_spec_rc' pB.ok.wf _ _ hnames
    by_cases cN : nameNodup (List.map (fun x => x.cvR.name) p.recs) = true
    case neg => rw [ite_eq_right cN] at zC; exact absurd zC RC.failBindOk
    rw [ite_eq_left cN] at zC
    rw [hnd] at cN
    have zD := zC
    have hsp := blockSplit_spec (IndCtx.store sB) block blockP (denoteCIList_mono_rc' pAB.ext _ _ hblk)
    cases hbs : Ind.blockSplit block with
    | none => rw [hbs] at zD; exact absurd zD (fun hc => AM.fail_ok hc)
    | some q =>
    rw [hbs] at zD hsp
    obtain ⟨cvTs, cs, rs⟩ := q
    obtain ⟨⟨cvTsP, csP, rsP⟩, hq, hcv, hcs, hrs⟩ := hsp
    dsimp only at zD
    have hC : (cvTs.length == p.k && rs.length == p.recs.length &&
          List.map (fun x => x.fst.name) p.allCtors == List.map (fun x => x.fst.name) cs) =
        (cvTsP.length == pP.k && rsP.length == pP.recs.length &&
          List.map (fun x => x.fst.name) pP.allCtors == List.map (fun x => x.fst.name) csP) := by
      rw [ConLeche.option_mapM_length hcv, ConLeche.option_mapM_length hrs, hk, ConLeche.option_mapM_length hrecs,
        beq_nhandleList_eq_rc' pB.ok.wf
          (dCtors_names_rc' (dCtors_ext_rc' pAB.ext _ _ (BlockShape.allCtors_spec hsh)))
          (RC.ctors3_names hcs)]
    by_cases cC : (cvTs.length == p.k && rs.length == p.recs.length &&
          List.map (fun x => x.fst.name) p.allCtors == List.map (fun x => x.fst.name) cs) = true
    · rw [ite_eq_left cC] at zD
      obtain ⟨-, rfl⟩ := AM.pure_ok zD
      rw [hC] at cC
      refine ⟨pAB, ?_⟩
      simp only [ConLeche.targetRecPins, hg0]
      rw [ite_eq_left hL, ite_eq_left hU, ite_eq_left hS, ite_eq_left cA, ite_eq_left (of_decide_eq_true (RC.nodup_of cN)), hq]
      dsimp only
      rw [ite_eq_left cC]
      rfl
    · rw [ite_eq_right cC] at zD; exact absurd zD (fun hc => AM.fail_ok hc)

/-! ## A recursor's class, resolved -/

theorem targetCtorsOf_spec {env : Env} (fe : EnvV) (I : Handle) (IP : ConLeche.Name) :
    PSpec σ (fun st => IFEnvOKS env fe st ∧ Store.decodeN st I = some IP)
      (Ind.targetCtorsOf fe I) (ROp RCont (ConLeche.targetCtorsOf (mkFEnv env) IP)) := by
  intro s₀ s' r hok hp hrun
  simp only [Ind.targetCtorsOf] at hrun
  simp only [ConLeche.targetCtorsOf]
  exact nestContainer_spec (env := env) _ (by simp only [mkFEnv_find?_fun]) I IP s₀ s' r hok hp hrun

namespace RC

theorem closed1_run {s₀ s' : σ} {x : Handle} {xP : Expr} {n : Nat} {r : Bool}
    (hok : StateOK s₀) (hx : Store.decodeE (IndCtx.store s₀) x = some xP)
    (hrun : (do
      if (← bvarB coreWalkFuel x) != 0 then pure false
      else pure (decide ((← fvarB coreWalkFuel x) ≤ n)) : AM σ Bool) s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ r = (xP.bvarB == 0 && decide (xP.fvarB ≤ n)) := by
  obtain ⟨x1, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, -, rfl⟩ := bvarB_pstep_rc' hok hx k1
  by_cases c1 : (xP.bvarB != 0) = true
  · rw [ite_eq_left c1] at z1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    refine ⟨p1, ?_⟩
    simp only [bne_iff_ne, ne_eq] at c1
    simp [c1]
  · rw [ite_eq_right c1] at z1
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at c1
    obtain ⟨x2, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, -, rfl⟩ := fvarB_pstep_rc' p1.ok (denote_ext_rc' hx p1.ext) k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    exact ⟨p1.trans p2, by simp [c1]⟩

end RC

theorem targetMajorOf_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape)
    (pfvs fvs : List Handle) (pfvsP fvsP : List Expr) (mty : Handle) (mtyP : Expr) :
    CSpecF σ Pf env fe
      (fun st => dShape st p = some pP ∧
        denoteEList st pfvs = some pfvsP ∧ denoteEList st fvs = some fvsP ∧
        Store.decodeE st mty = some mtyP)
      (Ind.targetMajorOf .verified fe p pfvs fvs mty)
      (fun st r v => dMajor st r = some v)
      (ConLeche.targetMajorOf (pureOps .verified) (mkFEnv env) pP pfvsP fvsP mtyP) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hsh, hpf, hfv, hmty⟩ := hpre
  obtain ⟨hmems, -, hnP, -, hres, -⟩ := dShape_inv_rc' hsh
  simp only [Ind.targetMajorOf] at hrun
  obtain ⟨args, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hargs⟩ := getAppArgs_run_rc' _ hok.state hmty k1
  rw [hs1] at z1
  obtain ⟨hd, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨hs2, hhd⟩ := getAppFn_run_rc' _ hok.state hmty k2
  rw [hs2] at z2
  obtain ⟨tg, s2a, k2a, z2a⟩ := AM.bind_ok z2
  obtain ⟨hs2a, rfl⟩ := tagOf_run_rc' hok.state.wf hhd k2a
  rw [hs2a] at z2a
  by_cases ct : (exprTag_rc' mtyP.getAppFn == ETag.const) = true
  case neg => rw [ite_eq_right ct] at z2a; exact absurd z2a (fun hc => AM.fail_ok hc)
  rw [ite_eq_left ct] at z2a
  obtain ⟨IP, usP, hg⟩ := exprTag_const_rc' ct
  rw [hg] at hhd
  obtain ⟨I, us, hv, -, -, hIn, hus⟩ := decodeE_const_inv hhd
  obtain ⟨o, s3, k3, z3⟩ := AM.bind_ok z2a
  obtain ⟨hs3, rfl⟩ := viewConst_run_rc' hv k3
  rw [hs3] at z3
  dsimp only at z3
  simp only [ConLeche.targetMajorOf, hg]
  have hfi := findIdx_handle_eq_rc' hok.state.wf hIn (BlockShape.memberNames_spec hsh)
  rw [hfi] at z3
  cases hft : pP.memberNames.findIdx? (· == IP) with
  | some t =>
    rw [hft] at z3
    dsimp only at z3 ⊢
    obtain ⟨ms, s4, k4, z4⟩ := AM.bind_ok z3
    obtain ⟨hms, hs4⟩ := unwrapOr_ok_rc' k4
    rw [hs4] at z4
    have hj := mapM_option_getElem?_rc' (st := (IndCtx.store s₀)) hmems t
    rw [hms] at hj
    obtain ⟨msP, hmsP, hdm⟩ := hj
    obtain ⟨bl, s6, k6, z6⟩ := AM.bind_ok z4
    obtain ⟨p6, hbl⟩ := paramLevels_spec p.lps pP.lps s₀ s6 bl hok.state
      (BlockShape.lps_spec hsh) k6
    have hb1 := beq_lshandle_eq_rc' p6.ok.wf (denoteLs_ext_rc' hus p6.ext) hbl
    have hb2 := beq_of_denoteEList_rc' p6.ok.wf
      (denoteEList_take_rc' (denoteEList_ext_rc' p6.ext _ _ hargs) p.nP)
      (denoteEList_take_rc' (denoteEList_ext_rc' p6.ext _ _ hfv) p.nP)
    rw [hmsP]
    by_cases cm : (us == bl && List.take p.nP args == List.take p.nP fvs) = true
    · rw [ite_eq_left cm] at z6
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z6
      rw [hb1, hb2, hnP] at cm
      refine ⟨p6.toCore hok, _, ?_, FOk.bind FOk.unwrapOr
        (by rw [ite_eq_left cm]; exact FOk.pure _)⟩
      obtain ⟨-, hnidx, hdc, -⟩ := dMember_inv_rc' hdm
      simp only [dMajor, denoteN_ext_rc' hIn p6.ext, denoteLs_ext_rc' hus p6.ext,
        denoteEList_take_rc' (denoteEList_ext_rc' p6.ext _ _ hfv), dCtors_ext_rc' p6.ext _ _ hdc,
        denoteEList_ext_rc' p6.ext _ _ hpf, hnP, hnidx, List.mapM_nil]
      rfl
    · rw [ite_eq_right cm] at z6; exact absurd z6 (fun hc => AM.fail_ok hc)
  | none =>
    rw [hft] at z3
    dsimp only at z3 ⊢
    obtain ⟨q, s4, k4, z4⟩ := AM.bind_ok z3
    obtain ⟨p4, hq⟩ := internName_run_rc' _ hok.state (by unfold Ind.pinQuot at k4; exact k4)
    have c4 := p4.toCore hok
    have hbq := beq_handle_eq_rc' c4.ok.state.wf (denoteN_ext_rc' hIn p4.ext) hq
    by_cases cq : (I == q) = true
    · rw [ite_eq_left cq] at z4; exact absurd z4 (fun hc => AM.fail_ok hc)
    rw [ite_eq_right cq] at z4
    rw [hbq] at cq
    rw [ite_eq_right cq]
    obtain ⟨o2, s5, k5, z5⟩ := AM.bind_ok z4
    obtain ⟨p5, ho2⟩ := targetCtorsOf_spec (env := env) fe I IP s4 s5 o2 c4.ok.state
      ⟨(hI (σ := σ)).view c4.ok.kok, denoteN_ext_rc' hIn p4.ext⟩ k5
    cases o2 with
    | none => exact absurd z5 (fun hc => AM.fail_ok hc)
    | some t2 =>
    obtain ⟨nPc, ctors⟩ := t2
    obtain ⟨⟨nPcP, ctorsP⟩, hco, hnpc, hctors⟩ := ho2
    simp only at hnpc
    subst hnpc
    rw [hco]
    dsimp only at z5 ⊢
    have c5 := c4.trans (p5.toCore c4.ok)
    have hds := denoteEList_take_rc' (denoteEList_ext_rc' (p4.ext.trans p5.ext) _ _ hargs) nPc
    have hlen : (List.take nPc args).length = (List.take nPc mtyP.getAppArgs).length :=
      denoteEList_length_rc' hds
    by_cases cl : ((List.take nPc args).length != nPc) = true
    · rw [ite_eq_left cl] at z5; exact absurd z5 (fun hc => AM.fail_ok hc)
    rw [ite_eq_right cl] at z5
    obtain ⟨cls, s6, k6, z6⟩ := AM.bind_ok z5
    obtain ⟨p6, hcls⟩ := allM_E_pstep_rc' (fun _ => True) (fun _ h => h)
      (fun e eP s₀ s' b hok _ he hrun => RC.closed1_run hok he hrun)
      _ _ s5 s6 cls p5.ok trivial hds k6
    have c6 := c5.trans (p6.toCore c5.ok)
    by_cases cc : (!cls) = true
    · rw [ite_eq_left cc] at z6; exact absurd z6 (fun hc => AM.fail_ok hc)
    rw [ite_eq_right cc] at z6
    have hcl1 : ((List.take nPc mtyP.getAppArgs).length == nPc &&
        (List.take nPc mtyP.getAppArgs).all fun x => x.bvarB == 0 && decide (x.fvarB ≤ pP.nP))
          = true := by
      rw [← hlen, ← hnP]
      have e1 : ((List.take nPc args).length == nPc) = true := by simpa using cl
      have e2 : cls = true := by simpa using cc
      rw [e1, ← hcls, e2]; rfl
    rw [ite_eq_left hcl1]
    obtain ⟨an, s7, k7, z7⟩ := AM.bind_ok z6
    obtain ⟨p7, han⟩ := anyM_E_pstep_rc' (fun st => denoteNList st p.memberNames =
        some pP.memberNames) (fun hx h => denoteNListE_ext_rc' hx _ _ h)
      (fun e eP s₀ s' b hok hq he hrun => nestOcc_spec p.memberNames pP.memberNames 0 0 e eP
        s₀ s' b hok ⟨hq, he⟩ hrun)
      _ _ s6 s7 an p6.ok (denoteNListE_ext_rc' c6.ext _ _ (BlockShape.memberNames_spec hsh))
      (denoteEList_ext_rc' p6.ext _ _ hds) k7
    have c7 := c6.trans (p7.toCore c6.ok)
    by_cases ca : an = true
    case neg => rw [ite_eq_right ca] at z7; exact absurd z7 RC.failBindOk
    rw [ite_eq_left ca] at z7
    rw [han] at ca
    rw [ite_eq_left ca]
    have z8 := z7
    obtain ⟨ni, s9, k9, z9⟩ := AM.bind_ok z8
    obtain ⟨c9, ⟨niP, lP⟩, ⟨hni1, hni2⟩, hFo⟩ := targetOutsideInst_spec fe henv I IP us usP _ _
      s7 s9 ni c7.ok ⟨denoteN_ext_rc' hIn c7.ext, denoteLs_ext_rc' hus c7.ext,
        denoteEList_ext_rc' (p6.ext.trans p7.ext) _ _ hds⟩ k9
    have c79 := c7.trans c9
    obtain ⟨nIdx, sI⟩ := ni
    dsimp only at z9 hni1 hni2
    obtain ⟨lv, s10, k10, z10⟩ := AM.bind_ok z9
    obtain ⟨c10, rfl⟩ := lvlEq?_crun_rc' c9.ok hni2
      (denoteL_ext_rc' hres (c79.ext)) k10
    obtain ⟨b, s11, k11, z11⟩ := AM.bind_ok z10
    obtain ⟨hlv, hs11⟩ := liftFueled_ok_rc' k11
    replace hlv := Option.some.inj hlv
    rw [hs11] at z11
    by_cases cb : b = true
    case neg => rw [ite_eq_right cb] at z11; exact absurd z11 RC.failBindOk
    rw [ite_eq_left cb] at z11
    have z12 := z11
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z12
    have c10' := c79.trans c10
    refine ⟨c10', ConLeche.TargetMajor.mk IP usP (List.take nPc mtyP.getAppArgs) nPc niP ctorsP
      none [] pfvsP, ?_,
      FOk.bind hFo ?_⟩
    · simp only [dMajor, denoteN_ext_rc' hIn c10'.ext, denoteLs_ext_rc' hus c10'.ext,
        denoteEList_ext_rc' (p6.ext.trans (p7.ext.trans (c9.ext.trans c10.ext))) _ _ hds,
        dCtors_ext_rc' (p6.ext.trans (p7.ext.trans (c9.ext.trans c10.ext))) _ _ hctors,
        denoteEList_ext_rc' c10'.ext _ _ hpf, hni1, List.mapM_nil]
      rfl
    · rw [ite_eq_left (hlv.trans cb)]; exact FOk.pure _

end ConLecheX86.Link.Ind
