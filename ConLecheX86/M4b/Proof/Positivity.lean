-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4b.Proof.FieldTele
public import ConLecheX86.M4b.Proof.StructParts
public import ConLecheX86.M4b.Proof.SumInstall
public import ConLeche.Verify.Cached.NestPosC
import all Init.Data.List.Control
public import ConLecheX86.M4b.Proof.PosWalks
public import ConLecheX86.M4b.Proof.Rel
public import ConLeche.Verify.Inductives.NestScope
public import ConLeche.Verify.Inductives.NestContInv
public import ConLeche.Verify.Inductives.NestCallSyn
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.NewText
public import ConLecheX86.M4b.Proof.Compat
public import ConLecheX86.M3a.Inst1Link
public import ConLecheX86.M3a.AbstractLink
public import ConLecheX86.M3a.InstListLink

@[expose] public section

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}

section Base

def exprTag_pos' : Expr → Ind.ETag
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

theorem getStore_run_pos' {s s' : σ} {st : Store}
    (h : (Ind.getStore : AM σ Store) s = .ok (st, s')) : st = IndCtx.store s ∧ s' = s := by
  have he : ((IndCtx.store s, s) : Store × σ) = (st, s') := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem view_run_pos' {s s' : σ} {h : Handle} {v : NodeE}
    (hrun : (Ind.view h : AM σ NodeE) s = .ok (v, s')) :
    s' = s ∧ (IndCtx.store s).viewE? h = some v := by
  unfold Ind.view at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_pos' hg
  subst s₁
  cases hw : (IndCtx.store s).viewE? h with
  | none => rw [hw] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hw] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

theorem failDanglingE_ok_pos' {α : Type} {r : α} {s s' : σ}
    (h : (Ind.failDanglingE : AM σ α) s = .ok (r, s')) : False :=
  AM.fail_ok h

theorem viewConst_run_pos' {s s' : σ} {h : Handle} {v : NodeE} {r : Option (Handle × Handle)}
    (hv : (IndCtx.store s).viewE? h = some v)
    (hrun : (Ind.viewConst h : AM σ (Option (Handle × Handle))) s = .ok (r, s')) :
    s' = s ∧ r = (match v with | .const n us => some (n, us) | _ => none) := by
  unfold Ind.viewConst at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_pos' hg
  subst s₁
  rw [hv] at hrun
  cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun) <;> exact ⟨rfl, rfl⟩

theorem viewApp_run_pos' {s s' : σ} {h : Handle} {v : NodeE} {r : Option (Handle × Handle)}
    (hv : (IndCtx.store s).viewE? h = some v)
    (hrun : (Ind.viewApp h : AM σ (Option (Handle × Handle))) s = .ok (r, s')) :
    s' = s ∧ r = (match v with | .app f a => some (f, a) | _ => none) := by
  unfold Ind.viewApp at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_pos' hg
  subst s₁
  rw [hv] at hrun
  cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun) <;> exact ⟨rfl, rfl⟩

theorem viewFVarIdx_run_pos' {s s' : σ} {h : Handle} {v : NodeE} {r : Option Nat}
    (hv : (IndCtx.store s).viewE? h = some v)
    (hrun : (Ind.viewFVarIdx h : AM σ (Option Nat)) s = .ok (r, s')) :
    s' = s ∧ r = (match v with | .fvar i _ => some i | _ => none) := by
  unfold Ind.viewFVarIdx at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_pos' hg
  subst s₁
  rw [hv] at hrun
  cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun) <;> exact ⟨rfl, rfl⟩

theorem viewBind_run_pos' {s s' : σ} {h : Handle} {v : NodeE} {r : Option (Handle × Handle)}
    (hv : (IndCtx.store s).viewE? h = some v)
    (hrun : (Ind.viewBind h : AM σ (Option (Handle × Handle))) s = .ok (r, s')) :
    s' = s ∧ r = (match v with
      | .lam t b => some (t, b)
      | .forallE t b => some (t, b)
      | _ => none) := by
  unfold Ind.viewBind at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_pos' hg
  subst s₁
  rw [hv] at hrun
  cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun) <;> exact ⟨rfl, rfl⟩

/-! ### The decode, inverted at a node -/

theorem denote_bvar_inv_pos' {st : Store} (hwf : st.WF) {h : Handle} {i : Nat} {e : Expr}
    (hw : st.viewE? h = some (.bvar i)) (he : st.decodeE h = some e) : e = .bvar i := by
  rw [decodeE_of_view hwf hw] at he; exact (Option.some.inj he).symm

theorem denote_fvar_inv_pos' {st : Store} (hwf : st.WF) {h : Handle} {k : Nat} {ty : Handle}
    {e : Expr} (hw : st.viewE? h = some (.fvar k ty)) (he : st.decodeE h = some e) :
    ∃ t, e = .fvar k t ∧ st.decodeE ty = some t := by
  rw [decodeE_of_view hwf hw] at he
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨t, ht, rfl⟩ := he; exact ⟨t, rfl, ht⟩

theorem denote_sort_inv_pos' {st : Store} (hwf : st.WF) {h : Handle} {u : Handle} {e : Expr}
    (hw : st.viewE? h = some (.sort u)) (he : st.decodeE h = some e) :
    ∃ l, e = .sort l ∧ st.decodeL u = some l := by
  rw [decodeE_of_view hwf hw] at he
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨l, hl, rfl⟩ := he; exact ⟨l, rfl, hl⟩

theorem denote_const_inv_pos' {st : Store} (hwf : st.WF) {h : Handle} {n us : Handle} {e : Expr}
    (hw : st.viewE? h = some (.const n us)) (he : st.decodeE h = some e) :
    ∃ nm ls, e = .const nm ls ∧ st.decodeN n = some nm ∧ st.decodeLs us = some ls := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt2_eq_some] at he
  obtain ⟨nm, ls, hn, hl, rfl⟩ := he; exact ⟨nm, ls, rfl, hn, hl⟩

/-- con-ron `denote_lit_inv`, at a natural-number literal node. -/
theorem denote_natLit_inv_pos' {st : Store} (hwf : st.WF) {h : Handle} {v : Nat} {e : Expr}
    (hw : st.viewE? h = some (.natLit v)) (he : st.decodeE h = some e) :
    e = .lit (.natVal v) := by
  rw [decodeE_of_view hwf hw] at he; exact (Option.some.inj he).symm

/-- con-ron `denote_lit_inv`, at a node over bytes (a string or a byte array literal). -/
theorem denote_strLit_inv_pos' {st : Store} (hwf : st.WF) {h : Handle} {x : Handle} {e : Expr}
    (hw : st.viewE? h = some (.strLit x)) (he : st.decodeE h = some e) :
    ∃ l, e = .lit l ∧ IsBytesLit x l := by
  obtain ⟨l, hl, rfl⟩ := decodeE_bytesLit hw he
  exact ⟨l, rfl, hl⟩

theorem denote_app_inv_pos' {st : Store} (hwf : st.WF) {h f a : Handle} {e : Expr}
    (hw : st.viewE? h = some (.app f a)) (he : st.decodeE h = some e) :
    ∃ ef ea, e = .app ef ea ∧ st.decodeE f = some ef ∧ st.decodeE a = some ea := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt2_eq_some] at he
  obtain ⟨x, y, hx, hy, rfl⟩ := he; exact ⟨x, y, rfl, hx, hy⟩

theorem denote_lam_inv_pos' {st : Store} (hwf : st.WF) {h ty b : Handle} {e : Expr}
    (hw : st.viewE? h = some (.lam ty b)) (he : st.decodeE h = some e) :
    ∃ et eb, e = .lam et eb ∧ st.decodeE ty = some et ∧ st.decodeE b = some eb := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt2_eq_some] at he
  obtain ⟨x, y, hx, hy, rfl⟩ := he; exact ⟨x, y, rfl, hx, hy⟩

theorem denote_forallE_inv_pos' {st : Store} (hwf : st.WF) {h ty b : Handle} {e : Expr}
    (hw : st.viewE? h = some (.forallE ty b)) (he : st.decodeE h = some e) :
    ∃ et eb, e = .forallE et eb ∧ st.decodeE ty = some et ∧ st.decodeE b = some eb := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt2_eq_some] at he
  obtain ⟨x, y, hx, hy, rfl⟩ := he; exact ⟨x, y, rfl, hx, hy⟩

theorem denote_letE_inv_pos' {st : Store} (hwf : st.WF) {h ty w b : Handle} {e : Expr}
    (hw : st.viewE? h = some (.letE ty w b)) (he : st.decodeE h = some e) :
    ∃ et ew eb, e = .letE et ew eb ∧ st.decodeE ty = some et ∧
      st.decodeE w = some ew ∧ st.decodeE b = some eb := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt3_eq_some] at he
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := he; exact ⟨x, y, z, rfl, hx, hy, hz⟩

theorem denote_proj_inv_pos' {st : Store} (hwf : st.WF) {h : Handle} {n : Handle} {i : Nat}
    {sub : Handle} {e : Expr} (hw : st.viewE? h = some (.proj n i sub))
    (he : st.decodeE h = some e) :
    ∃ nm es, e = .proj nm i es ∧ st.decodeN n = some nm ∧ st.decodeE sub = some es := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt2_eq_some] at he
  obtain ⟨x, y, hx, hy, rfl⟩ := he; exact ⟨x, y, rfl, hx, hy⟩

theorem viewE_of_decode_pos' {st : Store} {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    ∃ v, st.viewE? h = some v := by
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE.eq_def, hv] at hd; exact nomatch hd
  | some v => exact ⟨v, rfl⟩

theorem tagOf_run_pos' {s s' : σ} {h : Handle} {e : Expr} {t : Ind.ETag}
    (hwf : (IndCtx.store s).WF) (hd : (IndCtx.store s).decodeE h = some e)
    (hrun : (Ind.tagOf h : AM σ Ind.ETag) s = .ok (t, s')) : s' = s ∧ t = exprTag_pos' e := by
  obtain ⟨v, hv⟩ := viewE_of_decode_pos' hd
  unfold Ind.tagOf at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_pos' hg
  subst s₁
  rw [hv] at hrun
  cases v
  case bvar i =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; rw [denote_bvar_inv_pos' hwf hv hd]; exact ⟨rfl, rfl⟩
  case fvar k ty =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, rfl, _⟩ := denote_fvar_inv_pos' hwf hv hd; exact ⟨rfl, rfl⟩
  case sort u =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, rfl, _⟩ := denote_sort_inv_pos' hwf hv hd; exact ⟨rfl, rfl⟩
  case const n us =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, rfl, _, _⟩ := denote_const_inv_pos' hwf hv hd; exact ⟨rfl, rfl⟩
  case app f a =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, rfl, _, _⟩ := denote_app_inv_pos' hwf hv hd; exact ⟨rfl, rfl⟩
  case lam ty b =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, rfl, _, _⟩ := denote_lam_inv_pos' hwf hv hd; exact ⟨rfl, rfl⟩
  case forallE ty b =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, rfl, _, _⟩ := denote_forallE_inv_pos' hwf hv hd; exact ⟨rfl, rfl⟩
  case letE ty w b =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, _, rfl, _, _, _⟩ := denote_letE_inv_pos' hwf hv hd; exact ⟨rfl, rfl⟩
  case natLit k =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; rw [denote_natLit_inv_pos' hwf hv hd]; exact ⟨rfl, rfl⟩
  case strLit x =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, rfl, _⟩ := denote_strLit_inv_pos' hwf hv hd; exact ⟨rfl, rfl⟩
  case proj n i sub =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, rfl, _, _⟩ := denote_proj_inv_pos' hwf hv hd; exact ⟨rfl, rfl⟩

/-! ### The transports -/

theorem denote_ext_pos' {st st' : Store} {h : Handle} {e : Expr}
    (hd : st.decodeE h = some e) (hx : Store.Ext st st') : st'.decodeE h = some e :=
  decodeE_ext hx hd

theorem denoteN_ext_pos' {st st' : Store} {c : Handle} {x : ConLeche.Name}
    (hd : st.decodeN c = some x) (hx : Store.Ext st st') : st'.decodeN c = some x :=
  decodeN_ext hx hd

theorem denoteLs_ext_pos' {st st' : Store} {c : Handle} {us : List Level}
    (hd : st.decodeLs c = some us) (hx : Store.Ext st st') : st'.decodeLs c = some us :=
  decodeLs_ext hx hd

theorem denoteEList_ext_pos' {st st' : Store} (hx : Store.Ext st st') :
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
        rw [decodeE_ext hx hj, denoteEList_ext_pos' hx js ys hjs]
        exact h

theorem denoteNListE_ext_pos' {st st' : Store} (hx : Store.Ext st st')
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

theorem denoteNList_length_pos' {st : Store} :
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

theorem denoteEList_length_pos' {st : Store} :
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

theorem denoteEList_getElem?_pos' {st : Store} :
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

theorem denoteNList_getElem?_pos' {st : Store} :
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

theorem beq_handle_eq_pos' {st : Store} (hwf : st.WF) {c n : Handle} {nm y : ConLeche.Name}
    (hn : st.decodeN c = some nm) (hy : st.decodeN n = some y) : (c == n) = (nm == y) :=
  (beq_decodeN hwf hn hy).symm

theorem beq_lshandle_eq_pos' {st : Store} (hwf : st.WF) {a b : Handle} {x y : List Level}
    (ha : st.decodeLs a = some x) (hb : st.decodeLs b = some y) : (a == b) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl; rw [ha] at hb; exact Option.some.inj hb
  · rintro rfl; exact decodeLs_inj hwf ha hb

theorem beq_of_denoteEList_pos' {st : Store} (hwf : st.WF) :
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

theorem contains_handle_eq_pos' {st : Store} (hwf : st.WF) {n : Handle} {nm : ConLeche.Name}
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
        simp only [List.contains_cons, beq_handle_eq_pos' hwf hn ha, ih has]

theorem findIdx_handle_eq_pos' {st : Store} (hwf : st.WF) {n : Handle} {nm : ConLeche.Name}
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
        simp only [List.findIdx?_cons, beq_handle_eq_pos' hwf ha hn, ih has]

theorem mapM_option_snoc_pos' {α β : Type} {f : α → Option β} :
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

theorem dKey_ext_pos' {st st' : Store} (hx : Store.Ext st st') {k : Ind.NestKey}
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
  rw [decodeN_ext hx h1, decodeLs_ext hx h2, denoteEList_ext_pos' hx _ _ h3]
  exact h

theorem mapM_option_ext_pos' {α β : Type} {f g : α → Option β}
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
        rw [h x y hx, mapM_option_ext_pos' h xs zs hxs]
        exact hm

theorem dHole_ext_pos' {st st' : Store} (hx : Store.Ext st st') {k : Ind.NestHole}
    {y : ConLeche.NestHole} (h : dHole st k = some y) : dHole st' k = some y := by
  simp only [dHole, Option.map_eq_some_iff] at h ⊢
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, dKey_ext_pos' hx hq, rfl⟩

theorem dProg_ext_pos' {st st' : Store} (hx : Store.Ext st st') {prog : List Ind.NestHole}
    {y : List ConLeche.NestHole} (h : dProg st prog = some y) : dProg st' prog = some y := by
  simp only [dProg, Option.map_eq_some_iff] at h ⊢
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, mapM_option_ext_pos' (fun _ _ hd => dHole_ext_pos' hx hd) _ _ hq, rfl⟩

theorem dCtx_ext_pos' (find? : ConLeche.Name → Option ConstantInfo) {st st' : Store}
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
  rw [denoteNListE_ext_pos' hx _ _ h1, denoteNListE_ext_pos' hx _ _ h2, denoteEList_ext_pos' hx _ _ h3,
    decodeL_ext hx h4,
    show k.formers.mapM (Store.decCV st') = some f from
      mapM_option_ext_pos' (fun _ _ hd => decCV_ext hx hd) _ _ h6,
    decodeLs_ext hx h5]
  exact h

theorem intern_run_pos' {s s' : σ} {v : Node} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : (Ind.intern v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern v = some (h, IndCtx.store s') := by
  unfold Ind.intern at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_pos' hg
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

theorem internAppE_run_pos' {s s' : σ} {f a : Handle} {fP aP : Expr} {h : Handle}
    (hok : StateOK s) (hf : (IndCtx.store s).decodeE f = some fP)
    (ha : (IndCtx.store s).decodeE a = some aP)
    (hrun : (Ind.internAppE f a : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.app fP aP) := by
  obtain ⟨hs, hi⟩ := intern_run_pos' hok
    (by simp only [Store.KidsOK, hf, ha, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkApp_spec hok.wf hf ha hi).2.2⟩

theorem internLamE_run_pos' {s s' : σ} {ty b : Handle} {tyP bP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hb : (IndCtx.store s).decodeE b = some bP)
    (hrun : (Ind.internLamE ty b : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.lam tyP bP) := by
  obtain ⟨hs, hi⟩ := intern_run_pos' hok
    (by simp only [Store.KidsOK, ht, hb, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkLam_spec hok.wf ht hb hi).2.2⟩

theorem internForallEE_run_pos' {s s' : σ} {ty b : Handle} {tyP bP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hb : (IndCtx.store s).decodeE b = some bP)
    (hrun : (Ind.internForallEE ty b : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.forallE tyP bP) := by
  obtain ⟨hs, hi⟩ := intern_run_pos' hok
    (by simp only [Store.KidsOK, ht, hb, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkForallE_spec hok.wf ht hb hi).2.2⟩

theorem internLetEE_run_pos' {s s' : σ} {ty v b : Handle} {tyP vP bP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hv : (IndCtx.store s).decodeE v = some vP) (hb : (IndCtx.store s).decodeE b = some bP)
    (hrun : (Ind.internLetEE ty v b : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.letE tyP vP bP) := by
  obtain ⟨hs, hi⟩ := intern_run_pos' hok
    (by simp only [Store.KidsOK, ht, hv, hb, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkLetE_spec hok.wf ht hv hb hi).2.2⟩

theorem internProjE_run_pos' {s s' : σ} {n : Handle} {nm : ConLeche.Name} {i : Nat} {e : Handle}
    {eP : Expr} {h : Handle} (hok : StateOK s) (hn : (IndCtx.store s).decodeN n = some nm)
    (he : (IndCtx.store s).decodeE e = some eP)
    (hrun : (Ind.internProjE n i e : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.proj nm i eP) := by
  obtain ⟨hs, hi⟩ := intern_run_pos' hok
    (by simp only [Store.KidsOK, hn, he, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkProj_spec hok.wf hn he hi).2.2⟩

theorem internConstE_run_pos' {s s' : σ} {n : Handle} {nm : ConLeche.Name} {us : Handle}
    {usP : List Level} {h : Handle} (hok : StateOK s) (hn : (IndCtx.store s).decodeN n = some nm)
    (hus : (IndCtx.store s).decodeLs us = some usP)
    (hrun : (Ind.internConstE n us : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.const nm usP) := by
  obtain ⟨hs, hi⟩ := intern_run_pos' hok
    (by simp only [Store.KidsOK, hn, hus, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkConst_spec hok.wf hn hus hi).2.2⟩

theorem internSortE_run_pos' {s s' : σ} {u : Handle} {uP : Level} {h : Handle}
    (hok : StateOK s) (hu : (IndCtx.store s).decodeL u = some uP)
    (hrun : (Ind.internSortE u : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.sort uP) := by
  obtain ⟨hs, hi⟩ := intern_run_pos' hok (by simp only [Store.KidsOK, hu, Option.isSome_some]) hrun
  exact ⟨hs, (mkSort_spec hok.wf hu hi).2.2⟩

theorem internFVarE_run_pos' {s s' : σ} {k : Nat} {ty : Handle} {tyP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hrun : (Ind.internFVarE k ty : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.fvar k tyP) := by
  obtain ⟨hs, hi⟩ := intern_run_pos' hok (by simp only [Store.KidsOK, ht, Option.isSome_some]) hrun
  exact ⟨hs, (mkFVar_spec hok.wf ht hi).2.2⟩

theorem zeroLevel_run_pos' {s s' : σ} {u : Handle} (hok : StateOK s)
    (hrun : (Ind.zeroLevel : AM σ Handle) s = .ok (u, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeL u = some .zero := by
  obtain ⟨hs, hi⟩ := intern_run_pos' hok (by simp only [Store.KidsOK]) hrun
  exact ⟨hs, (mkLZero_spec hok.wf hi).2.2⟩

theorem mkAppN_run_pos' : ∀ (args : List Handle) (argsP : List Expr) {s s' : σ}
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
        obtain ⟨hstep1, hg⟩ := internAppE_run_pos' hok hf ha h1
        obtain ⟨hstep2, hr⟩ := ih xs hstep1.ok hg (denoteEList_ext_pos' hstep1.ext _ _ has) h2
        exact ⟨hstep1.trans hstep2, hr⟩

theorem denoteL_ext_pos' {st st' : Store} {c : Handle} {u : Level}
    (hd : st.decodeL c = some u) (hx : Store.Ext st st') : st'.decodeL c = some u :=
  decodeL_ext hx hd

theorem denoteCV_ext_pos' {st st' : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) (hx : Store.Ext st st') : Store.decCV st' cv = some c :=
  decCV_ext hx h

theorem denoteNList_eq_decNs_pos' {st : Store} :
    ∀ hs : List Handle, denoteNList st hs = st.decNs hs
  | [] => rfl
  | a :: as => by
    simp only [denoteNList, Store.decNs, List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
    rw [← Store.decNs, ← denoteNList_eq_decNs_pos' as]
    cases st.decodeN a <;> cases denoteNList st as <;> rfl

theorem denoteEList_eq_mapM_pos' {st : Store} :
    ∀ hs : List Handle, denoteEList st hs = hs.mapM st.decodeE
  | [] => rfl
  | a :: as => by
    simp only [denoteEList, List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
    rw [← denoteEList_eq_mapM_pos' as]
    cases st.decodeE a <;> cases denoteEList st as <;> rfl

/-! ### List facts -/

theorem denoteEList_append_pos' {st : Store} :
    ∀ {xs ys : List Handle} {a b : List Expr},
      denoteEList st xs = some a → denoteEList st ys = some b →
      denoteEList st (xs ++ ys) = some (a ++ b) := by
  intro xs ys a b ha hb
  rw [denoteEList_eq_mapM_pos'] at ha hb ⊢
  rw [List.mapM_append, ha, hb]; rfl

theorem denoteEList_snoc_pos' {st : Store} {xs : List Handle} {a : Handle} {xsP : List Expr}
    {aP : Expr} (hxs : denoteEList st xs = some xsP) (ha : st.decodeE a = some aP) :
    denoteEList st (xs ++ [a]) = some (xsP ++ [aP]) :=
  denoteEList_append_pos' hxs (by simp only [denoteEList, ha])

theorem denoteEList_cons_inv_pos' {st : Store} {a : Handle} {as : List Handle}
    {zs : List Expr} (h : denoteEList st (a :: as) = some zs) :
    ∃ x xs, st.decodeE a = some x ∧ denoteEList st as = some xs ∧ zs = x :: xs := by
  simp only [denoteEList] at h
  cases ha : st.decodeE a with
  | none => rw [ha] at h; simp at h
  | some x =>
    cases has : denoteEList st as with
    | none => rw [ha, has] at h; simp at h
    | some xs =>
      rw [ha, has] at h
      exact ⟨x, xs, rfl, rfl, (Option.some.inj h).symm⟩

theorem denoteEList_cons_pos' {st : Store} {x : Handle} {xs : List Handle} {xP : Expr}
    {xsP : List Expr} (hx : st.decodeE x = some xP) (hxs : denoteEList st xs = some xsP) :
    denoteEList st (x :: xs) = some (xP :: xsP) := by
  simp only [denoteEList, hx, hxs]

theorem denoteEList_take_pos' {st : Store} {xs : List Handle} {xsP : List Expr}
    (h : denoteEList st xs = some xsP) (n : Nat) :
    denoteEList st (xs.take n) = some (xsP.take n) := by
  rw [denoteEList_eq_mapM_pos'] at h ⊢
  induction xs generalizing xsP n with
  | nil => simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; simp
  | cons a as ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases ha : st.decodeE a with
    | none => rw [ha] at h; simp at h
    | some y =>
      cases has : as.mapM st.decodeE with
      | none => rw [ha, has] at h; simp at h
      | some ys =>
        rw [ha, has] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        cases n with
        | zero => simp
        | succ n =>
          simp only [List.take_succ_cons, List.mapM_cons, Option.bind_eq_bind, Option.pure_def,
            ha, ih has n, Option.bind_some]

theorem denoteEList_drop_pos' {st : Store} {xs : List Handle} {xsP : List Expr}
    (h : denoteEList st xs = some xsP) (n : Nat) :
    denoteEList st (xs.drop n) = some (xsP.drop n) := by
  rw [denoteEList_eq_mapM_pos'] at h ⊢
  induction xs generalizing xsP n with
  | nil => simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; simp
  | cons a as ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases ha : st.decodeE a with
    | none => rw [ha] at h; simp at h
    | some y =>
      cases has : as.mapM st.decodeE with
      | none => rw [ha, has] at h; simp at h
      | some ys =>
        rw [ha, has] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        cases n with
        | zero => simp only [List.drop_zero, List.mapM_cons, Option.bind_eq_bind,
            Option.pure_def, ha, has, Option.bind_some]
        | succ n => simp only [List.drop_succ_cons]; exact ih has n

/-! ### The spine readers, as runs: read-only walks -/

theorem getAppFn_run_pos' : ∀ (fuel : Nat) {s s' : σ} {h r : Handle} {e : Expr}, StateOK s →
    (IndCtx.store s).decodeE h = some e → (Ind.getAppFn fuel h : AM σ Handle) s = .ok (r, s') →
    s' = s ∧ (IndCtx.store s).decodeE r = some e.getAppFn := by
  intro fuel
  induction fuel with
  | zero => intro s s' h r e _ _ hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro s s' h r e hok hd hrun
    rw [Ind.getAppFn] at hrun
    obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_run_pos' hok.wf hd h1
    cases e with
    | app ef ea =>
      obtain ⟨f, a, hv, -, -, hf, -⟩ := decodeE_app_inv hd
      rw [ite_eq_left (by rfl)] at h2
      obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, rfl⟩ := viewApp_run_pos' hv h3
      rw [Expr.getAppFn]
      exact ih hok hf h4
    | _ =>
      rw [ite_eq_right (by simp only [exprTag_pos']; decide)] at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨rfl, hd⟩

theorem getAppArgs_run_pos' : ∀ (fuel : Nat) {s s' : σ} {h : Handle} {r : List Handle} {e : Expr},
    StateOK s → (IndCtx.store s).decodeE h = some e →
    (Ind.getAppArgs fuel h : AM σ (List Handle)) s = .ok (r, s') →
    s' = s ∧ denoteEList (IndCtx.store s) r = some e.getAppArgs := by
  intro fuel
  induction fuel with
  | zero => intro s s' h r e _ _ hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro s s' h r e hok hd hrun
    rw [Ind.getAppArgs] at hrun
    obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_run_pos' hok.wf hd h1
    cases e with
    | app ef ea =>
      obtain ⟨f, a, hv, -, -, hf, ha⟩ := decodeE_app_inv hd
      rw [ite_eq_left (by rfl)] at h2
      obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, rfl⟩ := viewApp_run_pos' hv h3
      obtain ⟨as, s₃, h5, h6⟩ := AM.bind_ok h4
      obtain ⟨rfl, has⟩ := ih hok hf h5
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
      exact ⟨rfl, denoteEList_snoc_pos' has ha⟩
    | _ =>
      rw [ite_eq_right (by simp only [exprTag_pos']; decide)] at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨rfl, rfl⟩

theorem stripPis_run_pos' : ∀ (k : Nat) {s s' : σ} {h : Handle} {e : Expr}
    {o : Option (List Handle × Handle)}, StateOK s → (IndCtx.store s).decodeE h = some e →
    (Ind.stripPis k h : AM σ (Option (List Handle × Handle))) s = .ok (o, s') →
    s' = s ∧ (o = none → e.stripPis k = none) ∧
      (∀ bs rest, o = some (bs, rest) → ∃ bsP restP, e.stripPis k = some (bsP, restP) ∧
        (IndCtx.store s).decodeE rest = some restP) := by
  intro k
  induction k with
  | zero =>
    intro s s' h e o _ hd hrun
    rw [Ind.stripPis] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨rfl, (fun hc => nomatch hc), fun bs rest hc => ?_⟩
    cases hc
    exact ⟨[], e, rfl, hd⟩
  | succ k ih =>
    intro s s' h e o hok hd hrun
    rw [Ind.stripPis] at hrun
    obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_run_pos' hok.wf hd h1
    cases e with
    | forallE et eb =>
      obtain ⟨ty, b, hv, -, -, -, hb⟩ := decodeE_forallE_inv hd
      rw [ite_eq_left (by rfl)] at h2
      obtain ⟨ob, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, rfl⟩ := viewBind_run_pos' hv h3
      obtain ⟨o', s₃, h5, h6⟩ := AM.bind_ok h4
      obtain ⟨rfl, hn, hs⟩ := ih hok hb h5
      cases o' with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
        refine ⟨rfl, fun _ => ?_, fun bs rest hc => (nomatch hc)⟩
        simp only [Expr.stripPis, hn rfl, Option.map_none]
      | some p =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
        obtain ⟨bsP, restP, hsp, hr⟩ := hs p.1 p.2 rfl
        refine ⟨rfl, (fun hc => nomatch hc), fun bs rest hc => ?_⟩
        cases hc
        exact ⟨et :: bsP, restP, by simp only [Expr.stripPis, hsp, Option.map_some], hr⟩
    | _ =>
      rw [ite_eq_right (by simp only [exprTag_pos']; decide)] at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨rfl, fun _ => rfl, fun bs rest hc => (nomatch hc)⟩

end Base
/-! ## Small run forms -/

theorem unwrapOr_ok {α : Type} {o : Option α} {e : Ind.CheckError} {a : α}
    {s s' : σ} (h : Ind.unwrapOr o e s = .ok (a, s')) : o = some a ∧ s' = s := by
  cases o with
  | none => exact absurd h (fun hc => AM.fail_ok hc)
  | some x =>
    simp only [Ind.unwrapOr] at h
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    exact ⟨rfl, rfl⟩

theorem liftFueled_ok {α : Type} {w : String} {o : Option α} {a : α}
    {s s' : σ} (h : Ind.liftFueled w o s = .ok (a, s')) : o = some a ∧ s' = s := by
  cases o with
  | none => exact absurd h (fun hc => AM.fail_ok hc)
  | some x =>
    simp only [Ind.liftFueled] at h
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    exact ⟨rfl, rfl⟩

/-! ## The environment index, read at a denoting name -/

section Find

variable {env : Env} {fe : EnvV}

theorem mapM_isSome_of_mem_pos' {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ {x : α}, x ∈ l → (f x).isSome
  | [], _, _, _, hx => by simp at hx
  | a :: l, l', hm, x, hx => by
    rw [List.mapM_cons] at hm
    cases ha : f a with
    | none => simp [ha] at hm
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at hm
      | some bs =>
        rcases List.mem_cons.mp hx with rfl | hx'
        · simp [ha]
        · exact mapM_isSome_of_mem_pos' hl hx'

theorem findV_decCI_isSome_pos' {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env)
    {h : Handle} {c : CInfoH} (hf : V.findV st h = some c) : (st.decCI c).isSome := by
  have hd := hV.decode
  simp only [EnvV.decode] at hd
  cases hb : V.base.decode st with
  | none => simp [hb] at hd
  | some benv =>
    cases ho : V.ovl.mapM st.decCI with
    | none => simp [hb, ho] at hd
    | some os =>
      unfold EnvV.findV at hf
      split at hf
      · rename_i c' hc'
        simp only [Option.some.injEq] at hf
        subst hf
        exact mapM_isSome_of_mem_pos' ho (List.mem_of_find?_eq_some hc')
      · simp only [EnvT.decode] at hb
        cases hcs : V.base.consts.toList.mapM st.decCI with
        | none => simp [hcs] at hb
        | some cs =>
          unfold EnvT.findH at hf
          split at hf
          · exact mapM_isSome_of_mem_pos' hcs (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf))
          · simp at hf

theorem find?_apply_pos' {fe : EnvV} {n : Handle} (s : σ) :
    (fe.find? n : AM σ (Option CInfoH)) s = .ok (EnvV.findV (IndCtx.store s) fe n, s) := rfl

theorem find?_run_pos' {fe : EnvV} {n : Handle} {s s' : σ} {r : Option CInfoH}
    (h : (fe.find? n : AM σ (Option CInfoH)) s = .ok (r, s')) :
    s' = s ∧ r = EnvV.findV (IndCtx.store s) fe n := by
  rw [find?_apply_pos'] at h
  have he := Except.ok.inj h
  exact ⟨(congrArg Prod.snd he).symm, (congrArg Prod.fst he).symm⟩

theorem find_none_pos' {st : Store} {env : Env} {fe : EnvV} (hie : EnvOKV st fe env) {n : Handle}
    {nP : ConLeche.Name} (hn : Store.decodeN st n = some nP)
    (hf : EnvV.findV st fe n = none) : env.find? nP = none := by
  have h1 := hie.find n nP hn
  rw [hf] at h1
  exact h1.symm

theorem find_some_pos' {st : Store} {env : Env} {fe : EnvV} (hie : EnvOKV st fe env) {n : Handle}
    {nP : ConLeche.Name} (hn : Store.decodeN st n = some nP) {ci : CInfoH}
    (hf : EnvV.findV st fe n = some ci) :
    ∃ c, Store.decCI st ci = some c ∧ env.find? nP = some c := by
  have h1 := hie.find n nP hn
  rw [hf, Option.bind_some] at h1
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (findV_decCI_isSome_pos' hie hf)
  exact ⟨c, hc, by rw [← h1, hc]⟩

theorem decCV_inv_pos' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) :
    st.decodeN cv.name = some c.name ∧ denoteNList st cv.lps = some c.levelParams ∧
      st.decodeE cv.type = some c.type := by
  simp only [Store.decCV] at h
  rw [← denoteNList_eq_decNs_pos'] at h
  cases h1 : st.decodeN cv.name with
  | none => rw [h1] at h; exact nomatch h
  | some n =>
  cases h2 : denoteNList st cv.lps with
  | none => rw [h1, h2] at h; exact nomatch h
  | some l =>
  cases h3 : st.decodeE cv.type with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some t =>
  rw [h1, h2, h3] at h
  obtain rfl := (Option.some.inj h).symm
  exact ⟨rfl, rfl, rfl⟩

theorem denoteCV_type_pos' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) : st.decodeE cv.type = some c.type :=
  (decCV_inv_pos' h).2.2

theorem decCI_ctorInfo_inv_pos' {st : Store} {cv : CValH} {nP nF : Nat} {T : Handle}
    {c : ConstantInfo} (h : Store.decCI st (.ctorInfo cv nP nF T) = some c) :
    ∃ cvP TP, Store.decCV st cv = some cvP ∧ st.decodeN T = some TP ∧
      c = .ctorInfo cvP nP nF TP := by
  simp only [Store.decCI] at h
  cases h1 : Store.decCV st cv with
  | none => rw [h1] at h; exact nomatch h
  | some cvP =>
  cases h2 : st.decodeN T with
  | none => rw [h1, h2] at h; exact nomatch h
  | some TP =>
  rw [h1, h2] at h
  exact ⟨cvP, TP, rfl, rfl, (Option.some.inj h).symm⟩

theorem decCI_not_ind_pos' {st : Store} {ci : CInfoH} {c : ConstantInfo}
    (h : Store.decCI st ci = some c) (hci : ∀ v k, ci ≠ .indInfo v k) :
    ∀ v k, c ≠ .indInfo v k := by
  intro v k hc
  subst hc
  cases ci with
  | indInfo cv caps => exact hci cv caps rfl
  | _ =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, reduceCtorEq, and_false, exists_false] at h

theorem decCI_not_ctor_pos' {st : Store} {ci : CInfoH} {c : ConstantInfo}
    (h : Store.decCI st ci = some c) (hci : ∀ v a b t, ci ≠ .ctorInfo v a b t) :
    ∀ v a b t, c ≠ .ctorInfo v a b t := by
  intro v a b t hc
  subst hc
  cases ci with
  | ctorInfo cv a' b' t' => exact hci cv a' b' t' rfl
  | _ =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, reduceCtorEq, and_false, exists_false] at h

theorem find_some_rel {s : σ} (hie : IFEnvOK env fe s) {n : Handle}
    {nP : ConLeche.Name} (hn : Store.decodeN (IndCtx.store s) n = some nP) {ci : CInfoH}
    (hf : EnvV.findV (IndCtx.store s) fe n = some ci) :
    ∃ c, Store.decCI (IndCtx.store s) ci = some c ∧ env.find? nP = some c := by
  exact find_some_pos' hie.view hn hf

theorem denoteCI_indInfo_inv {st : Store} {cv : CValH} {caps : IndCapsH}
    {c : ConstantInfo} (h : Store.decCI st (.indInfo cv caps) = some c) :
    ∃ cvP capsP, Store.decCV st cv = some cvP ∧
      Store.decCaps st caps = some capsP ∧ c = .indInfo cvP capsP := by
  simp only [Store.decCI] at h
  cases h1 : Store.decCV st cv with
  | none => rw [h1] at h; exact nomatch h
  | some cvP =>
  cases h2 : Store.decCaps st caps with
  | none => rw [h1, h2] at h; exact nomatch h
  | some capsP =>
  rw [h1, h2] at h
  exact ⟨cvP, capsP, rfl, rfl, (Option.some.inj h).symm⟩

end Find

/-! ## Containers: `nestCtorEntry`, `nestContainer` -/

def dCE (st : Store) (x : CValH × Nat × Nat) : Option (ConstantVal × Nat × Nat) :=
  (Store.decCV st x.1).map (·, x.2)

theorem dCE_ext : DExt dCE := by
  intro st st' hx x y h
  simp only [dCE, Option.map_eq_some_iff] at h ⊢
  obtain ⟨cv, hcv, rfl⟩ := h
  exact ⟨cv, denoteCV_ext_pos' hcv hx, rfl⟩

theorem nestCtorEntry_run_pos' (C : Handle) (CP : ConLeche.Name) (ci : CInfoH)
    (c : ConstantInfo) {s₀ s' : σ} {r : Option (CValH × Nat × Nat)} (hok : StateOK s₀)
    (hC : Store.decodeN (IndCtx.store s₀) C = some CP)
    (hci : Store.decCI (IndCtx.store s₀) ci = some c)
    (hrun : (Ind.nestCtorEntry C ci : AM σ _) s₀ = .ok (r, s')) :
    s' = s₀ ∧ ROp (fun y st x => dCE st x = some y) (ConLeche.nestCtorEntry CP c)
      (IndCtx.store s₀) r := by
  cases ci with
  | ctorInfo cv nPc nF T =>
    obtain ⟨cvP, TP, hcv, -, rfl⟩ := decCI_ctorInfo_inv_pos' hci
    obtain ⟨-, -, hty⟩ := decCV_inv_pos' hcv
    simp only [Ind.nestCtorEntry] at hrun
    obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, hnone, hsome⟩ := stripPis_run_pos' _ hok hty h1
    cases o with
    | none =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      refine ⟨rfl, ?_⟩
      show ConLeche.nestCtorEntry CP (.ctorInfo cvP nPc nF TP) = none
      simp only [ConLeche.nestCtorEntry, hnone rfl]
    | some q =>
      obtain ⟨bs, body⟩ := q
      obtain ⟨xs, x, hsp, hbody⟩ := hsome bs body rfl
      dsimp only at h2
      obtain ⟨hd, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, hhd⟩ := getAppFn_run_pos' _ hok hbody h3
      obtain ⟨t, s₃, h5, h6⟩ := AM.bind_ok h4
      obtain ⟨rfl, rfl⟩ := tagOf_run_pos' hok.wf hhd h5
      cases hg : x.getAppFn with
      | const nm ls =>
        rw [hg] at hhd h6
        obtain ⟨n, us, hv, -, -, hn, -⟩ := decodeE_const_inv hhd
        rw [ite_eq_left (by rfl)] at h6
        obtain ⟨o, s₄, h7, h8⟩ := AM.bind_ok h6
        obtain ⟨rfl, rfl⟩ := viewConst_run_pos' hv h7
        dsimp only at h8
        have hb := beq_handle_eq_pos' hok.wf hn hC
        by_cases hc : (n == C) = true
        · rw [ite_eq_left hc] at h8
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h8
          rw [hb] at hc
          refine ⟨rfl, ⟨(cvP, nPc, nF), ?_, by simp [dCE, hcv]⟩⟩
          simp only [ConLeche.nestCtorEntry, hsp, hg, hc, ite_true]
        · rw [ite_eq_right hc] at h8
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h8
          rw [hb] at hc
          refine ⟨rfl, ?_⟩
          show ConLeche.nestCtorEntry CP (.ctorInfo cvP nPc nF TP) = none
          simp only [ConLeche.nestCtorEntry, hsp, hg, hc]
          rfl
      | _ =>
        rw [hg] at h6
        rw [ite_eq_right (by simp only [exprTag_pos']; decide)] at h6
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
        refine ⟨rfl, ?_⟩
        show ConLeche.nestCtorEntry CP (.ctorInfo cvP nPc nF TP) = none
        simp only [ConLeche.nestCtorEntry, hsp, hg]
  | _ =>
    simp only [Ind.nestCtorEntry] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨rfl, ?_⟩
    show ConLeche.nestCtorEntry CP c = none
    have := decCI_not_ctor_pos' hci (by intro v a b t h; exact nomatch h)
    cases c with
    | ctorInfo v a b t => exact absurd rfl (this v a b t)
    | _ => rfl

theorem nestCtorLookup_run_pos' {env : Env} {fe : EnvV} (C : Handle) (CP : ConLeche.Name)
    (n : Handle) (nP : ConLeche.Name) {s₀ s' : σ} {r : Option (CValH × Nat × Nat)}
    (hok : StateOK s₀) (hie : IFEnvOKS env fe (IndCtx.store s₀))
    (hC : Store.decodeN (IndCtx.store s₀) C = some CP)
    (hn : Store.decodeN (IndCtx.store s₀) n = some nP)
    (hrun : ((do
        match ← fe.find? n with
        | some ci => Ind.nestCtorEntry C ci
        | none => pure none) : AM σ (Option (CValH × Nat × Nat))) s₀ = .ok (r, s')) :
    s' = s₀ ∧ ROp (fun y st x => dCE st x = some y)
      ((env.find? nP).bind (ConLeche.nestCtorEntry CP)) (IndCtx.store s₀) r := by
  obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hs1, rfl⟩ := find?_run_pos' h1
  subst s₁
  cases hf : EnvV.findV (IndCtx.store s₀) fe n with
  | none =>
    rw [hf] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    refine ⟨rfl, ?_⟩
    show _ = none
    rw [find_none_pos' hie hn hf]; rfl
  | some ci =>
    rw [hf] at h2
    obtain ⟨c, hc, he⟩ := find_some_pos' hie hn hf
    rw [he, Option.bind_some]
    exact nestCtorEntry_run_pos' C CP ci c hok hC hc h2

theorem nestCtorEntry_spec (C : Handle) (CP : ConLeche.Name) (ci : CInfoH)
    (c : ConstantInfo) :
    PSpec σ (fun st => Store.decodeN st C = some CP ∧ Store.decCI st ci = some c)
      (Ind.nestCtorEntry C ci)
      (ROp (fun y st x => dCE st x = some y) (ConLeche.nestCtorEntry CP c)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨rfl, h⟩ := nestCtorEntry_run_pos' C CP ci c hok hp.1 hp.2 hrun
  exact ⟨PStep.refl hok, h⟩

theorem nestCtorLookup_spec {env : Env} {fe : EnvV} (C : Handle) (CP : ConLeche.Name)
    (n : Handle) (nP : ConLeche.Name) :
    PSpec σ (fun st => IFEnvOKS env fe st ∧ Store.decodeN st C = some CP ∧
        Store.decodeN st n = some nP)
      ((do
        match ← fe.find? n with
        | some ci => Ind.nestCtorEntry C ci
        | none => pure none) : AM σ (Option (CValH × Nat × Nat)))
      (ROp (fun y st x => dCE st x = some y) ((env.find? nP).bind (ConLeche.nestCtorEntry CP))) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨rfl, h⟩ := nestCtorLookup_run_pos' C CP n nP hok hp.1 hp.2.1 hp.2.2 hrun
  exact ⟨PStep.refl hok, h⟩

theorem nestCtorLoop_ro_pos' {env : Env} {fe : EnvV} (C : Handle) (CP : ConLeche.Name) :
    ∀ (ns : List Handle) (nsP : List ConLeche.Name) (acc : List (CValH × Nat × Nat))
      (s₀ s' : σ) (r : List (CValH × Nat × Nat)), StateOK s₀ →
      IFEnvOKS env fe (IndCtx.store s₀) → Store.decodeN (IndCtx.store s₀) C = some CP →
      denoteNList (IndCtx.store s₀) ns = some nsP →
      List.filterMapM.loop (m := AM σ) (fun n => do
          match ← fe.find? n with
          | some ci => Ind.nestCtorEntry C ci
          | none => pure none) ns acc s₀ = Except.ok (r, s') →
      s' = s₀ ∧ ∃ r', r = acc.reverse ++ r' ∧
        r'.mapM (dCE (IndCtx.store s₀)) = some (nsP.filterMap fun n =>
          (env.find? n).bind (ConLeche.nestCtorEntry CP)) := by
  intro ns
  induction ns with
  | nil =>
    intro nsP acc s₀ s' r hok _ _ hns hrun
    simp only [denoteNList, Option.some.injEq] at hns
    subst hns
    simp only [List.filterMapM.loop] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, [], by simp, rfl⟩
  | cons a as ih =>
    intro nsP acc s₀ s' r hok hie hC hns hrun
    simp only [denoteNList] at hns
    cases ha : Store.decodeN (IndCtx.store s₀) a with
    | none => rw [ha] at hns; simp at hns
    | some aP =>
    cases has : denoteNList (IndCtx.store s₀) as with
    | none => rw [ha, has] at hns; simp at hns
    | some asP =>
    rw [ha, has] at hns
    obtain rfl := (Option.some.inj hns).symm
    simp only [List.filterMapM.loop] at hrun
    obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨hs1, ho⟩ := nestCtorLookup_run_pos' (env := env) C CP a aP hok hie hC ha h1
    subst s₁
    cases o with
    | none =>
      dsimp only at h2
      obtain ⟨rfl, r', rfl, hr'⟩ := ih asP acc s₀ s' r hok hie hC has h2
      refine ⟨rfl, r', rfl, ?_⟩
      simp only [ROp] at ho
      simp only [List.filterMap_cons, ho]
      exact hr'
    | some b =>
      dsimp only at h2
      obtain ⟨rfl, r', rfl, hr'⟩ := ih asP (b :: acc) s₀ s' r hok hie hC has h2
      obtain ⟨y, hy, hb⟩ := ho
      refine ⟨rfl, b :: r', by simp, ?_⟩
      simp only [List.filterMap_cons, hy, List.mapM_cons, Option.bind_eq_bind,
        Option.pure_def, hb, hr', Option.bind_some]

theorem nestCtorLoop_run {env : Env} {fe : EnvV} (C : Handle) (CP : ConLeche.Name) :
    ∀ (ns : List Handle) (nsP : List ConLeche.Name) (acc : List (CValH × Nat × Nat))
      (s₀ s' : σ) (r : List (CValH × Nat × Nat)), StateOK s₀ →
      IFEnvOKS env fe (IndCtx.store s₀) → Store.decodeN (IndCtx.store s₀) C = some CP →
      denoteNList (IndCtx.store s₀) ns = some nsP →
      List.filterMapM.loop (m := AM σ) (fun n => do
          match ← fe.find? n with
          | some ci => Ind.nestCtorEntry C ci
          | none => pure none) ns acc s₀ = Except.ok (r, s') →
      PStep s₀ s' ∧ ∃ r', r = acc.reverse ++ r' ∧
        r'.mapM (dCE (IndCtx.store s')) = some (nsP.filterMap fun n =>
          (env.find? n).bind (ConLeche.nestCtorEntry CP)) := by
  intro ns nsP acc s₀ s' r hok hie hC hns hrun
  obtain ⟨rfl, h⟩ := nestCtorLoop_ro_pos' (env := env) C CP ns nsP acc s₀ s' r hok hie hC hns hrun
  exact ⟨PStep.refl hok, h⟩

abbrev RCont (q : Nat × List (ConstantVal × Nat)) :
    Store → Nat × List (CValH × Nat) → Prop :=
  fun st r => r.1 = q.1 ∧ dCtors st r.2 = some q.2

theorem dCtors_map_dCE {st : Store} :
    ∀ {cs : List (CValH × Nat × Nat)} {csP : List (ConstantVal × Nat × Nat)},
      cs.mapM (dCE st) = some csP →
      dCtors st (cs.map fun c => (c.1, c.2.2)) = some (csP.map fun c => (c.1, c.2.2)) := by
  intro cs
  induction cs with
  | nil => intro csP h; simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
           subst h; rfl
  | cons c cs ih =>
    intro csP h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hc : dCE st c with
    | none => rw [hc] at h; simp at h
    | some y =>
      cases hcs : cs.mapM (dCE st) with
      | none => rw [hc, hcs] at h; simp at h
      | some ys =>
        rw [hc, hcs] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [dCE, Option.map_eq_some_iff] at hc
        obtain ⟨cv, hcv, rfl⟩ := hc
        have := ih hcs
        simp only [dCtors, List.map_cons, List.mapM_cons, Option.bind_eq_bind,
          Option.pure_def] at this ⊢
        rw [this]
        simp [dCtor, hcv]

theorem denoteCaps_inv_pos' {st : Store} {caps : IndCapsH} {capsP : IndCaps}
    (h : Store.decCaps st caps = some capsP) :
    denoteNList st caps.all = some capsP.all ∧
      denoteNList st caps.ctors = some capsP.ctors ∧
      caps.nparams = capsP.nparams ∧ caps.nIdx = capsP.nIdx := by
  simp only [Store.decCaps] at h
  rw [← denoteNList_eq_decNs_pos', ← denoteNList_eq_decNs_pos'] at h
  cases h1 : denoteNList st caps.all with
  | none => rw [h1] at h; exact nomatch h
  | some all =>
  cases h2 : denoteNList st caps.ctors with
  | none => rw [h1, h2] at h; exact nomatch h
  | some ctors =>
  rw [h1, h2] at h
  obtain rfl := (Option.some.inj h).symm
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem nestContainer_run_pos' {env : Env} {fe : EnvV} (ctxP : ConLeche.NestCtx)
    (hfind : ctxP.find? = env.find?) (C : Handle) (CP : ConLeche.Name) {s₀ s' : σ}
    {r : Option (Nat × List (CValH × Nat))} (hok : StateOK s₀)
    (hie : IFEnvOKS env fe (IndCtx.store s₀)) (hC : Store.decodeN (IndCtx.store s₀) C = some CP)
    (hrun : (Ind.nestContainer fe C : AM σ _) s₀ = .ok (r, s')) :
    s' = s₀ ∧ ROp RCont (ConLeche.nestContainer ctxP CP) (IndCtx.store s₀) r := by
  simp only [Ind.nestContainer] at hrun
  simp only [ConLeche.nestContainer, hfind]
  obtain ⟨o, s₁, h1, hrun⟩ := AM.bind_ok hrun
  obtain ⟨hs1, rfl⟩ := find?_run_pos' h1
  subst s₁
  cases hf : EnvV.findV (IndCtx.store s₀) fe C with
  | none =>
    rw [hf] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨rfl, ?_⟩
    show _ = none
    rw [find_none_pos' hie hC hf]
  | some ci =>
    rw [hf] at hrun
    obtain ⟨c, hc, he⟩ := find_some_pos' hie hC hf
    rw [he]
    cases ci with
    | indInfo cv caps =>
      obtain ⟨cvP, capsP, -, hcaps, rfl⟩ := denoteCI_indInfo_inv hc
      obtain ⟨-, hctors, hnp, -⟩ := denoteCaps_inv_pos' hcaps
      dsimp only at hrun
      obtain ⟨cs, s₁, h1, h2⟩ := AM.bind_ok hrun
      obtain ⟨hs1, r', hr, hr'⟩ := nestCtorLoop_ro_pos' (env := env) C CP caps.ctors capsP.ctors []
        s₀ s₁ cs hok hie hC hctors h1
      subst s₁
      simp only [List.reverse_nil, List.nil_append] at hr
      subst hr
      dsimp only
      generalize List.filterMap _ capsP.ctors = csP at hr'
      cases cs with
      | nil =>
        obtain ⟨rfl, hs'⟩ := AM.pure_ok h2
        subst s'
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hr'
        subst hr'
        exact ⟨rfl, _, rfl, hnp, rfl⟩
      | cons c0 rest =>
        obtain ⟨rfl, hs'⟩ := AM.pure_ok h2
        subst s'
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hr'
        cases hc0 : dCE (IndCtx.store s₀) c0 with
        | none => rw [hc0] at hr'; simp at hr'
        | some y =>
          cases hrs : rest.mapM (dCE (IndCtx.store s₀)) with
          | none => rw [hc0, hrs] at hr'; simp at hr'
          | some ys =>
            rw [hc0, hrs] at hr'
            simp only [Option.bind_some, Option.some.injEq] at hr'
            subst hr'
            have hy : c0.2 = y.2 := by
              simp only [dCE, Option.map_eq_some_iff] at hc0
              obtain ⟨_, _, rfl⟩ := hc0; rfl
            refine ⟨rfl, _, rfl, by simp [hy], ?_⟩
            exact dCtors_map_dCE (st := (IndCtx.store s₀)) (cs := c0 :: rest) (csP := y :: ys)
              (by simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, hc0, hrs,
                Option.bind_some])
    | _ =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      refine ⟨rfl, ?_⟩
      show _ = none
      have := decCI_not_ind_pos' hc (by intro v caps h; exact nomatch h)
      cases c with
      | indInfo v k => exact absurd rfl (this v k)
      | _ => rfl

theorem nestContainer_spec {env : Env} {fe : EnvV} (ctxP : ConLeche.NestCtx)
    (hfind : ctxP.find? = env.find?) (C : Handle) (CP : ConLeche.Name) :
    PSpec σ (fun st => IFEnvOKS env fe st ∧ Store.decodeN st C = some CP)
      (Ind.nestContainer fe C) (ROp RCont (ConLeche.nestContainer ctxP CP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨rfl, h⟩ := nestContainer_run_pos' ctxP hfind C CP hok hp.1 hp.2 hrun
  exact ⟨PStep.refl hok, h⟩

theorem denoteCaps_inv {st : Store} {caps : IndCapsH} {capsP : IndCaps}
    (h : Store.decCaps st caps = some capsP) :
    denoteNList st caps.all = some capsP.all ∧
      denoteNList st caps.ctors = some capsP.ctors ∧
      caps.nparams = capsP.nparams ∧ caps.nIdx = capsP.nIdx := by
  simp only [Store.decCaps] at h
  rw [← denoteNList_eq_decNs_pos', ← denoteNList_eq_decNs_pos'] at h
  cases h1 : denoteNList st caps.all with
  | none => rw [h1] at h; exact nomatch h
  | some all =>
  cases h2 : denoteNList st caps.ctors with
  | none => rw [h1, h2] at h; exact nomatch h
  | some ctors =>
  rw [h1, h2] at h
  obtain rfl := (Option.some.inj h).symm
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem denoteNList_append {st : Store} :
    ∀ {xs ys : List Handle} {a b : List ConLeche.Name},
      denoteNList st xs = some a → denoteNList st ys = some b →
      denoteNList st (xs ++ ys) = some (a ++ b) := by
  intro xs
  induction xs with
  | nil =>
    intro ys a b ha hb
    simp only [denoteNList, Option.some.injEq] at ha
    subst ha; simpa using hb
  | cons x xs ih =>
    intro ys a b ha hb
    simp only [denoteNList] at ha
    cases hx : Store.decodeN st x with
    | none => rw [hx] at ha; simp at ha
    | some y =>
      cases hxs : denoteNList st xs with
      | none => rw [hx, hxs] at ha; simp at ha
      | some zs =>
        rw [hx, hxs] at ha
        obtain rfl := (Option.some.inj ha).symm
        simp only [List.cons_append, denoteNList, hx, ih hxs hb]

theorem nestBlockOf_rel {env : Env} {fe : EnvV} {s : σ} (hok : StateOK s)
    (hie : IFEnvOK env fe s) (ctxP : ConLeche.NestCtx) (hfind : ctxP.find? = env.find?)
    {C : Handle} {CP : ConLeche.Name} (hC : Store.decodeN (IndCtx.store s) C = some CP) :
    ∃ r, Ind.nestBlockOf fe C s = .ok (r, s) ∧
      denoteNList (IndCtx.store s) r = some (ConLeche.nestBlockOf ctxP CP) := by
  simp only [ConLeche.nestBlockOf, hfind]
  have hrun : (Ind.nestBlockOf fe C : AM σ (List Handle)) s =
      (match EnvV.findV (IndCtx.store s) fe C with
       | some (.indInfo _ caps) => pure caps.all
       | _ => pure [] : AM σ (List Handle)) s := rfl
  cases hf : EnvV.findV (IndCtx.store s) fe C with
  | none =>
    rw [hf] at hrun
    refine ⟨[], hrun, ?_⟩
    rw [find_none_pos' hie.view hC hf]; rfl
  | some ci =>
    obtain ⟨c, hc, he⟩ := find_some_pos' hie.view hC hf
    rw [he]
    cases ci with
    | indInfo cv caps =>
      rw [hf] at hrun
      refine ⟨caps.all, hrun, ?_⟩
      obtain ⟨cvP, capsP, -, hcaps, rfl⟩ := denoteCI_indInfo_inv hc
      exact (denoteCaps_inv hcaps).1
    | _ =>
      rw [hf] at hrun
      refine ⟨[], hrun, ?_⟩
      have := decCI_not_ind_pos' hc (by intro v caps h; exact nomatch h)
      cases c with
      | indInfo v k => exact absurd rfl (this v k)
      | _ => rfl

def matesGo (C : ConLeche.Name) : List ConLeche.Name → List ConLeche.Name → List ConLeche.Name
  | [], out => out
  | n :: ns, out =>
    if n == C || out.contains n then matesGo C ns out else matesGo C ns (out ++ [n])

theorem matesGo_eq (C : ConLeche.Name) :
    ∀ (l acc out : List ConLeche.Name), out = acc.reverse.filter (· != C) →
      matesGo C l out = (List.eraseDupsBy.loop (fun a b => a == b) l acc).filter (· != C) := by
  intro l
  induction l with
  | nil =>
    intro acc out h
    simp only [matesGo, List.eraseDupsBy.loop]
    exact h
  | cons a l ih =>
    intro acc out h
    simp only [matesGo, List.eraseDupsBy.loop]
    by_cases ha : a = C
    · subst ha
      simp only [beq_self_eq_true, Bool.true_or, ite_true]
      split
      · exact ih acc out h
      · refine ih (a :: acc) out ?_
        simp [h]
    · have hne : (a == C) = false := by simpa using ha
      simp only [hne, Bool.false_or]
      by_cases hin : out.contains a = true
      · rw [ite_eq_left hin]
        have hacc : acc.any (fun b => a == b) = true := by
          rw [h] at hin
          simp only [List.contains_iff_mem, List.mem_filter, List.mem_reverse] at hin
          simp only [List.any_eq_true, beq_iff_eq]
          exact ⟨a, hin.1, rfl⟩
        simp only [hacc]
        exact ih acc out h
      · rw [ite_eq_right hin]
        have hacc : ¬ acc.any (fun b => a == b) = true := by
          intro hc
          apply hin
          rw [h]
          simp only [List.any_eq_true, beq_iff_eq] at hc
          obtain ⟨b, hb, rfl⟩ := hc
          simp only [List.contains_iff_mem, List.mem_filter, List.mem_reverse, bne_iff_ne,
            ne_eq]
          exact ⟨hb, ha⟩
        simp only [Bool.not_eq_true] at hacc
        simp only [hacc]
        refine ih (a :: acc) (out ++ [a]) ?_
        simp [h, ha]

theorem nestFrameMatesGo_rel {st : Store} (hwf : Store.WF st) {C : Handle}
    {CP : ConLeche.Name} (hC : Store.decodeN st C = some CP) :
    ∀ (l out : List Handle) (lP outP : List ConLeche.Name),
      denoteNList st l = some lP → denoteNList st out = some outP →
      denoteNList st (Ind.nestFrameMates.go C l out) = some (matesGo CP lP outP) := by
  intro l
  induction l with
  | nil =>
    intro out lP outP hl ho
    simp only [denoteNList, Option.some.injEq] at hl
    subst hl
    simpa [Ind.nestFrameMates.go, matesGo] using ho
  | cons a l ih =>
    intro out lP outP hl ho
    simp only [denoteNList] at hl
    cases ha : Store.decodeN st a with
    | none => rw [ha] at hl; simp at hl
    | some aP =>
    cases hls : denoteNList st l with
    | none => rw [ha, hls] at hl; simp at hl
    | some lsP =>
    rw [ha, hls] at hl
    obtain rfl := (Option.some.inj hl).symm
    simp only [Ind.nestFrameMates.go, matesGo, beq_handle_eq_pos' hwf ha hC,
      contains_handle_eq_pos' hwf ha ho]
    split
    · exact ih out lsP outP hls ho
    · exact ih (out ++ [a]) lsP (outP ++ [aP]) hls
        (denoteNList_append ho (by simp [denoteNList, ha]))

theorem nestFrameMates_rel {env : Env} {fe : EnvV} {s : σ} (hok : StateOK s)
    (hie : IFEnvOK env fe s) (ctxP : ConLeche.NestCtx) (hfind : ctxP.find? = env.find?)
    {C : Handle} {CP : ConLeche.Name} (hC : Store.decodeN (IndCtx.store s) C = some CP) :
    ∃ r, Ind.nestFrameMates fe C s = .ok (r, s) ∧
      denoteNList (IndCtx.store s) r = some (ConLeche.nestFrameMates ctxP CP) := by
  obtain ⟨b, hb, hbd⟩ := nestBlockOf_rel hok hie ctxP hfind hC
  refine ⟨Ind.nestFrameMates.go C b [], ?_, ?_⟩
  · show ((Ind.nestBlockOf fe C : AM σ (List Handle)) >>= fun b =>
      pure (Ind.nestFrameMates.go C b [])) s = _
    rw [AM.bind_apply, hb]; rfl
  · simp only [ConLeche.nestFrameMates]
    rw [nestFrameMatesGo_rel hok.wf hC _ _ _ [] hbd rfl, matesGo_eq CP _ [] [] rfl]
    rfl

theorem nestGroupCtors_spec {env : Env} {fe : EnvV} (ctxP : ConLeche.NestCtx)
    (hfind : ctxP.find? = env.find?) (hcok : NestCtxOk ctxP) (nPc : Nat) :
    ∀ (cs : List Handle) (csP : List ConLeche.Name) (out : List (CValH × Nat))
      (outP : List (ConstantVal × Nat)),
    PSpec σ (fun st => IFEnvOKS env fe st ∧ denoteNList st cs = some csP ∧
        dCtors st out = some outP)
      (Ind.nestGroupCtors fe nPc cs out)
      (fun st r => ∃ v, dCtors st r = some (outP ++ v) ∧
        FOk (ConLeche.nestGroupCtors (m := CheckM) ctxP nPc csP) v ∧
        ∀ x ∈ v, x.1.type.hasFvar = false) := by
  intro cs
  induction cs with
  | nil =>
    intro csP out outP s₀ s' r hok hp hrun
    obtain ⟨-, hcs, hout⟩ := hp
    simp only [denoteNList, Option.some.injEq] at hcs
    subst hcs
    simp only [Ind.nestGroupCtors] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, [], by simpa using hout, FOk.pure _, fun _ h => nomatch h⟩
  | cons c cs ih =>
    intro csP out outP s₀ s' r hok hp hrun
    obtain ⟨hie, hcs, hout⟩ := hp
    simp only [denoteNList] at hcs
    cases hc : Store.decodeN (IndCtx.store s₀) c with
    | none => rw [hc] at hcs; simp at hcs
    | some cP =>
    cases hcs' : denoteNList (IndCtx.store s₀) cs with
    | none => rw [hc, hcs'] at hcs; simp at hcs
    | some csP' =>
    rw [hc, hcs'] at hcs
    obtain rfl := (Option.some.inj hcs).symm
    simp only [Ind.nestGroupCtors] at hrun
    obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨hs1, ho⟩ := nestContainer_run_pos' ctxP hfind c cP hok hie hc h1
    subst s₁
    cases o with
    | none => exact absurd h2 (fun hc => AM.fail_ok hc)
    | some q =>
      obtain ⟨nPc2, ctors⟩ := q
      obtain ⟨qP, hqP, hq1, hq2⟩ := ho
      dsimp only at h2 hq1 hq2
      have hlen := ConLeche.option_mapM_length hq2
      by_cases hg : (!(nPc2 == nPc || ctors.length == 0)) = true
      · rw [ite_eq_left hg] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
      · rw [ite_eq_right hg] at h2
        obtain ⟨p2, v, hv, hF, hvc⟩ := ih csP' (out ++ ctors) (outP ++ qP.2) s₀ s' r hok
          ⟨hie, hcs', mapM_option_append hout hq2⟩ h2
        refine ⟨p2, qP.2 ++ v, by simpa using hv, ?_, fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact Cached.nestContainer_closed hcok hqP x hx
          · exact hvc x hx⟩
        have hg' : (qP.1 == nPc || qP.2.isEmpty) = true := by
          simp only [Bool.not_eq_true'] at hg
          rw [← hq1]
          cases h : (nPc2 == nPc) with
          | true => rfl
          | false =>
            rw [h, Bool.false_or] at hg
            simp only [Bool.false_or]
            rw [List.isEmpty_iff_length_eq_zero, hlen]
            simpa using hg
        simp only [ConLeche.nestGroupCtors, hqP]
        refine FOk.bind FOk.unwrapOr ?_
        exact FOk.ite_pos hg' (FOk.bind hF (FOk.pure _))

/-! ## The instantiation's former: `nestInstType`, `nestGrowGroup` -/

theorem viewLsLen_run {s s' : σ} {h : Handle} {r : Option Nat}
    (hrun : viewLsLen h s = .ok (r, s')) : s' = s ∧ r = (IndCtx.store s).lsLen? h := by
  have he := Except.ok.inj hrun
  exact ⟨(congrArg Prod.snd he).symm, (congrArg Prod.fst he).symm⟩

section CoreRuns

theorem PStep.of_grows_pos' {s : σ} {st' : Store} (hwf' : st'.WF)
    (hg : Kept.Grows (IndCtx.store s) st') : PStep s (IndCtx.setStore s st') := by
  have e := (hI (σ := σ)).store_set s st'
  refine ⟨⟨?_⟩, ?_, fun P env V hk => (hI (σ := σ)).grow hk hg hwf'⟩
  · rw [e]; exact hwf'
  · rw [e]; exact hg.ext

theorem runStoreW_run_pos' {α : Type} {f : Store → Option (α × Store)} {s s' : σ} {a : α}
    (hrun : (runStoreW f : AM σ α) s = .ok (a, s')) :
    ∃ st', f (IndCtx.store s) = some (a, st') ∧ s' = IndCtx.setStore s st' := by
  unfold runStoreW at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_run_pos' h1
  cases hf : f (IndCtx.store s₁) with
  | none => rw [hf] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨a', st'⟩ := p
    rw [hf] at h2
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
    have e3 := AM.modify_ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨st', rfl, e3⟩

theorem instantiate1Fast_run_pos' {fuel : Nat} {s s' : σ} {e v r : Handle} {E V : Expr} {d : Nat}
    (hok : StateOK s) (he : Store.decodeE (IndCtx.store s) e = some E)
    (hv : Store.decodeE (IndCtx.store s) v = some V)
    (hrun : (instantiate1Fast fuel e v d : AM σ Handle) s = .ok (r, s')) :
    PStep s s' ∧ Store.decodeE (IndCtx.store s') r = some (E.instantiate1 V d) := by
  unfold instantiate1Fast at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run_pos' hrun
  obtain ⟨hwf', hg, hr⟩ := inst1W_spec hok.wf he hv hf
  refine ⟨PStep.of_grows_pos' hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hr

theorem abstract1Fast_run_pos' {fuel : Nat} {s s' : σ} {e r : Handle} {E : Expr} {d k : Nat}
    (hok : StateOK s) (he : Store.decodeE (IndCtx.store s) e = some E)
    (hrun : (abstract1Fast fuel e d k : AM σ Handle) s = .ok (r, s')) :
    PStep s s' ∧ Store.decodeE (IndCtx.store s') r = some (E.abstract1 d k) := by
  unfold abstract1Fast at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run_pos' hrun
  obtain ⟨hwf', hg, hr⟩ := abs1W_spec hok.wf he hf
  refine ⟨PStep.of_grows_pos' hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hr

/-- con-ron `internName`, as a run. -/
theorem internName_run_pos' : ∀ (n : ConLeche.Name) {s s' : σ} {h : Handle}, StateOK s →
    (internName n : AM σ Handle) s = .ok (h, s') →
    PStep s s' ∧ (IndCtx.store s').decodeN h = some n
  | .anonymous, s, s', h, hok, hrun => by
    unfold internName at hrun
    obtain ⟨p, hi⟩ := intern_run_pos' (v := .n .anonymous) hok trivial hrun
    exact ⟨p, (mkNAnon_spec hok.wf hi).2.2⟩
  | .str pre x, s, s', h, hok, hrun => by
    unfold internName at hrun
    obtain ⟨ph, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hp⟩ := internName_run_pos' pre hok k1
    obtain ⟨sh, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hi2⟩ := intern_run_pos' (v := .s x) p1.ok trivial k2
    have hs := (internS_spec p1.ok.wf hi2).2.2
    have hp2 := decodeN_ext p2.ext hp
    obtain ⟨p3, hi3⟩ := intern_run_pos' (v := .n (.str ph sh)) p2.ok
      (by simp only [Store.KidsOK, hp2, hs, Option.isSome_some, and_self]) z2
    exact ⟨p1.trans (p2.trans p3), (mkNStr_spec p2.ok.wf hp2 hs hi3).2.2⟩
  | .num pre k, s, s', h, hok, hrun => by
    unfold internName at hrun
    obtain ⟨ph, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hp⟩ := internName_run_pos' pre hok k1
    obtain ⟨p3, hi3⟩ := intern_run_pos' (v := .n (.num ph k)) p1.ok
      (by simp only [Store.KidsOK, hp, Option.isSome_some]) z1
    exact ⟨p1.trans p3, (mkNNum_spec p1.ok.wf hp hi3).2.2⟩

/-- Shim's `internLevel`, as a run. -/
theorem internLevel_run_pos' : ∀ (u : Level) {s s' : σ} {h : Handle}, StateOK s →
    (internLevel u : AM σ Handle) s = .ok (h, s') →
    PStep s s' ∧ (IndCtx.store s').decodeL h = some u
  | .zero, s, s', h, hok, hrun => by
    unfold internLevel at hrun
    obtain ⟨p, hi⟩ := intern_run_pos' (v := .l .zero) hok trivial hrun
    exact ⟨p, (mkLZero_spec hok.wf hi).2.2⟩
  | .succ u, s, s', h, hok, hrun => by
    unfold internLevel at hrun
    obtain ⟨a, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, ha⟩ := internLevel_run_pos' u hok k1
    obtain ⟨p2, hi⟩ := intern_run_pos' (v := .l (.succ a)) p1.ok
      (by simp only [Store.KidsOK, ha, Option.isSome_some]) z1
    exact ⟨p1.trans p2, (mkLSucc_spec p1.ok.wf ha hi).2.2⟩
  | .max u v, s, s', h, hok, hrun => by
    unfold internLevel at hrun
    obtain ⟨a, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, ha⟩ := internLevel_run_pos' u hok k1
    obtain ⟨b, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hb⟩ := internLevel_run_pos' v p1.ok k2
    have ha2 := decodeL_ext p2.ext ha
    obtain ⟨p3, hi⟩ := intern_run_pos' (v := .l (.max a b)) p2.ok
      (by simp only [Store.KidsOK, ha2, hb, Option.isSome_some, and_self]) z2
    exact ⟨p1.trans (p2.trans p3), (mkLMax_spec p2.ok.wf ha2 hb hi).2.2⟩
  | .imax u v, s, s', h, hok, hrun => by
    unfold internLevel at hrun
    obtain ⟨a, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, ha⟩ := internLevel_run_pos' u hok k1
    obtain ⟨b, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hb⟩ := internLevel_run_pos' v p1.ok k2
    have ha2 := decodeL_ext p2.ext ha
    obtain ⟨p3, hi⟩ := intern_run_pos' (v := .l (.imax a b)) p2.ok
      (by simp only [Store.KidsOK, ha2, hb, Option.isSome_some, and_self]) z2
    exact ⟨p1.trans (p2.trans p3), (mkLIMax_spec p2.ok.wf ha2 hb hi).2.2⟩
  | .param n, s, s', h, hok, hrun => by
    unfold internLevel at hrun
    obtain ⟨a, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, ha⟩ := internName_run_pos' n hok k1
    obtain ⟨p2, hi⟩ := intern_run_pos' (v := .l (.param a)) p1.ok
      (by simp only [Store.KidsOK, ha, Option.isSome_some]) z1
    exact ⟨p1.trans p2, (mkLParam_spec p1.ok.wf ha hi).2.2⟩

theorem internLevelList_run_pos' : ∀ (us : List Level) {s s' : σ} {hs : List Handle}, StateOK s →
    (us.mapM internLevel : AM σ (List Handle)) s = .ok (hs, s') →
    PStep s s' ∧ (IndCtx.store s').decodeLList hs = some us
  | [], s, s', hs, hok, hrun => by
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | u :: us, s, s', hs, hok, hrun => by
    simp only [List.mapM_cons] at hrun
    obtain ⟨a, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, ha⟩ := internLevel_run_pos' u hok k1
    obtain ⟨as, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, has⟩ := internLevelList_run_pos' us p1.ok k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1.trans p2, ?_⟩
    simp only [Store.decodeLList, decodeL_ext p2.ext ha, has, opt2]

/-- Shim's `internLevels`, as a run. -/
theorem internLevels_run_pos' {us : List Level} {s s' : σ} {h : Handle} (hok : StateOK s)
    (hrun : (internLevels us : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeLs h = some us := by
  unfold internLevels at hrun
  obtain ⟨hs, s₁, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hd⟩ := internLevelList_run_pos' us hok k1
  have hk : (IndCtx.store s₁).KidsOK (.ls hs) := by
    have h0 := decodeLList_isSome (IndCtx.store s₁) hs
    rw [hd] at h0
    exact List.all_eq_true.mp h0.symm
  obtain ⟨p2, hi⟩ := intern_run_pos' (v := .ls hs) p1.ok hk z1
  exact ⟨p1.trans p2, (internLs_spec p1.ok.wf hd hi).2.2⟩

/-! ### The read-backs, as runs: read-only -/

theorem readNameM_run_pos' {s s' : σ} {h : Handle} {n : ConLeche.Name}
    (hrun : (readNameM h : AM σ ConLeche.Name) s = .ok (n, s')) :
    s' = s ∧ (IndCtx.store s).decodeN h = some n := by
  unfold readNameM at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_pos' h1
  subst s₁
  cases hd : (IndCtx.store s).decodeN h with
  | none => rw [hd] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some v => rw [hd] at h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, rfl⟩

theorem readLevelsM_run_pos' {s s' : σ} {h : Handle} {us : List Level}
    (hrun : (readLevelsM h : AM σ (List Level)) s = .ok (us, s')) :
    s' = s ∧ (IndCtx.store s).decodeLs h = some us := by
  unfold readLevelsM at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_pos' h1
  subst s₁
  cases hd : (IndCtx.store s).decodeLs h with
  | none => rw [hd] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some v => rw [hd] at h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, rfl⟩

theorem readExprM_run_pos' {s s' : σ} {h : Handle} {e : Expr}
    (hrun : (readExprM h : AM σ Expr) s = .ok (e, s')) :
    s' = s ∧ (IndCtx.store s).decodeE h = some e := by
  unfold readExprM at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_pos' h1
  subst s₁
  cases hd : (IndCtx.store s).decodeE h with
  | none => rw [hd] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some v => rw [hd] at h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, rfl⟩

theorem readNamesM_run_pos' : ∀ (ks : List Handle) {s s' : σ} {r : List ConLeche.Name},
    (ks.mapM readNameM : AM σ (List ConLeche.Name)) s = .ok (r, s') →
    s' = s ∧ denoteNList (IndCtx.store s) ks = some r
  | [], s, s', r, hrun => by
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩
  | k :: ks, s, s', r, hrun => by
    simp only [List.mapM_cons] at hrun
    obtain ⟨a, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨hs1, ha⟩ := readNameM_run_pos' k1
    subst s₁
    obtain ⟨as, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨hs2, has⟩ := readNamesM_run_pos' ks k2
    subst s₂
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    exact ⟨rfl, by simp only [denoteNList, ha, has]⟩

/-- con-ron `instLPFast_cstep` (at the pure grade): the model's `instLPFast` reads the names, the
levels and the term back and interns con-leche's `instantiateLevelParams`. -/
theorem instLPFast_run_pos' {fuel : Nat} {ks : List Handle} {us e : Handle} {s s' : σ}
    {r : Handle} {ksP : List ConLeche.Name} {usP : List Level} {eP : Expr} (hok : StateOK s)
    (hks : denoteNList (IndCtx.store s) ks = some ksP)
    (hus : (IndCtx.store s).decodeLs us = some usP) (he : (IndCtx.store s).decodeE e = some eP)
    (hrun : (instLPFast fuel ks us e : AM σ Handle) s = .ok (r, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE r = some (eP.instantiateLevelParams ksP usP) := by
  exact instLPFast_run_nt hok hks hus he hrun

theorem instLPFast_cstep_pos' {P env : Env} {fe : EnvV} {fuel : Nat} {ks : List Handle}
    {us e : Handle} {s s' : σ} {r : Handle} {ksP : List ConLeche.Name} {usP : List Level}
    {eP : Expr} (hok : CheckOK P env fe s)
    (hks : denoteNList (IndCtx.store s) ks = some ksP)
    (hus : (IndCtx.store s).decodeLs us = some usP) (he : (IndCtx.store s).decodeE e = some eP)
    (hrun : (instLPFast fuel ks us e : AM σ Handle) s = .ok (r, s')) :
    CoreStep P env fe s s' ∧
      (IndCtx.store s').decodeE r = some (eP.instantiateLevelParams ksP usP) := by
  obtain ⟨p, h⟩ := instLPFast_run_pos' hok.state hks hus he hrun
  exact ⟨p.toCore hok, h⟩

theorem CheckOK.of_kok_pos' {P env : Env} {fe : EnvV} {s s' : σ} (hok : CheckOK P env fe s)
    (hk : KOK P env fe s') (hx : (IndCtx.store s).Ext (IndCtx.store s')) :
    CoreStep P env fe s s' :=
  ⟨⟨⟨(hI (σ := σ)).wf hk⟩, hk, hok.ext⟩, hx⟩

theorem whnf_crun_pos' {P env : Env} {fe : EnvV} (henv : EnvWF env) {s s' : σ} {d : Nat}
    {mode : CheckMode} {fuel : Nat} {h r : Handle} {e : Expr} (hok : CheckOK P env fe s)
    (hd : (IndCtx.store s).decodeE h = some e) (hws : Expr.WScoped d e)
    (hrun : (Ind.whnf mode fe fuel d h : AM σ Handle) s = .ok (r, s')) :
    CoreStep P env fe s s' ∧ ∃ v, (IndCtx.store s').decodeE r = some v ∧ Expr.WScoped d v ∧
      FOk ((pureOps .verified).whnf env d e) v := by
  obtain ⟨hk, hx, v, hv, hwv, hF⟩ := (hI (σ := σ)).whnf henv hok.kok hd hws hrun
  exact ⟨hok.of_kok_pos' hk hx, v, hv, hwv, hF⟩

theorem infer_crun_pos' {P env : Env} {fe : EnvV} (henv : EnvWF env) {s s' : σ} {d : Nat}
    {mode : CheckMode} {fuel : Nat} {h r : Handle} {e : Expr} (hok : CheckOK P env fe s)
    (hd : (IndCtx.store s).decodeE h = some e) (hws : Expr.WScoped d e)
    (hrun : (Ind.inferTypeCore mode fe fuel d h : AM σ Handle) s = .ok (r, s')) :
    CoreStep P env fe s s' ∧ ∃ v, (IndCtx.store s').decodeE r = some v ∧ Expr.WScoped d v ∧
      FOk ((pureOps .verified).inferType env d e) v := by
  obtain ⟨hk, hx, v, hv, hwv, hF⟩ := (hI (σ := σ)).infer henv hok.kok hd hws hrun
  exact ⟨hok.of_kok_pos' hk hx, v, hv, hwv, hF⟩

theorem ensureSort_crun_pos' {P env : Env} {fe : EnvV} (henv : EnvWF env) {s s' : σ} {d : Nat}
    {mode : CheckMode} {fuel : Nat} {h r : Handle} {e : Expr} (hok : CheckOK P env fe s)
    (hd : (IndCtx.store s).decodeE h = some e) (hws : Expr.WScoped d e)
    (hrun : (Ind.ensureSortCore mode fe fuel d h : AM σ Handle) s = .ok (r, s')) :
    CoreStep P env fe s s' ∧ ∃ u, (IndCtx.store s').decodeL r = some u ∧
      FOk ((pureOps .verified).ensureSort env d e) u := by
  obtain ⟨hk, hx, u, hu, hF⟩ := (hI (σ := σ)).ensureSort henv hok.kok hd hws hrun
  exact ⟨hok.of_kok_pos' hk hx, u, hu, hF⟩

theorem defeq_crun_pos' {P env : Env} {fe : EnvV} (henv : EnvWF env) {s s' : σ} {d : Nat}
    {mode : CheckMode} {fuel : Nat} {a b : Handle} {ea eb : Expr} {x : Bool}
    (hok : CheckOK P env fe s)
    (ha : (IndCtx.store s).decodeE a = some ea) (hb : (IndCtx.store s).decodeE b = some eb)
    (hwa : Expr.WScoped d ea) (hwb : Expr.WScoped d eb)
    (hrun : (Ind.isDefEqCore mode fe fuel d a b : AM σ Bool) s = .ok (x, s')) :
    CoreStep P env fe s s' ∧ FOk ((pureOps .verified).isDefEq env d ea eb) x := by
  obtain ⟨hk, hx, hF⟩ := (hI (σ := σ)).defeq henv hok.kok ha hb hwa hwb hrun
  exact ⟨hok.of_kok_pos' hk hx, hF⟩

theorem lvlEq?_crun_pos' {P env : Env} {fe : EnvV} {s s' : σ} {u v : Handle} {lu lv : Level}
    {r : Option Bool} (hok : CheckOK P env fe s)
    (hu : (IndCtx.store s).decodeL u = some lu) (hv : (IndCtx.store s).decodeL v = some lv)
    (hrun : (Ind.lvlEq? u v : AM σ (Option Bool)) s = .ok (r, s')) :
    CoreStep P env fe s s' ∧ r = some (Level.isEquiv lu lv) := by
  obtain ⟨hk, hx, hr⟩ := (hI (σ := σ)).isEquivL hok.kok hu hv hrun
  exact ⟨hok.of_kok_pos' hk hx, hr⟩

/-! ### `piResult`, `formerResSort`, `formerDefHeaded` (con-ron `Core.formerDefHeaded_spec`) -/

theorem piResult_run_pos' : ∀ (fuel : Nat) {s s' : σ} {h r : Handle} {e : Expr}, StateOK s →
    (IndCtx.store s).decodeE h = some e → (Ind.piResult fuel h : AM σ Handle) s = .ok (r, s') →
    s' = s ∧ (IndCtx.store s).decodeE r = some e.piResult := by
  intro fuel
  induction fuel with
  | zero => intro s s' h r e _ _ hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro s s' h r e hok hd hrun
    rw [Ind.piResult] at hrun
    obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_run_pos' hok.wf hd h1
    cases e with
    | forallE et eb =>
      obtain ⟨ty, b, hv, -, -, -, hb⟩ := decodeE_forallE_inv hd
      rw [ite_eq_left (by rfl)] at h2
      obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, rfl⟩ := viewBind_run_pos' hv h3
      rw [Expr.piResult]
      exact ih hok hb h4
    | _ =>
      rw [ite_eq_right (by simp only [exprTag_pos']; decide)] at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨rfl, hd⟩

theorem formerResSortSh_run_pos' {s s' : σ} {h : Handle} {e : Expr}
    {r : Option Handle} (hok : StateOK s) (hd : (IndCtx.store s).decodeE h = some e)
    (hrun : (Ind.formerResSortSh h : AM σ (Option Handle)) s = .ok (r, s')) :
    s' = s ∧ (r.isSome = (ConLeche.formerResSort e).isSome) ∧
      ∀ u, r = some u → ∃ l, ConLeche.formerResSort e = some l ∧
        (IndCtx.store s).decodeL u = some l := by
  unfold Ind.formerResSortSh at hrun
  obtain ⟨pr, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hpr⟩ := piResult_run_pos' _ hok hd h1
  subst s₁
  obtain ⟨t, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨hs2, rfl⟩ := tagOf_run_pos' hok.wf hpr h3
  subst s₂
  unfold ConLeche.formerResSort
  cases hp : e.piResult with
  | sort l =>
    rw [hp] at hpr h4
    obtain ⟨uh, hv, -, hl⟩ := decodeE_sort_inv hpr
    rw [ite_eq_left (by rfl)] at h4
    obtain ⟨o, s₃, h5, h6⟩ := AM.bind_ok h4
    have hvs : (Ind.viewSort pr : AM σ (Option Handle)) s = .ok (some uh, s) := by
      unfold Ind.viewSort
      show (match (IndCtx.store s).viewE? pr with
        | some (.sort u) => pure (some u) | _ => pure none : AM σ (Option Handle)) s = _
      rw [hv]; rfl
    rw [hvs] at h5
    have he5 := Except.ok.inj h5
    obtain ⟨rfl, rfl⟩ : some uh = o ∧ s = s₃ :=
      ⟨congrArg Prod.fst he5, congrArg Prod.snd he5⟩
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
    exact ⟨rfl, rfl, fun u hu => ⟨l, rfl, by cases hu; exact hl⟩⟩
  | _ =>
    rw [hp] at h4
    rw [ite_eq_right (by simp only [exprTag_pos']; decide)] at h4
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨rfl, rfl, fun u hu => nomatch hu⟩

theorem formerDefHeaded_run_pos' {s s' : σ} {cv : CValH} {cvP : ConstantVal} {r : Bool}
    (hok : StateOK s) (hcv : Store.decCV (IndCtx.store s) cv = some cvP)
    (hrun : (Ind.formerDefHeaded cv : AM σ Bool) s = .ok (r, s')) :
    s' = s ∧ r = ConLeche.formerDefHeaded cvP := by
  obtain ⟨-, -, hty⟩ := decCV_inv_pos' hcv
  unfold Ind.formerDefHeaded at hrun
  obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hsome, -⟩ := formerResSortSh_run_pos' hok hty h1
  subst s₁
  unfold ConLeche.formerDefHeaded
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    refine ⟨rfl, ?_⟩
    cases hf : ConLeche.formerResSort cvP.type with
    | none => rfl
    | some l => rw [hf] at hsome; exact absurd hsome (by simp)
  | some u =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    refine ⟨rfl, ?_⟩
    cases hf : ConLeche.formerResSort cvP.type with
    | none => rw [hf] at hsome; exact absurd hsome (by simp)
    | some l => rfl

/-! ### `List.allM`/`List.anyM` of a pure-grade test -/

theorem allM_E_pstep_pos' {f : Handle → AM σ Bool} {F : Expr → Bool} (Q : Store → Prop)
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
    simp only [List.allM] at hrun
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
        simp only [List.allM] at hrun
        obtain ⟨c, s1, k1, z1⟩ := AM.bind_ok hrun
        obtain ⟨p1, hc⟩ := hf e eP s₀ s1 c hok hq he k1
        cases c with
        | false =>
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
          refine ⟨p1, ?_⟩
          simp only [List.all_cons, ← hc, Bool.false_and]
        | true =>
          obtain ⟨p2, hb⟩ := ih esP s1 s' b p1.ok (hQx p1.ext hq)
            (denoteEList_ext_pos' p1.ext _ _ hes) z1
          refine ⟨p1.trans p2, ?_⟩
          simp only [List.all_cons, ← hc, Bool.true_and, hb]

theorem anyM_E_pstep_pos' {f : Handle → AM σ Bool} {F : Expr → Bool} (Q : Store → Prop)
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
    simp only [List.anyM] at hrun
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
        simp only [List.anyM] at hrun
        obtain ⟨c, s1, k1, z1⟩ := AM.bind_ok hrun
        obtain ⟨p1, hc⟩ := hf e eP s₀ s1 c hok hq he k1
        cases c with
        | true =>
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
          refine ⟨p1, ?_⟩
          simp only [List.any_cons, ← hc, Bool.true_or]
        | false =>
          obtain ⟨p2, hb⟩ := ih esP s1 s' b p1.ok (hQx p1.ext hq)
            (denoteEList_ext_pos' p1.ext _ _ hes) z1
          refine ⟨p1.trans p2, ?_⟩
          simp only [List.any_cons, ← hc, Bool.false_or, hb]

/-- the memo of a model range walk: every recorded value is `g` of its decode. -/
@[expose] def RMemoOK_pos' (g : Expr → Nat) (memo : Std.HashMap Handle Nat) (st : Store) : Prop :=
  ∀ (k : Handle) (r : Nat), memo[k]? = some r → ∃ e, st.decodeE k = some e ∧ r = g e

theorem RMemoOK_pos'.empty {g : Expr → Nat} {st : Store} : RMemoOK_pos' g ∅ st := by
  intro k r h; simp at h

theorem RMemoOK_pos'.insert {g : Expr → Nat} {memo : Std.HashMap Handle Nat} {st : Store}
    (hm : RMemoOK_pos' g memo st) {h : Handle} {e : Expr} {r : Nat} (hd : st.decodeE h = some e)
    (heq : r = g e) : RMemoOK_pos' g (memo.insert h r) st := by
  intro k r' hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq
    cases hk
    rw [← eq_of_beq hbeq]
    exact ⟨e, hd, heq⟩
  · exact hm k r' hk

theorem fvarRangeGoSh_run_pos' : ∀ (fuel : Nat) (memo : Std.HashMap Handle Nat) {s s' : σ}
    {h : Handle} {e : Expr} {r : Nat × Std.HashMap Handle Nat}, StateOK s →
    (IndCtx.store s).decodeE h = some e → RMemoOK_pos' Expr.fvarRange memo (IndCtx.store s) →
    Ind.fvarRangeGoSh memo fuel h s = .ok (r, s') →
    s' = s ∧ r.1 = e.fvarRange ∧ RMemoOK_pos' Expr.fvarRange r.2 (IndCtx.store s) := by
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
      obtain ⟨hs1, hw⟩ := view_run_pos' hv
      subst s₁
      have fin : ∀ {s₂ : σ} {q : Nat × Std.HashMap Handle Nat}, s₂ = s → q.1 = e.fvarRange →
          RMemoOK_pos' Expr.fvarRange q.2 (IndCtx.store s) →
          (pure (q.1, q.2.insert h q.1) : AM σ (Nat × Std.HashMap Handle Nat)) s₂
            = .ok (r, s') →
          s' = s ∧ r.1 = e.fvarRange ∧ RMemoOK_pos' Expr.fvarRange r.2 (IndCtx.store s) := by
        intro s₂ q hs hq hmq hz
        obtain ⟨hr, hs'⟩ := AM.pure_ok hz
        subst hr
        exact ⟨hs'.trans hs, hq, hmq.insert hd hq⟩
      have leaf : ∀ {b : Nat}, b = e.fvarRange →
          ((pure (b, memo) : AM σ (Nat × Std.HashMap Handle Nat)) >>=
            fun p => pure (p.1, p.2.insert h p.1)) s = .ok (r, s') →
          s' = s ∧ r.1 = e.fvarRange ∧ RMemoOK_pos' Expr.fvarRange r.2 (IndCtx.store s) := by
        intro b hb hz
        obtain ⟨q, s₂, k1, k2⟩ := AM.bind_ok hz
        obtain ⟨hq, hs2⟩ := AM.pure_ok k1
        subst hq
        exact fin hs2 hb hm k2
      cases v with
      | bvar j =>
        obtain rfl := denote_bvar_inv_pos' hok.wf hw hd
        exact leaf rfl h2
      | fvar k ty =>
        obtain ⟨t, rfl, -⟩ := denote_fvar_inv_pos' hok.wf hw hd
        exact leaf rfl h2
      | sort u =>
        obtain ⟨l, rfl, -⟩ := denote_sort_inv_pos' hok.wf hw hd
        exact leaf rfl h2
      | const n us =>
        obtain ⟨nn, lus, rfl, -, -⟩ := denote_const_inv_pos' hok.wf hw hd
        exact leaf rfl h2
      | natLit n =>
        obtain rfl := denote_natLit_inv_pos' hok.wf hw hd
        exact leaf rfl h2
      | strLit x =>
        obtain ⟨l, rfl, -⟩ := denote_strLit_inv_pos' hok.wf hw hd
        exact leaf rfl h2
      | app f a =>
        obtain ⟨ef, ea, rfl, hf, ha⟩ := denote_app_inv_pos' hok.wf hw hd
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
        obtain ⟨et, eb, rfl, ht, hb⟩ := denote_lam_inv_pos' hok.wf hw hd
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
        obtain ⟨et, eb, rfl, ht, hb⟩ := denote_forallE_inv_pos' hok.wf hw hd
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
        obtain ⟨et, ev, eb, rfl, ht, hv', hb⟩ := denote_letE_inv_pos' hok.wf hw hd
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
        obtain ⟨nn, es, rfl, -, hs⟩ := denote_proj_inv_pos' hok.wf hw hd
        dsimp only at h2
        obtain ⟨q, s₃, k1, k2⟩ := AM.bind_ok h2
        obtain ⟨hs3, hq, hmq⟩ := ih memo hok hs hm k1
        subst s₃
        exact fin rfl (by simp only [Expr.fvarRange, hq]) hmq k2

theorem bvarBoundGoSh_run_pos' : ∀ (fuel : Nat) (memo : Std.HashMap Handle Nat) {s s' : σ}
    {h : Handle} {e : Expr} {r : Nat × Std.HashMap Handle Nat}, StateOK s →
    (IndCtx.store s).decodeE h = some e → RMemoOK_pos' Expr.bvarBound memo (IndCtx.store s) →
    Ind.bvarBoundGoSh memo fuel h s = .ok (r, s') →
    s' = s ∧ r.1 = e.bvarBound ∧ RMemoOK_pos' Expr.bvarBound r.2 (IndCtx.store s) := by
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
      obtain ⟨hs1, hw⟩ := view_run_pos' hv
      subst s₁
      have fin : ∀ {s₂ : σ} {q : Nat × Std.HashMap Handle Nat}, s₂ = s → q.1 = e.bvarBound →
          RMemoOK_pos' Expr.bvarBound q.2 (IndCtx.store s) →
          (pure (q.1, q.2.insert h q.1) : AM σ (Nat × Std.HashMap Handle Nat)) s₂
            = .ok (r, s') →
          s' = s ∧ r.1 = e.bvarBound ∧ RMemoOK_pos' Expr.bvarBound r.2 (IndCtx.store s) := by
        intro s₂ q hs hq hmq hz
        obtain ⟨hr, hs'⟩ := AM.pure_ok hz
        subst hr
        exact ⟨hs'.trans hs, hq, hmq.insert hd hq⟩
      have leaf : ∀ {b : Nat}, b = e.bvarBound →
          ((pure (b, memo) : AM σ (Nat × Std.HashMap Handle Nat)) >>=
            fun p => pure (p.1, p.2.insert h p.1)) s = .ok (r, s') →
          s' = s ∧ r.1 = e.bvarBound ∧ RMemoOK_pos' Expr.bvarBound r.2 (IndCtx.store s) := by
        intro b hb hz
        obtain ⟨q, s₂, k1, k2⟩ := AM.bind_ok hz
        obtain ⟨hq, hs2⟩ := AM.pure_ok k1
        subst hq
        exact fin hs2 hb hm k2
      cases v with
      | bvar j =>
        obtain rfl := denote_bvar_inv_pos' hok.wf hw hd
        exact leaf rfl h2
      | fvar k ty =>
        obtain ⟨t, rfl, -⟩ := denote_fvar_inv_pos' hok.wf hw hd
        exact leaf rfl h2
      | sort u =>
        obtain ⟨l, rfl, -⟩ := denote_sort_inv_pos' hok.wf hw hd
        exact leaf rfl h2
      | const n us =>
        obtain ⟨nn, lus, rfl, -, -⟩ := denote_const_inv_pos' hok.wf hw hd
        exact leaf rfl h2
      | natLit n =>
        obtain rfl := denote_natLit_inv_pos' hok.wf hw hd
        exact leaf rfl h2
      | strLit x =>
        obtain ⟨l, rfl, -⟩ := denote_strLit_inv_pos' hok.wf hw hd
        exact leaf rfl h2
      | app f a =>
        obtain ⟨ef, ea, rfl, hf, ha⟩ := denote_app_inv_pos' hok.wf hw hd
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
        obtain ⟨et, eb, rfl, ht, hb⟩ := denote_lam_inv_pos' hok.wf hw hd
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
        obtain ⟨et, eb, rfl, ht, hb⟩ := denote_forallE_inv_pos' hok.wf hw hd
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
        obtain ⟨et, ev, eb, rfl, ht, hv', hb⟩ := denote_letE_inv_pos' hok.wf hw hd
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
        obtain ⟨nn, es, rfl, -, hs⟩ := denote_proj_inv_pos' hok.wf hw hd
        dsimp only at h2
        obtain ⟨q, s₃, k1, k2⟩ := AM.bind_ok h2
        obtain ⟨hs3, hq, hmq⟩ := ih memo hok hs hm k1
        subst s₃
        exact fin rfl (by simp only [Expr.bvarBound, hq]) hmq k2

/-- con-ron `bvarB_pstep`: M1's
header field, or on the saturated branch the memoized walk; read-only. -/
theorem bvarB_pstep_pos' {fuel : Nat} {s₀ s' : σ} {e : Handle} {eP : Expr}
    {r : Nat} (hok : StateOK s₀) (hd : Store.decodeE (IndCtx.store s₀) e = some eP)
    (hrun : Ind.bvarB fuel e s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ (IndCtx.store s') = (IndCtx.store s₀) ∧ r = Expr.bvarB eP := by
  rw [Expr.bvarB_eq]
  unfold Ind.bvarB at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := getStore_run_pos' h1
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
      obtain ⟨rfl, hp, -⟩ := bvarBoundGoSh_run_pos' fuel ∅ hok hd RMemoOK_pos'.empty h3
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
      exact ⟨PStep.refl hok, rfl, hp⟩
    · rename_i hsat
      have hne : (IndCtx.store s₀).lbr e ≠ satLbr := by simpa using hsat
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨PStep.refl hok, rfl, hlt (Nat.lt_of_le_of_ne hle hne)⟩

/-- con-ron `fvarB_pstep`: the model's memoized walk always (M1 keeps no range field);
read-only. -/
theorem fvarB_pstep_pos' {fuel : Nat} {s₀ s' : σ} {e : Handle} {eP : Expr}
    {r : Nat} (hok : StateOK s₀) (hd : Store.decodeE (IndCtx.store s₀) e = some eP)
    (hrun : Ind.fvarB fuel e s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ (IndCtx.store s') = (IndCtx.store s₀) ∧ r = Expr.fvarB eP := by
  rw [Expr.fvarB_eq]
  unfold Ind.fvarB at hrun
  obtain ⟨p, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hp, -⟩ := fvarRangeGoSh_run_pos' fuel ∅ hok hd RMemoOK_pos'.empty h1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
  exact ⟨PStep.refl hok, rfl, hp⟩

theorem denoteEList_reverse_pos' {st : Store} :
    ∀ {l : List Handle} {xs : List Expr}, denoteEList st l = some xs →
      denoteEList st l.reverse = some xs.reverse
  | [], xs, h => by
    simp only [denoteEList, Option.some.injEq] at h; subst h; rfl
  | a :: l, xs, h => by
    simp only [denoteEList] at h
    cases ha : st.decodeE a with
    | none => rw [ha] at h; simp at h
    | some x =>
      cases hl : denoteEList st l with
      | none => rw [ha, hl] at h; simp at h
      | some ys =>
        rw [ha, hl] at h
        obtain rfl := (Option.some.inj h).symm
        simp only [List.reverse_cons]
        exact denoteEList_snoc_pos' (denoteEList_reverse_pos' hl) ha

theorem argsDec_of_denote_pos' {st : Store} {l : List Handle} {xs : List Expr}
    (h : denoteEList st l = some xs) : ArgsDec st l.toArray xs.toArray := by
  refine ⟨by simp [denoteEList_length_pos' h], ?_⟩
  intro i hi hi'
  have hl : l[i]? = some l[i] := List.getElem?_eq_getElem (by simpa using hi)
  obtain ⟨xP, hx, hd⟩ := (denoteEList_getElem?_pos' h i).2 _ hl
  have : xs[i] = xP := by
    have := List.getElem?_eq_getElem (l := xs) (by simpa using hi')
    rw [this] at hx; exact Option.some.inj hx
  simpa [this] using hd

/-- con-ron `ExprOps.instantiateListFast_run`, on the model: M3a's `instListW` at the push-order
vector's reverse (`InstLVec`). -/
theorem instantiateListFast_run_pos' {fuel : Nat} {s s' : σ} {e r : Handle} {E : Expr}
    {vs : Array Handle} {ws : List Expr} {d : Nat}
    (hok : StateOK s) (hacc : ExprOps.InstLVec (IndCtx.store s) vs ws)
    (he : (IndCtx.store s).decodeE e = some E)
    (hrun : (instantiateListFastSh fuel e vs d : AM σ Handle) s = .ok (r, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE r = some (E.instantiateList ws d) := by
  unfold instantiateListFastSh at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run_pos' hrun
  have hrev : denoteEList (IndCtx.store s) vs.reverse.toList = some ws := by
    have h1 := denoteEList_reverse_pos' (show denoteEList (IndCtx.store s) vs.toList =
      some ws.reverse by rw [denoteEList_eq_mapM_pos']; exact hacc)
    simpa [Array.toList_reverse] using h1
  have ha : ArgsDec (IndCtx.store s) vs.reverse ws.toArray := by
    have := argsDec_of_denote_pos' hrev
    rwa [Array.toArray_toList] at this
  obtain ⟨hwf', hg, hr⟩ := instListW_spec hok.wf he ha hf
  refine ⟨PStep.of_grows_pos' hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]
  simpa using hr

theorem denoteRaw_some_inv_pos' {st : Store} {fvs : List Handle} {acc : Array Handle}
    {e : Handle} {o : Option (List Expr × List Expr × Expr)}
    (h : denoteRaw st (some (fvs, acc, e)) = some o) :
    ∃ xs ws x, o = some (xs, ws, x) ∧ denoteEList st fvs = some xs ∧
      ExprOps.InstLVec st acc ws ∧ st.decodeE e = some x := by
  simp only [denoteRaw, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨xs, h1, ws, h2, x, h3, rfl⟩ := h
  refine ⟨xs, ws.reverse, x, rfl, h1, ?_, h3⟩
  unfold ExprOps.InstLVec
  rw [← denoteEList_eq_mapM_pos', List.reverse_reverse]
  exact h2

theorem denoteOpen_some_pos' {st : Store} {fvs : List Handle} {e : Handle}
    {xs : List Expr} {x : Expr} (h1 : denoteEList st fvs = some xs)
    (h2 : st.decodeE e = some x) : denoteOpen st (some (fvs, e)) = some (some (xs, x)) := by
  simp [denoteOpen, h1, h2]

/-- con-ron `denoteOpen_some_inv`. -/
theorem denoteOpen_some_inv_pos' {st : Store} {fvs : List Handle} {e : Handle}
    {o : Option (List Expr × Expr)} (h : denoteOpen st (some (fvs, e)) = some o) :
    ∃ xs x, o = some (xs, x) ∧ denoteEList st fvs = some xs ∧ st.decodeE e = some x := by
  simp only [denoteOpen, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨xs, h1, x, h2, rfl⟩ := h
  exact ⟨xs, x, rfl, h1, h2⟩

theorem openPisRawGo_run_pos' : ∀ (n : Nat) {acc : Array Handle} {ws : List Expr}
    {i : Nat} {h : Handle} {hP : Expr} {s₀ s' : σ}
    {r : Option (List Handle × Array Handle × Handle)},
    StateOK s₀ → ExprOps.InstLVec (IndCtx.store s₀) acc ws →
    (IndCtx.store s₀).decodeE h = some hP →
    (openPisRawGoSh acc n h i : AM σ _) s₀ = .ok (r, s') →
    PStep s₀ s' ∧ denoteRaw (IndCtx.store s') r = some (ConLeche.openPisRawGoC ws n hP i) := by
  intro n
  induction n with
  | zero =>
    intro acc ws i h hP s₀ s' r hok hacc hh hrun
    simp only [openPisRawGoSh] at hrun
    have hacc' : denoteEList (IndCtx.store s₀) acc.toList = some ws.reverse := by
      rw [denoteEList_eq_mapM_pos']; exact hacc
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨PStep.refl hok, ?_⟩
    simp [denoteRaw, denoteEList, hacc', hh, ConLeche.openPisRawGoC]
  | succ n ih =>
    intro acc ws i h hP s₀ s' r hok hacc hh hrun
    simp only [openPisRawGoSh] at hrun
    obtain ⟨t, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨hs1, rfl⟩ := tagOf_run_pos' hok.wf hh k1
    subst s₁
    cases hP with
    | forallE domP bodyP =>
      obtain ⟨dom, body, hv, -, -, hd, hb⟩ := decodeE_forallE_inv hh
      rw [ite_eq_left (by rfl)] at z1
      obtain ⟨w, s₂, k2, z3⟩ := AM.bind_ok z1
      obtain ⟨hs2, hw⟩ := view_run_pos' k2
      subst s₂
      rw [hv] at hw
      cases hw
      dsimp only at z3
      obtain ⟨dd, s3, k3, z4⟩ := AM.bind_ok z3
      obtain ⟨p3, hdd⟩ := instantiateListFast_run_pos' hok hacc hd k3
      obtain ⟨fv, s4, k4, z5⟩ := AM.bind_ok z4
      obtain ⟨p4, hfv⟩ := internFVarE_run_pos' p3.ok hdd k4
      obtain ⟨o, s5, k5, z6⟩ := AM.bind_ok z5
      have hacc2 : ExprOps.InstLVec (IndCtx.store s4) (acc.push fv)
          (.fvar i (domP.instantiateList ws 0) :: ws) := by
        have h0 : denoteEList (IndCtx.store s4) acc.toList = some ws.reverse :=
          denoteEList_ext_pos' (p3.ext.trans p4.ext) _ _
            (by rw [denoteEList_eq_mapM_pos']; exact hacc)
        unfold ExprOps.InstLVec
        rw [← denoteEList_eq_mapM_pos']
        simpa [Array.toList_push] using denoteEList_snoc_pos' h0 hfv
      obtain ⟨p5, ho⟩ := ih p4.ok hacc2 (denote_ext_pos' hb (p3.ext.trans p4.ext)) k5
      have p35 := p3.trans (p4.trans p5)
      simp only [ConLeche.openPisRawGoC, Expr.instantiateListC_spec]
      cases o with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z6
        refine ⟨p35, ?_⟩
        have hn : ConLeche.openPisRawGoC (.fvar i (domP.instantiateList ws 0) :: ws) n
            bodyP (i + 1) = none := (Option.some.inj ho).symm
        simp [denoteRaw, hn]
      | some q =>
        obtain ⟨fvs, acc', e⟩ := q
        obtain ⟨xs, ws', x, hx, h1, h2, h3⟩ := denoteRaw_some_inv_pos' ho
        have h2' : denoteEList (IndCtx.store s5) acc'.toList = some ws'.reverse := by
          rw [denoteEList_eq_mapM_pos']; exact h2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z6
        refine ⟨p35, ?_⟩
        rw [hx]
        simp [denoteRaw, denoteEList, denote_ext_pos' hfv p5.ext, h1, h2', h3]
    | _ =>
      rw [ite_eq_right (by simp only [exprTag_pos']; decide)] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      exact ⟨PStep.refl hok, rfl⟩

theorem openPisAtFvarsF_run_pos' {n i : Nat} {h : Handle} {hP : Expr} {s₀ s' : σ}
    {r : Option (List Handle × Handle)} (hok : StateOK s₀)
    (hh : (IndCtx.store s₀).decodeE h = some hP)
    (hrun : (openPisAtFvarsF n h i : AM σ _) s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ denoteOpen (IndCtx.store s') r = some (ConLeche.openPisAtFvars n hP i) := by
  rw [← ConLeche.Cached.openPisAtFvarsC_eq]
  simp only [openPisAtFvarsF] at hrun
  obtain ⟨o, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, ho⟩ := openPisRawGo_run_pos' n hok
    (show ExprOps.InstLVec (IndCtx.store s₀) #[] [] from rfl) hh k1
  simp only [ConLeche.openPisAtFvarsC, ConLeche.openPisAtFvarsGoC]
  cases o with
  | some q =>
    obtain ⟨fvs, acc, e⟩ := q
    obtain ⟨xs, ws, x, hx, h1, h2, h3⟩ := denoteRaw_some_inv_pos' ho
    rw [hx]
    dsimp only at z1
    obtain ⟨b, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hb⟩ := instantiateListFast_run_pos' p1.ok h2 h3 k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1.trans p2, ?_⟩
    simp only [Expr.instantiateListC_spec]
    exact denoteOpen_some_pos' (denoteEList_ext_pos' p2.ext _ _ h1) hb
  | none =>
    have hn : ConLeche.openPisRawGoC [] n hP i = none := (Option.some.inj ho).symm
    rw [hn]
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    exact ⟨p1, rfl⟩

end CoreRuns

section FamilyTele

variable {env : Env} {fe : EnvV}

theorem formerDefHeaded_run {s s' : σ} {cv : CValH} {cvP : ConstantVal} {r : Bool}
    (hok : CheckOK Pf env fe s) (hcv : Store.decCV (IndCtx.store s) cv = some cvP)
    (hrun : Ind.formerDefHeaded cv s = .ok (r, s')) :
    s' = s ∧ r = ConLeche.formerDefHeaded cvP := by
  obtain ⟨h1, h2⟩ := formerDefHeaded_run_pos' hok.state hcv hrun
  exact ⟨h1, h2⟩

theorem whnfTelescope_specF (henv : EnvWF env) :
    ∀ (n i : Nat) (e : Handle) (eP : Expr) (out : List Handle) (outP : List Expr),
      Expr.WScoped i eP →
      CSpecF σ Pf env fe (fun st => Store.decodeE st e = some eP ∧ denoteEList st out = some outP)
        (Ind.whnfTelescope .verified fe i n e out)
        (fun st r v => denoteEList st r.1 = some (outP ++ v.1) ∧
          Store.decodeL st r.2 = some v.2)
        (ConLeche.whnfTelescope (pureOps .verified) env i n eP) := by
  intro n
  induction n with
  | zero =>
    intro i e eP out outP hws s₀ s' r hok hpre hrun
    obtain ⟨he, hout⟩ := hpre
    rw [Ind.whnfTelescope] at hrun
    obtain ⟨w, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨c1, wP, hwP, -, hF1⟩ := whnf_crun_pos' henv hok he hws k1
    obtain ⟨v, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨rfl, hv⟩ := view_run_pos' k2
    cases v
    case sort u =>
      obtain ⟨uP, rfl, hu⟩ := denote_sort_inv_pos' c1.ok.state.wf hv hwP
      dsimp only at z2
      rw [ite_eq_left (by rfl)] at z2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
      refine ⟨c1, ([], uP), ⟨by simpa using denoteEList_ext_pos' c1.ext _ _ hout, hu⟩, ?_⟩
      unfold ConLeche.whnfTelescope
      exact FOk.bind hF1 (FOk.pure _)
    case forallE dom body =>
      exact absurd z2 (fun h => AM.fail_ok h)
    all_goals
      (dsimp only at z2
       rw [ite_eq_left (by rfl)] at z2
       exact absurd z2 (fun h => AM.fail_ok h))
  | succ n ih =>
    intro i e eP out outP hws s₀ s' r hok hpre hrun
    obtain ⟨he, hout⟩ := hpre
    rw [Ind.whnfTelescope] at hrun
    obtain ⟨w, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨c1, wP, hwP, hwsw, hF1⟩ := whnf_crun_pos' henv hok he hws k1
    obtain ⟨v, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨rfl, hv⟩ := view_run_pos' k2
    cases v
    case forallE dom body =>
      obtain ⟨domP, bodyP, rfl, hd, hb⟩ := denote_forallE_inv_pos' c1.ok.state.wf hv hwP
      have hwsdb : Expr.WScoped i domP ∧ Expr.WScoped i bodyP := by
        simp only [Expr.WScoped] at hwsw; exact hwsw
      obtain ⟨hwsd, hwsb⟩ := hwsdb
      dsimp only at z2
      obtain ⟨fv, s₃, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨p3, hfv'⟩ := internFVarE_run_pos' c1.ok.state hd k3
      have c3 := c1.trans (p3.toCore c1.ok)
      obtain ⟨op, s₄, k4, z4⟩ := AM.bind_ok z3
      have hb3 : Store.decodeE (IndCtx.store s₃) body = some bodyP := denote_ext_pos' hb p3.ext
      obtain ⟨p4, hop⟩ := instantiate1Fast_run_pos' c3.ok.state hb3 hfv' k4
      have c4 := c3.trans (p4.toCore c3.ok)
      have hout4 : denoteEList (IndCtx.store s₄) (out ++ [dom]) = some (outP ++ [domP]) :=
        denoteEList_append_pos' (denoteEList_ext_pos' c4.ext _ _ hout)
          (by simp only [denoteEList, denote_ext_pos' hd (p3.ext.trans p4.ext)])
      obtain ⟨c5, v, ⟨hr1, hr2⟩, hF2⟩ := ih (i + 1) op _ (out ++ [dom]) (outP ++ [domP])
        (Expr.WScoped.instantiate1 hwsd 0 hwsb) s₄ s' r c4.ok ⟨hop, hout4⟩ z4
      refine ⟨c4.trans c5, (domP :: v.1, v.2), ⟨by simpa using hr1, hr2⟩, ?_⟩
      unfold ConLeche.whnfTelescope
      exact FOk.bind hF1 (FOk.bind hF2 (FOk.pure _))
    case sort u =>
      dsimp only at z2
      rw [ite_eq_right (by simp)] at z2
      exact absurd z2 (fun h => AM.fail_ok h)
    all_goals
      (dsimp only at z2
       rw [ite_eq_right (by simp)] at z2
       exact absurd z2 (fun h => AM.fail_ok h))

theorem reducedFormer_specF (henv : EnvWF env)
    (cv : CValH) (cvP : ConstantVal) (n : Nat) (hws : Expr.WScoped 0 cvP.type) :
    CSpecF σ Pf env fe (fun st => Store.decCV st cv = some cvP)
      (Ind.reducedFormer .verified fe cv n)
      (fun st r v => Store.decCV st r = some v)
      (ConLeche.reducedFormer (pureOps .verified) env cvP n) := by
  intro s₀ s' r hok hcv hrun
  simp only [Ind.reducedFormer] at hrun
  obtain ⟨q, s₁, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨c1, v, ⟨hbs, hsP⟩, hF⟩ := whnfTelescope_specF henv n 0 cv.type cvP.type [] []
    hws s₀ s₁ q hok ⟨denoteCV_type_pos' hcv, rfl⟩ k1
  obtain ⟨bs, sL⟩ := q
  dsimp only at hbs hsP z1
  obtain ⟨srt, s₂, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨p2, hsrt⟩ := internSortE_run_pos' c1.ok.state hsP k2
  obtain ⟨ty, s₃, k3, z3⟩ := AM.bind_ok z2
  obtain ⟨p3, hty⟩ := closeTelescope_spec bs v.1 0 srt (.sort v.2) s₂ s₃ ty p2.ok
    ⟨denoteEList_ext_pos' p2.ext _ _ (by simpa using hbs), hsrt⟩ k3
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
  have c3 := c1.trans ((p2.trans p3).toCore c1.ok)
  refine ⟨c3, { cvP with type := ConLeche.closeTelescope v.1 0 (.sort v.2) }, ?_, ?_⟩
  · obtain ⟨hn, hl, -⟩ := decCV_inv_pos' hcv
    simp only [Store.decCV]
    rw [denoteN_ext_pos' hn c3.ext, ← denoteNList_eq_decNs_pos', denoteNListE_ext_pos' c3.ext _ _ hl,
      show (IndCtx.store s').decodeE ty = _ from hty]
    rfl
  · unfold ConLeche.reducedFormer
    exact FOk.bind hF (FOk.pure _)

theorem familyTelescope_specF (henv : EnvWF env)
    (cv : CValH) (cvP : ConstantVal) (caps : IndCapsH) (capsP : IndCaps)
    (hws : Expr.WScoped 0 cvP.type) :
    CSpecF σ Pf env fe (fun st => Store.decCV st cv = some cvP ∧
        Store.decCaps st caps = some capsP)
      (Ind.familyTelescope .verified fe cv caps)
      (fun st r v => Store.decodeE st r = some v)
      (ConLeche.familyTelescope (pureOps .verified) env cvP capsP) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hcv, hcaps⟩ := hpre
  obtain ⟨-, -, hnp, hni⟩ := denoteCaps_inv hcaps
  simp only [Ind.familyTelescope] at hrun
  obtain ⟨b, s₁, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := formerDefHeaded_run hok hcv k1
  unfold ConLeche.familyTelescope
  cases hdh : ConLeche.formerDefHeaded cvP with
  | false =>
    rw [hdh] at z1
    simp only [Bool.false_eq_true, ↓reduceIte] at z1 ⊢
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    exact ⟨CoreStep.refl hok, cvP.type, denoteCV_type_pos' hcv, FOk.pure _⟩
  | true =>
    rw [hdh] at z1
    simp only [↓reduceIte] at z1 ⊢
    obtain ⟨cvR, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨c2, v, hv, hF⟩ := reducedFormer_specF henv cv cvP _ hws _ s₂ cvR hok hcv k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨c2, v.type, denoteCV_type_pos' hv, ?_⟩
    rw [← hnp, ← hni]
    exact FOk.bind hF (FOk.pure _)

theorem checkSpineAt_specF (henv : EnvWF env) (d : Nat) :
    ∀ (ds : List Handle) (dsP : List Expr) (t : Handle) (tP : Expr),
      Expr.WScoped d tP → (∀ a ∈ dsP, Expr.WScoped d a) →
      CSpecF σ Pf env fe (fun st => Store.decodeE st t = some tP ∧ denoteEList st ds = some dsP)
        (Ind.checkSpineAt .verified fe d t ds)
        (fun _ _ _ => True)
        (ConLeche.checkSpineAt (pureOps .verified) env d tP dsP) := by
  intro ds
  induction ds with
  | nil =>
    intro dsP t tP _ _ s₀ s' r hok hpre hrun
    obtain ⟨-, hds⟩ := hpre
    simp only [denoteEList, Option.some.injEq] at hds
    subst hds
    simp only [Ind.checkSpineAt] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, (), trivial, by unfold ConLeche.checkSpineAt; exact FOk.pure _⟩
  | cons a as ih =>
    intro dsP t tP hwt hwds s₀ s' r hok hpre hrun
    obtain ⟨ht, hds⟩ := hpre
    simp only [denoteEList] at hds
    cases ha : Store.decodeE (IndCtx.store s₀) a with
    | none => rw [ha] at hds; simp at hds
    | some aP =>
    cases has : denoteEList (IndCtx.store s₀) as with
    | none => rw [ha, has] at hds; simp at hds
    | some asP =>
    rw [ha, has] at hds
    obtain rfl := (Option.some.inj hds).symm
    have hwa : Expr.WScoped d aP := hwds aP List.mem_cons_self
    simp only [Ind.checkSpineAt] at hrun
    obtain ⟨tg, s₀', k0, hrun⟩ := AM.bind_ok hrun
    obtain ⟨hs0, rfl⟩ := tagOf_run_pos' hok.state.wf ht k0
    subst s₀'
    cases tP with
    | forallE tyP bodyP =>
      obtain ⟨ty, body, hw, -, -, hty, hbody⟩ := decodeE_forallE_inv ht
      rw [ite_eq_left (by rfl)] at hrun
      obtain ⟨o, s₁, k1, z1⟩ := AM.bind_ok hrun
      obtain ⟨hs1, rfl⟩ := viewBind_run_pos' hw k1
      subst s₁
      have hwtb : Expr.WScoped d tyP ∧ Expr.WScoped d bodyP := by
        simp only [Expr.WScoped] at hwt; exact hwt
      dsimp only at z1
      obtain ⟨ta, s₂, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨c2, taP, hta, hwta, hF1⟩ := infer_crun_pos' henv hok ha hwa k2
      obtain ⟨q, s₃, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨c3, hF2⟩ := defeq_crun_pos' henv c2.ok hta (denote_ext_pos' hty c2.ext) hwta hwtb.1 k3
      have c13 := c2.trans c3
      cases q with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at z3
        obtain ⟨_, _, k, _⟩ := AM.bind_ok z3
        exact absurd k (fun h => AM.fail_ok h)
      | true =>
      simp only [↓reduceIte] at z3
      have z4 := z3
      obtain ⟨b, s₅, k5, z5⟩ := AM.bind_ok z4
      have hb4 := denote_ext_pos' hbody c13.ext
      obtain ⟨p5, hb5⟩ := instantiate1Fast_run_pos' c13.ok.state hb4 (denote_ext_pos' ha c13.ext) k5
      have c5 := c13.trans (p5.toCore c13.ok)
      obtain ⟨c6, _, _, hF3⟩ := ih asP b (bodyP.instantiate1 aP 0)
        (Expr.WScoped.instantiate1_gen hwa 0 hwtb.2)
        (fun x hx => hwds x (List.mem_cons_of_mem _ hx)) s₅ s' r c5.ok
        ⟨hb5, denoteEList_ext_pos' c5.ext _ _ has⟩ z5
      refine ⟨c5.trans c6, (), trivial, ?_⟩
      unfold ConLeche.checkSpineAt
      exact FOk.bind hF1 (FOk.bind hF2 (by simpa using hF3))
    | _ =>
      rw [ite_eq_right (by simp only [exprTag_pos']; decide)] at hrun
      exact absurd hrun (fun h => AM.fail_ok h)

theorem familyKeyCheck_specF (henv : EnvWF env)
    (d : Nat) (c : Handle) (cP : ConLeche.Name) (us : Handle) (usP : List Level)
    (ds : List Handle) (dsP : List Expr) (hwds : ∀ a ∈ dsP, Expr.WScoped d a) :
    CSpecF σ Pf env fe (fun st => Store.decodeN st c = some cP ∧ Store.decodeLs st us = some usP ∧
        denoteEList st ds = some dsP)
      (Ind.familyKeyCheck .verified fe d c us ds)
      (fun _ _ _ => True)
      (ConLeche.familyKeyCheck (pureOps .verified) env env.find? d cP usP dsP) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hc, hus, hds⟩ := hpre
  have hview := (hI (σ := σ)).view hok.kok
  simp only [Ind.familyKeyCheck] at hrun
  unfold ConLeche.familyKeyCheck
  obtain ⟨o, s₀', k0, hrun⟩ := AM.bind_ok hrun
  obtain ⟨hs0, rfl⟩ := find?_run_pos' k0
  subst s₀'
  cases hf : EnvV.findV (IndCtx.store s₀) fe c with
  | none =>
    rw [hf] at hrun
    exact absurd hrun (fun h => AM.fail_ok h)
  | some ci =>
  rw [hf] at hrun
  obtain ⟨cc, hci, he⟩ := find_some_pos' hview hc hf
  rw [he]
  cases ci with
  | indInfo cv caps =>
    obtain ⟨cvP, capsP, hcv, hcaps, rfl⟩ := denoteCI_indInfo_inv hci
    obtain ⟨-, hlps, -⟩ := decCV_inv_pos' hcv
    have hwsT : Expr.WScoped 0 cvP.type :=
      Expr.WScoped.of_not_hasFvar (henv.consts _ (Env.find?_mem he)).1
    dsimp only at hrun ⊢
    obtain ⟨nl, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨hs1, hnl⟩ := viewLsLen_run k1
    subst s₁
    rw [lsLen_spec hus] at hnl
    subst hnl
    dsimp only at z1
    have hlenC := denoteNList_length_pos' _ _ hlps
    by_cases hlen : (usP.length != cv.levelParams.length) = true
    · rw [ite_eq_left hlen] at z1; exact absurd z1 (fun h => AM.fail_ok h)
    rw [ite_eq_right hlen] at z1
    have hlen' : usP.length = cvP.levelParams.length := by
      rw [← hlenC]; simpa [CValH.levelParams] using hlen
    obtain ⟨ty, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨c2, tyP, hty, hF1⟩ := familyTelescope_specF henv cv cvP caps capsP hwsT
      _ s₂ ty hok ⟨hcv, hcaps⟩ k2
    obtain ⟨t, s₃, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨c3, ht⟩ := instLPFast_cstep_pos' c2.ok (denoteNListE_ext_pos' c2.ext _ _ hlps)
      (denoteLs_ext_pos' hus c2.ext) hty k3
    have c23 := c2.trans c3
    have hcl : tyP.hasFvar = false := by
      exact ConLeche.familyTelescope_hasFvar (fun _ _ _ hw he => whnf_WScoped henv hw he) hF1
        (henv.consts _ (Env.find?_mem he)).1
    obtain ⟨c4, _, _, hF2⟩ := checkSpineAt_specF henv d ds dsP t _
      (Expr.WScoped.of_not_hasFvar (by rw [Expr.hasFvar_instantiateLevelParams]; exact hcl)) hwds
      _ s' r c3.ok ⟨ht, denoteEList_ext_pos' c23.ext _ _ hds⟩ z3
    refine ⟨c23.trans c4, (), trivial, ?_⟩
    simp only [hlen', ite_true]
    exact FOk.bind hF1 hF2
  | _ =>
    exact absurd hrun (fun h => AM.fail_ok h)

theorem familyKeyChecks_specF (henv : EnvWF env)
    (d : Nat) (us : Handle) (usP : List Level) (ds : List Handle) (dsP : List Expr)
    (hwds : ∀ a ∈ dsP, Expr.WScoped d a) :
    ∀ (cs : List Handle) (csP : List ConLeche.Name),
      CSpecF σ Pf env fe (fun st => denoteNList st cs = some csP ∧
          Store.decodeLs st us = some usP ∧ denoteEList st ds = some dsP)
        (Ind.familyKeyChecks .verified fe d us ds cs)
        (fun _ _ _ => True)
        (ConLeche.familyKeyChecks (pureOps .verified) env env.find? d usP dsP csP) := by
  intro cs
  induction cs with
  | nil =>
    intro csP s₀ s' r hok hpre hrun
    obtain ⟨hcs, -, -⟩ := hpre
    simp only [denoteNList, Option.some.injEq] at hcs
    subst hcs
    simp only [Ind.familyKeyChecks] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, (), trivial, by unfold ConLeche.familyKeyChecks; exact FOk.pure _⟩
  | cons c cs ih =>
    intro csP s₀ s' r hok hpre hrun
    obtain ⟨hcs, hus, hds⟩ := hpre
    simp only [denoteNList] at hcs
    cases hc : Store.decodeN (IndCtx.store s₀) c with
    | none => rw [hc] at hcs; simp at hcs
    | some cP =>
    cases hcs' : denoteNList (IndCtx.store s₀) cs with
    | none => rw [hc, hcs'] at hcs; simp at hcs
    | some csP' =>
    rw [hc, hcs'] at hcs
    obtain rfl := (Option.some.inj hcs).symm
    simp only [Ind.familyKeyChecks] at hrun
    obtain ⟨u, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨c1, _, _, hF1⟩ := familyKeyCheck_specF henv d c cP us usP ds dsP hwds
      _ s₁ u hok ⟨hc, hus, hds⟩ k1
    obtain ⟨c2, _, _, hF2⟩ := ih csP' _ s' r c1.ok
      ⟨denoteNListE_ext_pos' c1.ext _ _ hcs', denoteLs_ext_pos' hus c1.ext,
        denoteEList_ext_pos' c1.ext _ _ hds⟩ z1
    refine ⟨c1.trans c2, (), trivial, ?_⟩
    unfold ConLeche.familyKeyChecks
    exact FOk.bind hF1 hF2

end FamilyTele

section InstType

variable {env : Env} {fe : EnvV}

theorem nestInstType_spec (henv : EnvWF env)
    {ctxP : ConLeche.NestCtx} (hc : NestCtxOk ctxP)
    (ctx : Ind.NestCtx) (hi : Nat) (key : Ind.NestKey) (keyP : ConLeche.NestKey) :
    CSpecF σ Pf env fe (fun st => dCtx st env.find? ctx = some ctxP ∧ dKey st key = some keyP)
      (Ind.nestInstType .verified fe ctx hi key)
      (fun st r v => r.1 = v.1 ∧ Store.decodeE st r.2 = some v.2 ∧
        ∀ d, (∀ x ∈ keyP.ds, Expr.WScoped d x) → Expr.WScoped d v.2)
      (ConLeche.nestInstType ctxP (pureOps .verified) env hi keyP) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hctx, hkey⟩ := hp
  obtain ⟨hcn, hlv, hds⟩ := dKey_inv hkey
  obtain ⟨namesP, lpsP, paramsP, sortP, _, rfl, hnames, hlps, hparams, hsort, hlvls, _⟩ := dCtx_inv hctx
  have hview := (hI (σ := σ)).view hok.kok
  simp only [Ind.nestInstType] at hrun
  obtain ⟨o0, s₀', h0, hrun⟩ := AM.bind_ok hrun
  obtain ⟨hs0, rfl⟩ := find?_run_pos' h0
  subst s₀'
  obtain ⟨cv, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hcv, hs1⟩ := unwrapOr_ok h1
  subst s₁
  cases hf : EnvV.findV (IndCtx.store s₀) fe key.cname with
  | none => rw [hf] at hcv; exact nomatch hcv
  | some ci =>
  rw [hf] at hcv
  obtain ⟨cv0, caps0, rfl, rfl⟩ : ∃ cv0 caps0, ci = .indInfo cv0 caps0 ∧ (cv0, caps0) = cv := by
    cases ci with
    | indInfo v k => exact ⟨v, k, rfl, Option.some.inj hcv⟩
    | _ => simp at hcv
  obtain ⟨c, hci, he⟩ := find_some_pos' hview hcn hf
  obtain ⟨cvP, capsP, hcvP, hcapsP, rfl⟩ := denoteCI_indInfo_inv hci
  obtain ⟨-, hlpsC, htyC⟩ := decCV_inv_pos' hcvP
  have hcl : cvP.type.hasFvar = false := hc.1 _ _ he
  obtain ⟨nl, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨hs2, hnl⟩ := viewLsLen_run h3
  subst s₂
  rw [lsLen_spec hlv] at hnl
  subst hnl
  dsimp only at h4
  have hlenC := denoteNList_length_pos' _ _ hlpsC
  by_cases hlen : (keyP.lvls.length != cv0.levelParams.length) = true
  · rw [ite_eq_left hlen] at h4; exact absurd h4 (fun hc => AM.fail_ok hc)
  rw [ite_eq_right hlen] at h4
  have hlen' : keyP.lvls.length = cvP.levelParams.length := by
    rw [← hlenC]; simpa [CValH.levelParams] using hlen
  obtain ⟨tyC, s₂', h4a, h4b⟩ := AM.bind_ok h4
  obtain ⟨c2', tyCP, htyCP, hFt⟩ := familyTelescope_specF henv cv0 cvP caps0 capsP
    (Expr.WScoped.of_not_hasFvar hcl) _ s₂' tyC hok ⟨hcvP, hcapsP⟩ h4a
  have hclT : tyCP.hasFvar = false := by
    exact ConLeche.familyTelescope_hasFvar (fun _ _ _ hw he => whnf_WScoped henv hw he) hFt hcl
  obtain ⟨o, s₃, h5, h6⟩ := AM.bind_ok h4b
  obtain ⟨hs3, -, hbp⟩ := stripPis_run_pos' _ c2'.ok.state htyCP h5
  subst s₃
  cases o with
  | none => exact absurd h6 (fun hc => AM.fail_ok hc)
  | some q =>
  obtain ⟨xs, x, hsp, -⟩ := hbp q.1 q.2 rfl
  rw [denoteEList_length_pos' hds] at hsp
  dsimp only at h6
  obtain ⟨tl, s₄, h7, h8⟩ := AM.bind_ok h6
  obtain ⟨c4', htl⟩ := instLPFast_cstep_pos' c2'.ok (denoteNListE_ext_pos' c2'.ext _ _ hlpsC)
    (denoteLs_ext_pos' hlv c2'.ext) htyCP h7
  have c4 := c2'.trans c4'
  obtain ⟨o2, s₅, h9, h10⟩ := AM.bind_ok h8
  obtain ⟨p5, ho2⟩ := instPisWith_spec key.ds keyP.ds tl _ s₄ s₅ o2 c4.ok.state
    ⟨denoteEList_ext_pos' c4.ext _ _ hds, htl⟩ h9
  have c5 := c4.trans (p5.toCore c4.ok)
  cases o2 with
  | none => exact absurd h10 (fun hc => AM.fail_ok hc)
  | some ty =>
  obtain ⟨tyP, hinst, hty⟩ := ho2
  dsimp only at h10
  obtain ⟨pb, s₆, h11, h12⟩ := AM.bind_ok h10
  obtain ⟨p6, hpb1, hpb2⟩ := piBinders_spec _ ty tyP s₅ s₆ pb c5.ok.state hty h11
  have c6 := c5.trans (p6.toCore c5.ok)
  obtain ⟨bs, res⟩ := pb
  dsimp only at h12 hpb1 hpb2
  obtain ⟨v, s₇, h13, h14⟩ := AM.bind_ok h12
  obtain ⟨hs7, hv⟩ := view_run_pos' h13
  subst s₇
  cases v
  case sort sL =>
    obtain ⟨sP, hres, hsL⟩ := denote_sort_inv_pos' c6.ok.state.wf hv hpb2
    dsimp only at h14
    obtain ⟨b, s₈, h15, h16⟩ := AM.bind_ok h14
    have hnames6 := denoteNListE_ext_pos' (c4.ext.trans (p5.ext.trans p6.ext)) _ _ hnames
    obtain ⟨p8, hb⟩ := anyM_E_pstep_pos' (fun st => denoteNList st ctx.names = some namesP)
      (fun hx h => denoteNListE_ext_pos' hx _ _ h)
      (fun b bP s₀ s' x hok' hq hd hrun' =>
        nestOcc_spec ctx.names namesP ctx.nP hi b bP s₀ s' x hok' ⟨hq, hd⟩ hrun')
      bs _ s₆ s₈ b c6.ok.state hnames6 hpb1 h15
    have c8 := c6.trans (p8.toCore c6.ok)
    cases b with
    | true => exact absurd h16 (fun hc => AM.fail_ok hc)
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h16
    obtain ⟨o3, s₉, h17, h18⟩ := AM.bind_ok h16
    have hsort8 := denoteL_ext_pos' hsort (c4.ext.trans (p5.ext.trans (p6.ext.trans p8.ext)))
    have hsL8 := denoteL_ext_pos' hsL p8.ext
    obtain ⟨c9, ho3⟩ := lvlEq?_crun_pos' c8.ok hsL8 hsort8 h17
    obtain ⟨ok, s₁₀, h19, h20⟩ := AM.bind_ok h18
    obtain ⟨ho3', hs10⟩ := liftFueled_ok h19
    subst s₁₀
    cases ok with
    | false => exact absurd h20 (fun hc => AM.fail_ok hc)
    | true =>
    simp only [↓reduceIte] at h20
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h20
    have hall := c8.trans c9
    refine ⟨hall, (tyP.piBinders.1.length, tyP),
      ⟨denoteEList_length_pos' hpb1, denote_ext_pos' hty (p6.ext.trans (p8.ext.trans c9.ext)),
        fun d hd => wscoped_instPisWith hd (Expr.WScoped.of_not_hasFvar
          (by rw [Expr.hasFvar_instantiateLevelParams]; exact hclT)) hinst⟩, ?_⟩
    simp only [ConLeche.nestInstType, he]
    refine FOk.bind FOk.unwrapOr ?_
    rw [ite_eq_left hlen']
    refine FOk.bind hFt ?_
    rw [ite_eq_left (by rw [hsp]; rfl), hinst]
    refine FOk.bind FOk.unwrapOr ?_
    simp only [hres]
    refine FOk.bind FOk.unwrapOr ?_
    rw [ite_eq_right (by rw [← hb]; decide), ite_eq_left (Option.some.inj (ho3.symm.trans ho3'))]
    exact FOk.pure _
  all_goals exact absurd h14 (fun hc => AM.fail_ok hc)

end InstType

/-! ### The group records -/

def dGE (st : Store) (p : Handle × Handle) : Option (ConLeche.Name × Expr) :=
  (Store.decodeN st p.1).bind fun c => (Store.decodeE st p.2).map (c, ·)

def dGrp (st : Store) (g : List (Handle × Handle)) : Option (List (ConLeche.Name × Expr)) :=
  g.mapM (dGE st)

theorem dGE_ext : DExt dGE := by
  intro st st' hx p y h
  simp only [dGE, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
  obtain ⟨c, hc, t, ht, rfl⟩ := h
  exact ⟨c, denoteN_ext_pos' hc hx, t, denote_ext_pos' ht hx, rfl⟩

theorem dGrp_ext : DExt dGrp := dGE_ext.list

theorem dGrp_names {st : Store} :
    ∀ {g : List (Handle × Handle)} {gP : List (ConLeche.Name × Expr)}, dGrp st g = some gP →
      denoteNList st (g.map Prod.fst) = some (gP.map Prod.fst) := by
  intro g
  induction g with
  | nil => intro gP h; simp only [dGrp, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
           subst h; rfl
  | cons p g ih =>
    intro gP h
    simp only [dGrp, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hp : dGE st p with
    | none => rw [hp] at h; simp at h
    | some y =>
      cases hg : g.mapM (dGE st) with
      | none => rw [hp, hg] at h; simp at h
      | some ys =>
        rw [hp, hg] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [dGE, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
        obtain ⟨c, hc, t, ht, rfl⟩ := hp
        simp only [List.map_cons, denoteNList, hc, ih hg]

section Grow

variable {env : Env} {fe : EnvV}

theorem nestGrowGroup_spec (henv : EnvWF env)
    {ctxP : ConLeche.NestCtx} (hc : NestCtxOk ctxP)
    (ctx : Ind.NestCtx) (hi : Nat) (us : Handle) (usP : List Level) (ds : List Handle)
    (dsP : List Expr) :
    ∀ (cs : List Handle) (csP : List ConLeche.Name) (grp : List (Handle × Handle))
      (grpP : List (ConLeche.Name × Expr)),
      (∀ x ∈ grpP, ∀ d, (∀ y ∈ dsP, Expr.WScoped d y) → Expr.WScoped d x.2) →
      CSpecF σ Pf env fe (fun st => dCtx st env.find? ctx = some ctxP ∧
          Store.decodeLs st us = some usP ∧ denoteEList st ds = some dsP ∧
          denoteNList st cs = some csP ∧ dGrp st grp = some grpP)
        (Ind.nestGrowGroup .verified fe ctx hi us ds cs grp)
        (fun st r v => dGrp st r = some v ∧
          ∀ x ∈ v, ∀ d, (∀ y ∈ dsP, Expr.WScoped d y) → Expr.WScoped d x.2)
        (ConLeche.nestGrowGroup ctxP (pureOps .verified) env hi usP dsP csP grpP) := by
  intro cs
  induction cs with
  | nil =>
    intro csP grp grpP hg s₀ s' r hok hp hrun
    obtain ⟨-, -, -, hcs, hgrp⟩ := hp
    simp only [denoteNList, Option.some.injEq] at hcs
    subst hcs
    simp only [Ind.nestGrowGroup] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, grpP, ⟨hgrp, hg⟩, FOk.pure _⟩
  | cons c cs ih =>
    intro csP grp grpP hg s₀ s' r hok hp hrun
    obtain ⟨hctx, hus, hds, hcs, hgrp⟩ := hp
    simp only [denoteNList] at hcs
    cases hcn : Store.decodeN (IndCtx.store s₀) c with
    | none => rw [hcn] at hcs; simp at hcs
    | some cP =>
    cases hcs' : denoteNList (IndCtx.store s₀) cs with
    | none => rw [hcn, hcs'] at hcs; simp at hcs
    | some csP' =>
    rw [hcn, hcs'] at hcs
    obtain rfl := (Option.some.inj hcs).symm
    simp only [Ind.nestGrowGroup] at hrun
    obtain ⟨q, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨c1, v1, ⟨hv1a, hv1b, hv1c⟩, hF1⟩ := nestInstType_spec henv hc ctx hi ⟨c, us, ds⟩
      ⟨cP, usP, dsP⟩ s₀ s₁ q hok ⟨hctx, by simp [dKey, hcn, hus, hds]⟩ h1
    obtain ⟨n1, cty⟩ := q
    dsimp only at h2 hv1a hv1b
    have hgrp1 : dGrp (IndCtx.store s₁) (grp ++ [(c, cty)]) = some (grpP ++ [(cP, v1.2)]) :=
      mapM_option_append (dGrp_ext c1.ext _ _ hgrp)
        (by simp [dGE, denoteN_ext_pos' hcn c1.ext, hv1b])
    obtain ⟨c2, v, ⟨hv, hvs⟩, hF⟩ := ih csP' (grp ++ [(c, cty)]) (grpP ++ [(cP, v1.2)])
      (fun x hx d hd => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hg x hx d hd
        · simp only [List.mem_singleton] at hx; subst hx; exact hv1c d hd)
      s₁ s' r c1.ok
      ⟨dCtx_ext _ c1.ext _ _ hctx, denoteLs_ext_pos' hus c1.ext, denoteEList_ext_pos' c1.ext _ _ hds,
        denoteNListE_ext_pos' c1.ext _ _ hcs', hgrp1⟩ h2
    refine ⟨c1.trans c2, v, ⟨hv, hvs⟩, ?_⟩
    simp only [ConLeche.nestGrowGroup]
    exact FOk.bind hF1 hF

end Grow

/-! ## The canonical crests: `nestCanonCrest`, `nestCrest` -/

theorem nestCanonCrest_spec (names : List Handle) (namesP : List ConLeche.Name)
    (us : Handle) (usP : List Level) (n : Nat) (cty : Handle) (ctyP : Expr) :
    PSpecP σ (fun st => denoteNList st names = some namesP ∧
        Store.decodeLs st us = some usP ∧ Store.decodeE st cty = some ctyP)
      (Ind.nestCanonCrest names us n cty)
      (ROp RE (ConLeche.nestCanonCrest namesP usP n ctyP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hN, hU, hC⟩ := hp
  simp only [Ind.nestCanonCrest] at hrun
  obtain ⟨phs, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, hphs⟩ := nestPhs_spec n s₀ s₁ phs hok trivial h1
  obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨p2, ho⟩ := instPisWith_spec phs _ cty ctyP s₁ s₂ o p1.ok
    ⟨(denoteEList_eq_mapM_pos' phs).trans hphs, denote_ext_pos' hC p1.ext⟩ h3
  simp only [ConLeche.nestCanonCrest]
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    refine ⟨p1.trans p2, ?_⟩
    simp only [ROp] at ho ⊢
    rw [ho]; rfl
  | some t =>
    obtain ⟨tP, htP, ht⟩ := ho
    dsimp only at h4
    obtain ⟨r1, s₃, h5, h6⟩ := AM.bind_ok h4
    have p12 := p1.trans p2
    obtain ⟨p3, hr1⟩ := replaceApps_spec names namesP us usP 0 n t tP s₂ s₃ r1 p12.ok ⟨denoteNListE_ext_pos' p12.ext _ _ hN, denoteLs_ext_pos' hU p12.ext, ht⟩ h5
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
    exact ⟨p12.trans p3, _, by rw [htP]; rfl, hr1⟩

theorem nestCrest_spec (names : List Handle) (namesP : List ConLeche.Name)
    (us : Handle) (usP : List Level) (ds : List Handle) (dsP : List Expr) (holes : List Handle)
    (holesP : List Expr) (cty : Handle) (ctyP : Expr) :
    PSpecP σ (fun st => denoteNList st names = some namesP ∧
        Store.decodeLs st us = some usP ∧ denoteEList st ds = some dsP ∧
        denoteEList st holes = some holesP ∧ Store.decodeE st cty = some ctyP)
      (Ind.nestCrest names us ds holes cty)
      (ROp RE (ConLeche.nestCrest namesP usP dsP holesP ctyP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hN, hU, hD, hH, hC⟩ := hp
  simp only [Ind.nestCrest] at hrun
  obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, ho⟩ := nestCanonCrest_spec names namesP us usP ds.length cty ctyP s₀ s₁ o hok
    ⟨hN, hU, hC⟩ h1
  rw [denoteEList_length_pos' hD] at ho
  simp only [ConLeche.nestCrest]
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    refine ⟨p1, ?_⟩
    simp only [ROp] at ho ⊢
    rw [ho]; rfl
  | some c =>
    obtain ⟨cP, hcP, hc⟩ := ho
    dsimp only at h2
    obtain ⟨r1, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨p2, hr1⟩ := replaceFVars_spec (.keyMap ds holes) (ConLeche.nestKeyMap dsP holesP) c
      cP s₁ s₂ r1 p1.ok
      ⟨⟨dsP, holesP, denoteEList_ext_pos' p1.ext _ _ hD, denoteEList_ext_pos' p1.ext _ _ hH, rfl⟩, hc⟩ h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨p1.trans p2, _, by rw [hcP]; rfl, hr1⟩

/-! ## The constructor's result and record: `nestResHead`, `nestCtorNf` -/

theorem tag_fvar_eq {s s' : σ} (hwf : Store.WF (IndCtx.store s)) {h : Handle} {g : Expr}
    {t : ETag} (hd : Store.decodeE (IndCtx.store s) h = some g) (hr : tagOf h s = .ok (t, s')) :
    s' = s ∧ (t == ETag.fvar) = (match g with | .fvar .. => true | _ => false) := by
  obtain ⟨h1, rfl⟩ := tagOf_run_pos' hwf hd hr
  exact ⟨h1, by cases g <;> first | rfl | decide | simp [exprTag_pos']⟩

theorem nestResHead_spec (e : Handle) (eP : Expr) :
    PSpec σ (fun st => Store.decodeE st e = some eP) (Ind.nestResHead e)
      (RV (ConLeche.nestResHead eP)) := by
  intro s₀ s' r hok hd hrun
  simp only [Ind.nestResHead] at hrun
  obtain ⟨hd', s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hhd⟩ := getAppFn_run_pos' _ hok hd h1
  subst s₁
  obtain ⟨t, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨hs2, ht⟩ := tag_fvar_eq hok.wf hhd h3
  subst s₂
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
  refine ⟨PStep.refl hok, ?_⟩
  simp only [RV, ConLeche.nestResHead]
  rw [ht]
  revert hhd
  generalize eP.getAppFn = g
  intro hhd _
  cases g <;> rfl

theorem nestCtorNf_spec (ctx : Ind.NestCtx) (prog : List Ind.NestHole) (us : Handle)
    (ds : List Handle) (cv : CValH) (closed : Handle)
    (fnd : ConLeche.Name → Option ConstantInfo) (ctxP : ConLeche.NestCtx)
    (progP : List ConLeche.NestHole) (usP : List Level) (dsP : List Expr) (cvP : ConstantVal)
    (closedP : Expr) :
    PSpecP σ (fun st => dCtx st fnd ctx = some ctxP ∧ dProg st prog = some progP ∧
        Store.decodeLs st us = some usP ∧ denoteEList st ds = some dsP ∧
        Store.decCV st cv = some cvP ∧ Store.decodeE st closed = some closedP)
      (Ind.nestCtorNf ctx prog us ds cv closed)
      (fun st r => dCtorNf st r = some ⟨cvP.name, usP,
        dsP.map (·.replaceFVars (ConLeche.nestHoleImg ctxP progP)),
        closedP.replaceFVars (ConLeche.nestHoleImg ctxP progP)⟩) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hctx, hprog, hU, hD, hcv, hcl⟩ := hp
  obtain ⟨hname, -, -⟩ := decCV_inv_pos' hcv
  simp only [Ind.nestCtorNf] at hrun
  have hrel : ∀ st, dCtx st fnd ctx = some ctxP → dProg st prog = some progP →
      FvMapRel st (.holeImg ctx prog prog.length) (ConLeche.nestHoleImg ctxP progP) :=
    fun st h1 h2 => ⟨fnd, ctxP, progP, h1, by rw [List.take_length]; exact h2, Nat.le_refl _, rfl⟩
  obtain ⟨ds2, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, hds2⟩ := mapM_RE_P (fun st => dCtx st fnd ctx = some ctxP ∧
      dProg st prog = some progP)
    (fun hx h => ⟨dCtx_ext fnd hx _ _ h.1, dProg_ext hx _ _ h.2⟩)
    (fun e eP s₀ s' r hok hp hrun =>
      replaceFVars_spec _ _ e eP s₀ s' r hok ⟨hrel _ hp.1.1 hp.1.2, hp.2⟩ hrun)
    ds dsP s₀ s₁ ds2 hok ⟨⟨hctx, hprog⟩, hD⟩ h1
  obtain ⟨ty, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨p2, hty⟩ := replaceFVars_spec _ _ closed closedP s₁ s₂ ty p1.ok
    ⟨hrel _ (dCtx_ext fnd p1.ext _ _ hctx) (dProg_ext p1.ext _ _ hprog),
      denote_ext_pos' hcl p1.ext⟩ h3
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
  refine ⟨p1.trans p2, ?_⟩
  simp only [dCtorNf, denoteN_ext_pos' hname (p1.ext.trans p2.ext),
    denoteLs_ext_pos' hU (p1.ext.trans p2.ext), denoteEList_ext_pos' p2.ext _ _ ((denoteEList_eq_mapM_pos' ds2).trans hds2), hty]
  rfl

/-! ## The parameters' free-variable test and the walk stack -/

theorem closedAll_spec (h : Nat) (ds : List Handle) (dsP : List Expr) :
    PSpec σ (fun st => denoteEList st ds = some dsP)
      (ds.allM fun x => do
        let b ← fvarB coreWalkFuel x
        pure (decide (b ≤ h)))
      (RV (dsP.all fun x => decide (x.fvarB ≤ h))) := by
  intro s₀ s' r hok hd hrun
  exact allM_E_pstep_pos' (fun _ => True) (fun _ _ => trivial)
    (fun e eP s₀ s' b hok _ hd hrun => by
      obtain ⟨b0, s₁, h1, h2⟩ := AM.bind_ok hrun
      obtain ⟨p1, -, rfl⟩ := fvarB_pstep_pos' hok hd h1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨p1, rfl⟩)
    ds dsP s₀ s' r hok trivial hd hrun

theorem nestWalkStack_spec (ctx : Ind.NestCtx) (prog : List Ind.NestHole)
    (ds : List Handle) (dsP : List Expr) :
    PSpec σ (fun st => denoteEList st ds = some dsP)
      (Ind.nestWalkStack ctx prog ds)
      (RV (if (dsP.all fun x => decide (x.fvarB ≤ ctx.hiAt 0)) then [] else prog)) := by
  intro s₀ s' r hok hd hrun
  simp only [Ind.nestWalkStack] at hrun
  obtain ⟨b, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, hb⟩ := closedAll_spec (ctx.hiAt 0) ds dsP s₀ s₁ b hok hd h1
  simp only [RV] at hb
  subst hb
  by_cases hc : (dsP.all fun x => decide (x.fvarB ≤ ctx.hiAt 0)) = true
  · rw [ite_eq_left hc] at h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨p1, by simp only [RV, ite_eq_left hc]⟩
  · rw [ite_eq_right hc] at h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨p1, by simp only [RV, ite_eq_right hc]⟩

/-! ## Helpers of the walk -/

theorem anyM_pstep {α : Type} {f : α → AM σ Bool} {g : α → Bool}
    (P : α → Store → Prop)
    (hPx : ∀ {a : α} {st st' : Store}, Store.Ext st st' → P a st → P a st')
    (hf : ∀ (a : α) (s₀ s' : σ) (b : Bool), StateOK s₀ → P a (IndCtx.store s₀) →
      f a s₀ = .ok (b, s') → PStep s₀ s' ∧ b = g a) :
    ∀ (xs : List α) (s₀ s' : σ) (b : Bool), StateOK s₀ →
      (∀ a ∈ xs, P a (IndCtx.store s₀)) → xs.anyM f s₀ = .ok (b, s') →
      PStep s₀ s' ∧ b = xs.any g := by
  intro xs
  induction xs with
  | nil =>
    intro s₀ s' b hok _ hrun
    simp only [List.anyM] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons a as ih =>
    intro s₀ s' b hok hP hrun
    simp only [List.anyM] at hrun
    obtain ⟨c, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hc⟩ := hf a s₀ s1 c hok (hP a (by simp)) k1
    cases c with
    | true =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      refine ⟨p1, ?_⟩
      simp only [List.any_cons, ← hc, Bool.true_or]
    | false =>
      obtain ⟨p2, hb⟩ := ih s1 s' b p1.ok (fun x hx => hPx p1.ext (hP x (by simp [hx]))) z1
      refine ⟨p1.trans p2, ?_⟩
      simp only [List.any_cons, ← hc, Bool.false_or, hb]

/-! ### The walk's state, denoted -/

theorem dState_inv {st : Store} {ns : Ind.NestState} {nsP : ConLeche.NestState}
    (h : dState st ns = some nsP) :
    ns.keys.toList.mapM (dKey st) = some nsP.keys.toList ∧
      ns.active.mapM (dKey st) = some nsP.active ∧
      ns.ctorNfs.toList.mapM (dCtorNf st) = some nsP.ctorNfs.toList := by
  simp only [dState] at h
  cases h1 : ns.keys.toList.mapM (dKey st) with
  | none => rw [h1] at h; exact nomatch h
  | some a =>
  cases h2 : ns.active.mapM (dKey st) with
  | none => rw [h1, h2] at h; exact nomatch h
  | some b =>
  cases h3 : ns.ctorNfs.toList.mapM (dCtorNf st) with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some c =>
  rw [h1, h2, h3] at h
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
  subst h
  exact ⟨rfl, rfl, rfl⟩

theorem dState_mk {st : Store} {keys : Array Ind.NestKey} {active : List Ind.NestKey}
    {nfs : Array Ind.NestCtorNf} {keysP : Array ConLeche.NestKey}
    {activeP : List ConLeche.NestKey} {nfsP : Array ConLeche.NestCtorNf}
    (h1 : keys.toList.mapM (dKey st) = some keysP.toList)
    (h2 : active.mapM (dKey st) = some activeP)
    (h3 : nfs.toList.mapM (dCtorNf st) = some nfsP.toList) :
    dState st ⟨keys, active, nfs⟩ = some ⟨keysP, activeP, nfsP⟩ := by
  simp only [dState, h1, h2, h3, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Array.toArray_toList]

theorem dState_push {st : Store} {ns : Ind.NestState} {nsP : ConLeche.NestState}
    {nf : Ind.NestCtorNf} {nfP : ConLeche.NestCtorNf} (h : dState st ns = some nsP)
    (hn : dCtorNf st nf = some nfP) :
    dState st { ns with ctorNfs := ns.ctorNfs.push nf } =
      some { nsP with ctorNfs := nsP.ctorNfs.push nfP } := by
  obtain ⟨h1, h2, h3⟩ := dState_inv h
  exact dState_mk h1 h2 (by
    rw [Array.toList_push, Array.toList_push]
    exact mapM_option_append h3 (by simp [hn]))

@[expose] def dOut (st : Store) (o : List Ind.NestFieldKind × Handle) :
    Option (List ConLeche.NestFieldKind × Expr) :=
  (Store.decodeE st o.2).map (o.1.map kindOf, ·)

theorem dOut_ext : DExt dOut := by
  intro st st' hx o y h
  simp only [dOut, Option.map_eq_some_iff] at h ⊢
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, denote_ext_pos' he hx, rfl⟩

theorem dProg_append {st : Store} {prog G : List Ind.NestHole}
    {progP GP : List ConLeche.NestHole} (hp : dProg st prog = some progP)
    (hG : G.mapM (dHole st) = some GP) : dProg st (prog ++ G) = some (GP.reverse ++ progP) := by
  simp only [dProg, Option.map_eq_some_iff] at hp ⊢
  obtain ⟨a, ha, rfl⟩ := hp
  exact ⟨a ++ GP, mapM_option_append ha hG, by simp⟩

theorem dProg_length {st : Store} {prog : List Ind.NestHole}
    {progP : List ConLeche.NestHole} (hp : dProg st prog = some progP) :
    prog.length = progP.length := by
  simp only [dProg, Option.map_eq_some_iff] at hp
  obtain ⟨a, ha, rfl⟩ := hp
  rw [List.length_reverse, ConLeche.option_mapM_length ha]

theorem u4_kind (ks : List Ind.NestFieldKind) (i : Nat) :
    ((ks[i]?.map (· == Ind.NestFieldKind.ordinary)).getD true) =
      !((ks.map kindOf).getD i .ordinary != .ordinary) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ks[i]? with
  | none => rfl
  | some k => cases k <;> rfl

theorem frameHoles_run (hi : Nat) {f : (Handle × Handle) × Nat → AM σ Handle}
    (hf : ∀ c ty i, f ((c, ty), i) = internFVarE (hi + i) ty) :
    ∀ (grp : List (Handle × Handle)) (grpP : List (ConLeche.Name × Expr)) (k : Nat)
      (s₀ s' : σ) (r : List Handle), StateOK s₀ → dGrp (IndCtx.store s₀) grp = some grpP →
      (grp.zipIdx k).mapM f s₀ = .ok (r, s') →
      PStep s₀ s' ∧ denoteEList (IndCtx.store s') r =
        some ((grpP.zipIdx k).map fun p => Expr.fvar (hi + p.2) p.1.2) := by
  intro grp
  induction grp with
  | nil =>
    intro grpP k s₀ s' r hok hg hrun
    simp only [dGrp, List.mapM_nil, Option.pure_def, Option.some.injEq] at hg
    subst hg
    simp only [List.zipIdx_nil, List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons p grp ih =>
    intro grpP k s₀ s' r hok hg hrun
    simp only [dGrp, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hg
    cases hp : dGE (IndCtx.store s₀) p with
    | none => rw [hp] at hg; simp at hg
    | some y =>
    cases hgs : grp.mapM (dGE (IndCtx.store s₀)) with
    | none => rw [hp, hgs] at hg; simp at hg
    | some ys =>
    rw [hp, hgs] at hg
    simp only [Option.bind_some, Option.some.injEq] at hg
    subst hg
    obtain ⟨c, ty⟩ := p
    simp only [dGE, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
    obtain ⟨cP, hcP, tyP, htyP, rfl⟩ := hp
    simp only [List.zipIdx_cons, List.mapM_cons, hf] at hrun
    obtain ⟨h1, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hh1⟩ := internFVarE_run_pos' hok htyP k1
    obtain ⟨hs, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hhs⟩ := ih ys (k + 1) s₁ s₂ hs p1.ok (dGrp_ext p1.ext _ _ hgs) k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1.trans p2, ?_⟩
    simp only [List.zipIdx_cons, List.map_cons, denoteEList,
      denote_ext_pos' hh1 p2.ext, hhs]

theorem dKeys_grp {st : Store} {us : Handle} {usP : List Level} {ds : List Handle}
    {dsP : List Expr} (hus : Store.decodeLs st us = some usP)
    (hds : denoteEList st ds = some dsP) :
    ∀ {grp : List (Handle × Handle)} {grpP : List (ConLeche.Name × Expr)},
      dGrp st grp = some grpP →
      (grp.map fun (x : Handle × Handle) => (⟨x.1, us, ds⟩ : Ind.NestKey)).mapM (dKey st) =
        some (grpP.map fun p => (⟨p.1, usP, dsP⟩ : ConLeche.NestKey)) := by
  intro grp
  induction grp with
  | nil => intro grpP h; simp only [dGrp, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
           subst h; rfl
  | cons p grp ih =>
    intro grpP h
    simp only [dGrp, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hp : dGE st p with
    | none => rw [hp] at h; simp at h
    | some y =>
    cases hgs : grp.mapM (dGE st) with
    | none => rw [hp, hgs] at h; simp at h
    | some ys =>
    rw [hp, hgs] at h
    simp only [Option.bind_some, Option.some.injEq] at h
    subst h
    simp only [dGE, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
    obtain ⟨cP, hcP, tyP, htyP, rfl⟩ := hp
    have := ih hgs
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.pure_def, this,
      Option.bind_some]
    simp [dKey, hcP, hus, hds]

theorem frameEntries_run (b : Nat) {us : Handle} {usP : List Level} {ds : List Handle}
    {dsP : List Expr} {f : Handle × Handle → AM σ Ind.NestHole}
    (hf : ∀ c ty, f (c, ty) = (do
      let q ← Ind.piBinders Ind.coreWalkFuel ty
      pure ({ key := ⟨c, us, ds⟩, base := b, nIdx := q.1.length } : Ind.NestHole))) :
    ∀ (grp : List (Handle × Handle)) (grpP : List (ConLeche.Name × Expr)) (s₀ s' : σ)
      (r : List Ind.NestHole), StateOK s₀ → Store.decodeLs (IndCtx.store s₀) us = some usP →
      denoteEList (IndCtx.store s₀) ds = some dsP → dGrp (IndCtx.store s₀) grp = some grpP →
      grp.mapM f s₀ = .ok (r, s') →
      PStep s₀ s' ∧ r.mapM (dHole (IndCtx.store s')) = some (grpP.map fun p =>
        ({ key := ⟨p.1, usP, dsP⟩, base := b, nIdx := p.2.piBinders.1.length } :
          ConLeche.NestHole)) := by
  intro grp
  induction grp with
  | nil =>
    intro grpP s₀ s' r hok _ _ hg hrun
    simp only [dGrp, List.mapM_nil, Option.pure_def, Option.some.injEq] at hg
    subst hg
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons p grp ih =>
    intro grpP s₀ s' r hok hus hds hg hrun
    simp only [dGrp, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hg
    cases hp : dGE (IndCtx.store s₀) p with
    | none => rw [hp] at hg; simp at hg
    | some y =>
    cases hgs : grp.mapM (dGE (IndCtx.store s₀)) with
    | none => rw [hp, hgs] at hg; simp at hg
    | some ys =>
    rw [hp, hgs] at hg
    simp only [Option.bind_some, Option.some.injEq] at hg
    subst hg
    obtain ⟨c, ty⟩ := p
    simp only [dGE, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
    obtain ⟨cP, hcP, tyP, htyP, rfl⟩ := hp
    simp only [List.mapM_cons, hf] at hrun
    obtain ⟨h1, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨q, s₀', k0, z0⟩ := AM.bind_ok k1
    obtain ⟨p0, hq1, -⟩ := piBinders_spec _ ty tyP s₀ s₀' q hok htyP k0
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z0
    obtain ⟨hs, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hhs⟩ := ih ys _ s₂ hs p0.ok (denoteLs_ext_pos' hus p0.ext)
      (denoteEList_ext_pos' p0.ext _ _ hds) (dGrp_ext p0.ext _ _ hgs) k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p0.trans p2, ?_⟩
    have x := p0.ext.trans p2.ext
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.pure_def, hhs,
      Option.bind_some, denoteEList_length_pos' hq1]
    simp [dHole, dKey, denoteN_ext_pos' hcP x, denoteLs_ext_pos' hus x, denoteEList_ext_pos' x _ _ hds]

/-! ## The positivity function and the container frames -/

section Walk

variable {env : Env} {fe : EnvV}

def RPos (dep : Nat) (st : Store) (r : Ind.NestFieldKind × Handle × Ind.NestState)
    (v : ConLeche.NestFieldKind × Expr × ConLeche.NestState) : Prop :=
  v.1 = kindOf r.1 ∧ Store.decodeE st r.2.1 = some v.2.1 ∧ dState st r.2.2 = some v.2.2 ∧
    Expr.WScoped dep v.2.1

def NestPosSpec (env : Env) (fe : EnvV) (ctx : Ind.NestCtx)
    (ctxP : ConLeche.NestCtx) (fuel : Nat) : Prop :=
  ∀ (prog : List Ind.NestHole) (progP : List ConLeche.NestHole) (dep kb : Nat) (e : Handle)
    (eP : Expr) (ns : Ind.NestState) (nsP : ConLeche.NestState), Expr.WScoped dep eP →
    CSpecF σ Pf env fe (fun st => dCtx st env.find? ctx = some ctxP ∧
        dProg st prog = some progP ∧ Store.decodeE st e = some eP ∧ dState st ns = some nsP)
      (Ind.nestPos .verified fe ctx fuel prog dep kb e ns) (RPos dep)
      (ConLeche.nestPos (pureOps .verified) env ctxP fuel progP dep kb eP nsP)

/-- con-ron `nameNodup_spec`: the model's handle test is
con-leche's name test. -/
theorem nameNodup_spec_pos' {st : Store} (hwf : st.WF) :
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
        simp only [Ind.nameNodup, ConLeche.Name.nodup, contains_handle_eq_pos' hwf h1 h2,
          nameNodup_spec_pos' hwf as ys h2]

theorem nestFields_spec {ctx : Ind.NestCtx} {ctxP : ConLeche.NestCtx} {F : Nat}
    (hF : NestPosSpec (σ := σ) (Pf := Pf) env fe ctx ctxP F) (prog : List Ind.NestHole)
    (progP : List ConLeche.NestHole) (base : Nat) (err : ConLeche.CheckError) :
    ∀ (nF j : Nat) (cur : Handle) (curP : Expr) (ns : Ind.NestState)
      (nsP : ConLeche.NestState) (ks : List Ind.NestFieldKind)
      (nds : List Handle) (ndsP : List Expr),
      Expr.WScoped (base + j) curP →
      CSpecF σ Pf env fe (fun st => dCtx st env.find? ctx = some ctxP ∧
          dProg st prog = some progP ∧ Store.decodeE st cur = some curP ∧
          dState st ns = some nsP ∧ denoteEList st nds = some ndsP)
        (Ind.nestFields .verified fe ctx F prog base nF j cur ns ks nds)
        (fun st r v => r.1.map kindOf = ks.map kindOf ++ v.1 ∧
          denoteEList st r.2.1 = some (ndsP ++ v.2.1) ∧ Store.decodeE st r.2.2.1 = some v.2.2.1 ∧
          dState st r.2.2.2 = some v.2.2.2 ∧
          (∀ (i : Nat) (nd : Expr), v.2.1[i]? = some nd →
            Expr.WScoped (base + j + i) nd) ∧
          Expr.WScoped (base + j + v.2.1.length) v.2.2.1)
        (ConLeche.nestFields (ConLeche.nestPos (pureOps .verified) env ctxP F) progP base err
          nF j curP nsP) := by
  intro nF
  induction nF with
  | zero =>
    intro j cur curP ns nsP ks nds ndsP hw s₀ s' r hok hp hrun
    obtain ⟨-, -, hcur, hns, hnds⟩ := hp
    rw [Ind.nestFields] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨CoreStep.refl hok, ([], [], curP, nsP), ⟨by simp, by simpa using hnds, hcur, hns,
      fun _ _ h => by simp at h, by simpa using hw⟩, ?_⟩
    simp only [ConLeche.nestFields]
    exact FOk.pure _
  | succ nF ih =>
    intro j cur curP ns nsP ks nds ndsP hw s₀ s' r hok hp hrun
    obtain ⟨hctx, hprog, hcur, hns, hnds⟩ := hp
    rw [Ind.nestFields] at hrun
    dsimp only at hrun
    obtain ⟨tg, s₀', k0, hrun⟩ := AM.bind_ok hrun
    obtain ⟨hs0, rfl⟩ := tagOf_run_pos' hok.state.wf hcur k0
    subst s₀'
    cases curP with
    | forallE aP bP =>
      obtain ⟨a, b, hwv, -, -, ha, hb⟩ := decodeE_forallE_inv hcur
      rw [ite_eq_left (by rfl)] at hrun
      obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
      obtain ⟨hs1, rfl⟩ := viewBind_run_pos' hwv h1
      subst s₁
      simp only [Expr.WScoped] at hw
      dsimp only at h2
      obtain ⟨q, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨c2, v1, ⟨hk1, hnd1, hns1, hwnd⟩, hF1⟩ :=
        hF prog progP (base + j) 0 a aP ns nsP hw.1 s₀ s₂ q hok ⟨hctx, hprog, ha, hns⟩ h3
      obtain ⟨k, nd, ns2⟩ := q
      dsimp only at h4 hk1 hnd1 hns1
      obtain ⟨fv, s₃, h5, h6⟩ := AM.bind_ok h4
      obtain ⟨p3, hfv⟩ := internFVarE_run_pos' c2.ok.state (denote_ext_pos' ha c2.ext) h5
      obtain ⟨b2, s₄, h7, h8⟩ := AM.bind_ok h6
      have hb3 : Store.decodeE (IndCtx.store s₃) b = some bP := denote_ext_pos' hb (c2.ext.trans p3.ext)
      obtain ⟨p4, hb2⟩ := instantiate1Fast_run_pos' p3.ok hb3 hfv h7
      have c4 := c2.trans ((p3.trans p4).toCore c2.ok)
      have hx34 := p3.ext.trans p4.ext
      have hw' : Expr.WScoped (base + (j + 1)) (bP.instantiate1 (.fvar (base + j) aP)) := by
        rw [show base + (j + 1) = base + j + 1 by omega]
        exact Expr.WScoped.instantiate1 hw.1 0 hw.2
      obtain ⟨c5, v2, ⟨hks2, hnds2, hres2, hns2, hwnds2, hwres2⟩, hF2⟩ :=
        ih (j + 1) b2 _ ns2 v1.2.2 (ks ++ [k]) (nds ++ [nd]) (ndsP ++ [v1.2.1]) hw'
          s₄ s' r c4.ok
          ⟨dCtx_ext _ (c2.ext.trans hx34) _ _ hctx, dProg_ext (c2.ext.trans hx34) _ _ hprog,
            hb2, dState_ext hx34 _ _ hns1,
            denoteEList_snoc_pos' (denoteEList_ext_pos' (c2.ext.trans hx34) _ _ hnds)
              (denote_ext_pos' hnd1 hx34)⟩ h8
      refine ⟨c4.trans c5, (v1.1 :: v2.1, v1.2.1 :: v2.2.1, v2.2.2.1, v2.2.2.2),
        ⟨?_, ?_, hres2, hns2, ?_, ?_⟩, ?_⟩
      · rw [hks2, hk1]; simp
      · rw [hnds2]; simp
      · intro i x hx
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx; simpa using hwnd
        | succ i =>
          simp only [List.getElem?_cons_succ] at hx
          have := hwnds2 i x hx
          rwa [show base + (j + 1) + i = base + j + (i + 1) by omega] at this
      · simp only [List.length_cons]
        rw [show base + j + (v2.2.1.length + 1) = base + (j + 1) + v2.2.1.length by omega]
        exact hwres2
      · simp only [ConLeche.nestFields]
        exact FOk.bind hF1 (FOk.bind hF2 (FOk.pure _))
    | _ =>
      rw [ite_eq_right (by simp only [exprTag_pos']; decide)] at hrun
      exact absurd hrun (fun hc => AM.fail_ok hc)

end Walk

theorem dCtx_fields {st : Store} {fnd : ConLeche.Name → Option ConstantInfo}
    {c : Ind.NestCtx} {cP : ConLeche.NestCtx} (h : dCtx st fnd c = some cP) :
    denoteNList st c.names = some cP.names ∧ c.nP = cP.nP ∧ cP.find? = fnd ∧
      denoteEList st c.params = some cP.params ∧
      Store.decodeLs st c.lvls = some (cP.lps.map .param) ∧
      denoteNList st c.lps = some cP.lps := by
  obtain ⟨namesP, lpsP, paramsP, sortP, _, rfl, h1, h2, h3, h4, h5, _⟩ := dCtx_inv h
  exact ⟨h1, rfl, rfl, h3, h5, h2⟩

section Ctors

variable {env : Env} {fe : EnvV}

theorem dite_bind_AM {α β : Type} (b : Bool) (m : AM σ α) (a : α) (X : α → AM σ β) :
    (if _h : b = true then m >>= X else X a) = ((if b = true then m else pure a) >>= X) := by
  cases b <;> simp

theorem nestCtors_spec (henv : EnvWF env)
    {ctx : Ind.NestCtx} {ctxP : ConLeche.NestCtx} (root : Bool) (fuel : Nat)
    (rec : Expr → List ConLeche.NestHole → Nat → Nat → Expr → ConLeche.NestState →
      CheckM (ConLeche.NestFieldKind × Expr × ConLeche.NestState))
    (hrec : ∀ crestP, rec crestP =
      ConLeche.nestPos (pureOps .verified) env ctxP (if root then whnfWalkFuel crestP else fuel))
    (hps : ∀ crestP, NestPosSpec (σ := σ) (Pf := Pf) env fe ctx ctxP (if root then whnfWalkFuel crestP else fuel))
    (prog : List Ind.NestHole) (progP : List ConLeche.NestHole) (hi : Nat) (us : Handle)
    (usP : List Level) (ds : List Handle) (dsP : List Expr) (names : List Handle)
    (namesP : List ConLeche.Name) (holes : List Handle) (holesP : List Expr)
    (hds : ∀ d ∈ dsP, Expr.WScoped hi d) (hholes : ∀ x ∈ holesP, Expr.WScoped hi x)
    (hlen : namesP.length ≤ holesP.length) :
    ∀ (cs : List (CValH × Nat)) (csP : List (ConstantVal × Nat))
      (ns : Ind.NestState) (nsP : ConLeche.NestState)
      (outs : List (List Ind.NestFieldKind × Handle))
      (outsP : List (List ConLeche.NestFieldKind × Expr)),
      (∀ c ∈ csP, c.1.type.hasFvar = false) →
      CSpecF σ Pf env fe (fun st => dCtx st env.find? ctx = some ctxP ∧
          dProg st prog = some progP ∧ Store.decodeLs st us = some usP ∧
          denoteEList st ds = some dsP ∧
          denoteNList st names = some namesP ∧
          denoteEList st holes = some holesP ∧ dCtors st cs = some csP ∧
          dState st ns = some nsP ∧ outs.mapM (dOut st) = some outsP)
        (Ind.nestCtors .verified fe ctx root fuel prog hi us ds names holes cs ns outs)
        (fun st r v => r.1.mapM (dOut st) = some (outsP ++ v.1) ∧ dState st r.2 = some v.2 ∧
          ∀ o ∈ v.1, Expr.WScoped hi o.2)
        (ConLeche.nestCtors ctxP (pureOps .verified) env rec progP hi usP dsP namesP holesP csP
          nsP) := by
  intro cs
  induction cs with
  | nil =>
    intro csP ns nsP outs outsP hcs s₀ s' r hok hp hrun
    obtain ⟨-, -, -, -, -, -, hcs', hns, houts⟩ := hp
    simp only [dCtors, List.mapM_nil, Option.pure_def, Option.some.injEq] at hcs'
    subst hcs'
    rw [Ind.nestCtors] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨CoreStep.refl hok, ([], nsP), ⟨by simpa using houts, hns, fun _ h => nomatch h⟩, ?_⟩
    simp only [ConLeche.nestCtors]
    exact FOk.pure _
  | cons c cs ih =>
    intro csP ns nsP outs outsP hcs s₀ s' r hok hp hrun
    obtain ⟨hctx, hprog, hus, hds', hnames, hholes', hcs', hns, houts⟩ := hp
    obtain ⟨cv, nF⟩ := c
    simp only [dCtors, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hcs'
    cases hc1 : dCtor (IndCtx.store s₀) (cv, nF) with
    | none => rw [hc1] at hcs'; simp at hcs'
    | some cP =>
    cases hcs1 : cs.mapM (dCtor (IndCtx.store s₀)) with
    | none => rw [hc1, hcs1] at hcs'; simp at hcs'
    | some csP' =>
    rw [hc1, hcs1] at hcs'
    simp only [Option.bind_some, Option.some.injEq] at hcs'
    subst hcs'
    simp only [dCtor, Option.map_eq_some_iff] at hc1
    obtain ⟨cvP, hcvP, rfl⟩ := hc1
    obtain ⟨hcvn, hcvl, hcvt⟩ := decCV_inv_pos' hcvP
    obtain ⟨hcnames, hcnP, -, -, -, -⟩ := dCtx_fields hctx
    have hcl : cvP.type.hasFvar = false := hcs _ List.mem_cons_self
    rw [Ind.nestCtors] at hrun
    dsimp only at hrun
    have hnod := nameNodup_spec_pos' hok.state.wf _ _ hcvl
    by_cases hn : (!nameNodup cv.levelParams) = true
    · rw [ite_eq_left hn] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
    rw [ite_eq_right hn] at hrun
    have hnod' : ConLeche.Name.nodup cvP.levelParams = true := by
      rw [← hnod]; simpa [CValH.levelParams] using hn
    obtain ⟨cty, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨c1, hcty⟩ := instLPFast_cstep_pos' hok hcvl hus hcvt h1
    obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨p2, ho⟩ := nestCrest_spec names namesP us usP ds dsP holes holesP cty _ s₁ s₂ o
      c1.ok.state ⟨denoteNListE_ext_pos' c1.ext _ _ hnames, denoteLs_ext_pos' hus c1.ext,
        denoteEList_ext_pos' c1.ext _ _ hds', denoteEList_ext_pos' c1.ext _ _ hholes', hcty⟩ h3
    have c2 := c1.trans (p2.toCore c1.ok)
    cases o with
    | none => exact absurd h4 (fun hc => AM.fail_ok hc)
    | some crest =>
    obtain ⟨crestP, hcrestP, hcrest⟩ := ho
    dsimp only at h4
    have hwc : Expr.WScoped hi crestP :=
      WScoped_nestCrest (by rw [Expr.hasFvar_instantiateLevelParams]; exact hcl) hlen
        (fun x hx => (List.mem_append.mp hx).elim (hds x) (hholes x)) hcrestP
    obtain ⟨ty, s₃, h5, h6⟩ := AM.bind_ok h4
    obtain ⟨c3, tyP, hty, hwty, hFty⟩ := infer_crun_pos' henv c2.ok hcrest hwc h5
    obtain ⟨u, s₄, h7, h8⟩ := AM.bind_ok h6
    obtain ⟨c4, uP, hu, hFu⟩ := ensureSort_crun_pos' henv c3.ok hty hwty h7
    have c14 := c2.trans (c3.trans c4)
    rw [dite_bind_AM] at h8
    obtain ⟨fc, s₄', h9, h9a⟩ := AM.bind_ok h8
    have hcr4 : Store.decodeE (IndCtx.store s₄) crest = some crestP := denote_ext_pos' hcrest (c3.ext.trans c4.ext)
    have hfld : PStep s₄ s₄' ∧ fc = (if root then whnfWalkFuel crestP else fuel) := by
      cases root with
      | true =>
        simp only [↓reduceIte] at h9
        obtain ⟨p, hfc⟩ := whnfWalkFuel_spec crest crestP s₄ s₄' fc c4.ok.state hcr4 h9
        exact ⟨p, by simpa using hfc⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h9
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h9
        exact ⟨PStep.refl c4.ok.state, by simp⟩
    obtain ⟨p4', hfc⟩ := hfld
    subst hfc
    obtain ⟨q, s₅, h9', h10⟩ := AM.bind_ok h9a
    have c4' := c14.trans (p4'.toCore c14.ok)
    have hx04 := c14.ext.trans p4'.ext
    obtain ⟨c5, vf, ⟨hks, hnds, hcur, hns2, hwnds, hwcur⟩, hFf⟩ :=
      nestFields_spec (hps crestP) prog progP hi
        (.invalid "nested positivity: invalid nested inductive datatype, its constructor type does not bind its fields (official: ill-formed constructor)")
        nF 0 crest crestP ns nsP [] [] [] (by simpa using hwc) s₄' s₅ q c4'.ok
        ⟨dCtx_ext _ hx04 _ _ hctx, dProg_ext hx04 _ _ hprog, denote_ext_pos' hcr4 p4'.ext,
          dState_ext hx04 _ _ hns, rfl⟩ h9'
    obtain ⟨ks, nds, cur, ns2⟩ := q
    simp only [List.map_nil, List.nil_append] at hks hnds
    dsimp only at h10 hks hnds hcur hns2
    obtain ⟨closed, s₆, h11, h12⟩ := AM.bind_ok h10
    obtain ⟨p6, hclosed⟩ := closeTelescope_spec nds vf.2.1 hi cur vf.2.2.1 s₅ s₆ closed
      c5.ok.state ⟨hnds, hcur⟩ h11
    obtain ⟨u4, s₇, h13, h14⟩ := AM.bind_ok h12
    obtain ⟨p7, hu4⟩ := anyM_pstep (fun _ st => Store.decodeE st closed =
        some (ConLeche.closeTelescope vf.2.1 hi vf.2.2.1))
      (g := fun i => vf.1.getD i .ordinary != .ordinary &&
        ConLeche.structUsedLater (ConLeche.closeTelescope vf.2.1 hi vf.2.2.1) 0 i)
      (fun hx h => denote_ext_pos' h hx)
      (fun i s₀ s' b hok' hq hrun' => by
        rw [u4_kind, hks] at hrun'
        cases hkd : (vf.1.getD i .ordinary != .ordinary) with
        | true =>
          rw [hkd] at hrun'
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun'
          obtain ⟨p, hb⟩ := structUsedLater_spec closed _ 0 i s₀ s' b hok' hq hrun'
          exact ⟨p, by simp only [RV] at hb; rw [hb, Bool.true_and]⟩
        | false =>
          rw [hkd] at hrun'
          simp only [Bool.not_false, ↓reduceIte] at hrun'
          obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun'
          exact ⟨PStep.refl hok', by rw [Bool.false_and]⟩)
      (List.range nF) s₆ s₇ u4 p6.ok (fun _ _ => hclosed) h13
    cases u4 with
    | true => simp only [↓reduceIte] at h14; exact absurd h14 (fun hc => AM.fail_ok hc)
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h14
    have hx57 := p6.ext.trans p7.ext
    have hcur7 : Store.decodeE (IndCtx.store s₇) cur = some vf.2.2.1 := denote_ext_pos' hcur hx57
    obtain ⟨rh, s₈, h15, h16⟩ := AM.bind_ok h14
    obtain ⟨p8, hrh⟩ := nestResHead_spec cur vf.2.2.1 s₇ s₈ rh p7.ok hcur7 h15
    simp only [RV] at hrh
    cases rh with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.not_false] at h16
      exact absurd h16 (fun hc => AM.fail_ok hc)
    | true =>
    simp only [↓reduceIte] at h16
    obtain ⟨args, s₉, h17, h18⟩ := AM.bind_ok h16
    obtain ⟨hs9, hargs⟩ := getAppArgs_run_pos' _ p8.ok (denote_ext_pos' hcur7 p8.ext) h17
    rw [hs9] at h18
    obtain ⟨occ, s₁₀, h19, h20⟩ := AM.bind_ok h18
    have hx08 := c4'.ext.trans (c5.ext.trans (hx57.trans p8.ext))
    obtain ⟨p10, hocc⟩ := anyM_E_pstep_pos' (fun st => denoteNList st ctx.names =
        some ctxP.names)
      (fun hx h => denoteNListE_ext_pos' hx _ _ h)
      (fun e eP s₀ s' b hok' hq hd hrun' =>
        nestOcc_spec ctx.names ctxP.names ctx.nP hi e eP s₀ s' b hok' ⟨hq, hd⟩ hrun')
      args _ s₈ s₁₀ occ p8.ok (denoteNListE_ext_pos' hx08 _ _ hcnames) hargs h19
    simp only [pure_bind] at h20
    cases occ with
    | true => simp only [Bool.not_true, Bool.not_false, ↓reduceIte] at h20
              exact absurd h20 (fun hc => AM.fail_ok hc)
    | false =>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h20
    have hx010 := hx08.trans p10.ext
    have hx510 := hx57.trans (p8.ext.trans p10.ext)
    obtain ⟨nf, s₁₁, h21, h22⟩ := AM.bind_ok h20
    have c10 := c4'.trans (c5.trans ((p6.trans (p7.trans (p8.trans p10))).toCore c5.ok))
    obtain ⟨p11, hnf⟩ := nestCtorNf_spec ctx prog us ds cv closed env.find? ctxP progP usP dsP
      cvP (ConLeche.closeTelescope vf.2.1 hi vf.2.2.1) s₁₀ s₁₁ nf c10.ok.state
      ⟨dCtx_ext _ hx010 _ _ hctx, dProg_ext hx010 _ _ hprog, denoteLs_ext_pos' hus hx010,
        denoteEList_ext_pos' hx010 _ _ hds', denoteCV_ext_pos' hcvP hx010,
        denote_ext_pos' hclosed (p7.ext.trans (p8.ext.trans p10.ext))⟩ h21
    have c11 := c10.trans (p11.toCore c10.ok)
    have hx511 := hx510.trans p11.ext
    have hx011 := hx010.trans p11.ext
    have hwN : Expr.WScoped hi (ConLeche.closeTelescope vf.2.1 hi vf.2.2.1) :=
      ConLeche.closeTelescope_wscoped vf.2.1 hi vf.2.2.1
        (fun k nd => by simpa using hwnds k nd) (by simpa using hwcur)
    obtain ⟨c12, vr, ⟨hvr1, hvr2, hvr3⟩, hFr⟩ := ih csP' _
      ({ keys := vf.2.2.2.keys, active := vf.2.2.2.active, ctorNfs := vf.2.2.2.ctorNfs.push (ConLeche.nestCtorNf ctxP progP hi usP dsP cvP vf.2.1 vf.2.2.1) } : ConLeche.NestState)
      (outs ++ [(ks, closed)]) (outsP ++ [(vf.1, ConLeche.closeTelescope vf.2.1 hi vf.2.2.1)])
      (fun c hc => hcs c (List.mem_cons_of_mem _ hc)) s₁₁ s' r c11.ok
      ⟨dCtx_ext _ hx011 _ _ hctx, dProg_ext hx011 _ _ hprog, denoteLs_ext_pos' hus hx011,
        denoteEList_ext_pos' hx011 _ _ hds', denoteNListE_ext_pos' hx011 _ _ hnames,
        denoteEList_ext_pos' hx011 _ _ hholes', dCtors_ext hx011 _ _ hcs1,
        dState_push (dState_ext hx511 _ _ hns2) hnf,
        mapM_option_append (dOut_ext.list hx011 _ _ houts)
          (by simp [dOut, denote_ext_pos' hclosed (p7.ext.trans (p8.ext.trans (p10.ext.trans
            p11.ext))), hks])⟩ h22
    refine ⟨c11.trans c12, ((vf.1, ConLeche.closeTelescope vf.2.1 hi vf.2.2.1) :: vr.1, vr.2),
      ⟨by rw [hvr1]; simp, hvr2, fun o ho => ?_⟩, ?_⟩
    · rcases List.mem_cons.mp ho with rfl | ho
      · exact hwN
      · exact hvr3 o ho
    · have hu4' : ((List.range nF).any fun i => vf.1.getD i .ordinary != .ordinary &&
          ConLeche.structUsedLater (ConLeche.closeTelescope vf.2.1 hi vf.2.2.1) 0 i) = false :=
        hu4.symm
      have hres' : (ConLeche.nestResHead vf.2.2.1 &&
          vf.2.2.1.getAppArgs.all fun x => !Expr.nestOcc ctxP.names ctxP.nP hi x) = true := by
        rw [← hrh, ← List.not_any_eq_all_not, ← hcnP, ← hocc]; rfl
      simp only [ConLeche.nestCtors, ite_eq_left hnod', hcrestP]
      refine FOk.bind FOk.unwrapOr ?_
      refine FOk.bind hFty ?_
      refine FOk.bind hFu ?_
      rw [hrec crestP]
      refine FOk.bind hFf ?_
      simp only [hu4', hres', Bool.false_eq_true, ↓reduceIte]
      exact FOk.bind hFr (FOk.pure _)

end Ctors

section Frame

variable {env : Env} {fe : EnvV}

theorem nestFrameSorts_specF (henv : EnvWF env)
    (sort : Handle) (sortP : Level) (hi : Nat) :
    ∀ (cs : List (CValH × Nat)) (csP : List (ConstantVal × Nat))
      (os : List (List Ind.NestFieldKind × Handle)) (osP : List (List ConLeche.NestFieldKind × Expr)),
    (∀ o ∈ osP, Expr.WScoped hi o.2) →
    CSpecF σ Pf env fe
      (fun st => Store.decodeL st sort = some sortP ∧ dCtors st cs = some csP ∧
        os.mapM (dOut st) = some osP)
      (Ind.nestFrameSorts .verified fe sort hi cs os) (fun _ _ _ => True)
      (ConLeche.nestFrameSorts (pureOps .verified) env sortP hi csP osP) := by
  intro cs
  induction cs with
  | nil =>
    intro csP os osP _ s₀ s' r hok hpre hrun
    obtain ⟨-, hcs, -⟩ := hpre
    simp only [dCtors, List.mapM_nil, Option.pure_def, Option.some.injEq] at hcs
    subst hcs
    simp only [Ind.nestFrameSorts] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, (), trivial, by
      simp only [ConLeche.nestFrameSorts]; exact FOk.pure ()⟩
  | cons c cs ih =>
    intro csP os osP hws s₀ s' r hok hpre hrun
    obtain ⟨hsort, hcs, hos⟩ := hpre
    obtain ⟨cP, csP', rfl, hc, hcs'⟩ := mapM_option_cons_inv hcs
    cases os with
    | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hos
      subst hos
      simp only [Ind.nestFrameSorts] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨CoreStep.refl hok, (), trivial, by
        simp only [ConLeche.nestFrameSorts]; exact FOk.pure ()⟩
    | cons o os =>
    obtain ⟨oP, osP', rfl, ho, hos'⟩ := mapM_option_cons_inv hos
    obtain ⟨cv, hcv, rfl⟩ : ∃ cv, Store.decCV (IndCtx.store s₀) c.1 = some cv ∧ cP = (cv, c.2) := by
      simp only [dCtor, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, rfl⟩ := hc
      exact ⟨x, hx, rfl⟩
    obtain ⟨tyN, htyN, rfl⟩ : ∃ tyN, Store.decodeE (IndCtx.store s₀) o.2 = some tyN ∧ oP = (o.1.map kindOf, tyN) := by
      simp only [dOut, Option.map_eq_some_iff] at ho
      obtain ⟨x, hx, rfl⟩ := ho
      exact ⟨x, hx, rfl⟩
    have hW : Expr.WScoped hi tyN := hws _ List.mem_cons_self
    simp only [Ind.nestFrameSorts] at hrun
    obtain ⟨oq, s₂, k2, z3⟩ := AM.bind_ok hrun
    obtain ⟨p2, hoq⟩ := openPisAtFvarsF_run_pos' hok.state htyN k2
    obtain ⟨xq, s₃, k3, z4⟩ := AM.bind_ok z3
    obtain ⟨rfl, hs3⟩ := unwrapOr_ok k3
    subst s₃
    obtain ⟨fvs, rest⟩ := xq
    obtain ⟨xsP, xP, hxq, hxs, -⟩ := denoteOpen_some_inv_pos' hoq
    have c2 := p2.toCore hok
    obtain ⟨u5, s₅, k5, z5⟩ := AM.bind_ok z4
    have hfvsc := openers_typeD_WScoped hxq hW
    obtain ⟨c5, _, -, fk5⟩ := checkStructFieldSortsI_specF fe henv false false sort
      sortP hi fvs [] xsP [] c.2 hfvsc s₂ s₅ u5 c2.ok
      ⟨denoteL_ext_pos' hsort c2.ext, hxs, rfl⟩ k5
    have c25 := c2.trans c5
    obtain ⟨c6, _, -, fk6⟩ := ih csP' os osP' (fun y hy => hws y (List.mem_cons_of_mem _ hy))
      s₅ s' r c5.ok ⟨denoteL_ext_pos' hsort c25.ext, dCtors_ext c25.ext _ _ hcs',
        dOut_ext.list c25.ext _ _ hos'⟩ z5
    refine ⟨c25.trans c6, (), trivial, ?_⟩
    unfold ConLeche.nestFrameSorts
    simp only [hxq]
    exact FOk.bind FOk.unwrapOr (FOk.bind fk5 fk6)

theorem mapIdx_blind {α β : Type} (f : α → β) (l : List α) :
    l.mapIdx (fun _ a => f a) = l.map f := by
  apply List.ext_getElem <;> simp

theorem nestFrame_eq (mode : CheckMode) (fe : EnvV) (ctx : Ind.NestCtx) (fuel : Nat)
    (prog : List Ind.NestHole) (hi : Nat) (us : Handle) (ds : List Handle) (nPc : Nat)
    (grp : List (Handle × Handle)) (ns : Ind.NestState) :
    Ind.nestFrame (σ := σ) mode fe ctx fuel prog hi us ds nPc grp ns = (do
      Ind.familyKeyChecks mode fe hi us ds (grp.map (·.1))
      let fr ← grp.mapM fun (x : Handle × Handle) => (do
        let q ← Ind.piBinders Ind.coreWalkFuel x.2
        pure ({ key := ⟨x.1, us, ds⟩, base := hi, nIdx := q.1.length } : Ind.NestHole))
      let prog2 := prog ++ fr
      let names := grp.map (·.1)
      let ctors ← Ind.nestGroupCtors fe nPc names []
      let holes ← grp.zipIdx.mapM fun ((_, ty), i) => internFVarE (hi + i) ty
      let (outs, ns2) ← Ind.nestCtors mode fe ctx false fuel prog2 (hi + grp.length) us ds
        names holes ctors ns []
      if ctx.bound then Ind.nestFrameSorts mode fe ctx.sort (hi + grp.length) ctors outs
      pure ns2) := by
  rw [Ind.nestFrame.eq_def]

theorem nestFrame_spec (henv : EnvWF env)
    {ctx : Ind.NestCtx} {ctxP : ConLeche.NestCtx} (hc : NestCtxOk ctxP) {fuel : Nat}
    (ih : NestPosSpec (σ := σ) (Pf := Pf) env fe ctx ctxP fuel)
    (prog : List Ind.NestHole) (progP : List ConLeche.NestHole) (hi : Nat) (us : Handle)
    (usP : List Level) (ds : List Handle) (dsP : List Expr) (nPc : Nat)
    (grp : List (Handle × Handle)) (grpP : List (ConLeche.Name × Expr)) (ns : Ind.NestState)
    (nsP : ConLeche.NestState)
    (hds : ∀ d ∈ dsP, Expr.WScoped hi d) (hg : ∀ x ∈ grpP, Expr.WScoped hi x.2) :
    CSpecF σ Pf env fe (fun st => dCtx st env.find? ctx = some ctxP ∧
        dProg st prog = some progP ∧ Store.decodeLs st us = some usP ∧
        denoteEList st ds = some dsP ∧ dGrp st grp = some grpP ∧
        dState st ns = some nsP)
      (Ind.nestFrame .verified fe ctx fuel prog hi us ds nPc grp ns)
      (fun st r v => dState st r = some v)
      (ConLeche.nestFrame ctxP (pureOps .verified) env (ConLeche.nestPos (pureOps .verified) env ctxP fuel)
        progP hi usP dsP nPc grpP nsP) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hctx, hprog, hus, hds', hgrp, hns⟩ := hp
  obtain ⟨-, -, hfind, -, -, -⟩ := dCtx_fields hctx
  rw [nestFrame_eq] at hrun
  obtain ⟨u3, s₃, h3, h4⟩ := AM.bind_ok hrun
  obtain ⟨c3, _, _, hFty⟩ := familyKeyChecks_specF henv hi us usP ds dsP hds
    (grp.map (·.1)) (grpP.map (·.1)) _ s₃ u3 hok ⟨dGrp_names hgrp, hus, hds'⟩ h3
  obtain ⟨fr, s₄, h7, h8⟩ := AM.bind_ok h4
  obtain ⟨p4, hfr⟩ := frameEntries_run hi (fun c ty => rfl) grp grpP s₃ s₄ fr c3.ok.state
    (denoteLs_ext_pos' hus c3.ext) (denoteEList_ext_pos' c3.ext _ _ hds') (dGrp_ext c3.ext _ _ hgrp) h7
  have c4 := p4.toCore c3.ok
  dsimp only at h8
  obtain ⟨ctors, s₅, h9, h10⟩ := AM.bind_ok h8
  have hx04 : Store.Ext (IndCtx.store s₀) (IndCtx.store s₄) := c3.ext.trans c4.ext
  have hgrp4 := dGrp_ext hx04 _ _ hgrp
  obtain ⟨p5, vc, hvc, hFc, hvcl⟩ := nestGroupCtors_spec ctxP hfind hc nPc _ _ [] []
    s₄ s₅ ctors c4.ok.state ⟨(hI (σ := σ)).view c4.ok.kok, dGrp_names hgrp4, rfl⟩ h9
  simp only [List.nil_append] at hvc
  obtain ⟨holes, s₆, h11, h12⟩ := AM.bind_ok h10
  obtain ⟨p6, hholes⟩ := frameHoles_run hi (fun c ty i => rfl) grp grpP 0 s₅ s₆ holes p5.ok
    (dGrp_ext p5.ext _ _ hgrp4) h11
  have hholesEq : ((grpP.zipIdx 0).map fun p => Expr.fvar (hi + p.2) p.1.2) =
      grpP.mapIdx (fun i (x : ConLeche.Name × Expr) => Expr.fvar (hi + i) x.2) := by
    rw [List.mapIdx_eq_zipIdx_map]
  rw [hholesEq] at hholes
  obtain ⟨q, s₇, h13, h14⟩ := AM.bind_ok h12
  have hlenG : grp.length = grpP.length := (ConLeche.option_mapM_length hgrp).symm
  rw [hlenG] at h13
  have hx06 := hx04.trans (p5.ext.trans p6.ext)
  have c6 := c3.trans (c4.trans ((p5.trans p6).toCore c4.ok))
  have hprog2 : dProg (IndCtx.store s₆) (prog ++ fr) =
      some ((grpP.mapIdx fun _ (x : ConLeche.Name × Expr) =>
        ({ key := ⟨x.1, usP, dsP⟩, base := hi, nIdx := x.2.piBinders.1.length } :
          ConLeche.NestHole)).reverse ++ progP) := by
    rw [mapIdx_blind (fun (x : ConLeche.Name × Expr) =>
      ({ key := ⟨x.1, usP, dsP⟩, base := hi, nIdx := x.2.piBinders.1.length } :
        ConLeche.NestHole))]
    exact dProg_append (dProg_ext hx06 _ _ hprog)
      (dHole_ext.list (p5.ext.trans p6.ext) _ _ hfr)
  obtain ⟨c7, v, ⟨hv1, hv2, hv3⟩, hFv⟩ := nestCtors_spec henv false fuel
    (fun _ => ConLeche.nestPos (pureOps .verified) env ctxP fuel) (fun _ => by simp)
    (fun _ => by simpa using ih) _ _ (hi + grpP.length) us usP ds dsP _ _ holes _
    (fun d hd => Expr.WScoped.mono (Nat.le_add_right _ _) (hds d hd))
    (Cached.frameHoles_wscoped hg) (by simp [Cached.frameHoles]) ctors vc ns nsP [] [] hvcl s₆ s₇ q c6.ok
    ⟨dCtx_ext _ hx06 _ _ hctx, hprog2, denoteLs_ext_pos' hus hx06, denoteEList_ext_pos' hx06 _ _ hds',
      dGrp_names (dGrp_ext (p5.ext.trans p6.ext) _ _ hgrp4), hholes,
      dCtors_ext p6.ext _ _ hvc, dState_ext hx06 _ _ hns, rfl⟩ h13
  obtain ⟨o, ns2⟩ := q
  dsimp only at h14 hv1 hv2
  have c67 := c6.trans c7
  have hbound : ctx.bound = ctxP.bound := by
    obtain ⟨_, _, _, _, _, hceq, -⟩ := dCtx_inv hctx
    rw [hceq]
  cases hb : ctxP.bound with
  | false =>
    rw [hbound, hb] at h14
    obtain ⟨rfl, rfl⟩ := AM.pure_ok (AM.pure_bind_ok h14)
    refine ⟨c67, v.2, hv2, ?_⟩
    simp only [ConLeche.nestFrame, hfind, hb]
    exact FOk.bind hFty (FOk.bind hFc (FOk.bind hFv (FOk.pure _)))
  | true =>
    rw [hbound, hb] at h14
    obtain ⟨u8, s₈, k8, z8⟩ := AM.bind_ok h14
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z8
    have hsort : Store.decodeL (IndCtx.store s₇) ctx.sort = some ctxP.sort := by
      obtain ⟨_, _, _, _, _, hceq, -, -, -, hs, -⟩ := dCtx_inv (dCtx_ext _ (hx06.trans c7.ext) _ _ hctx)
      rw [hceq]; exact hs
    obtain ⟨c8, _, -, hF8⟩ := nestFrameSorts_specF henv ctx.sort ctxP.sort
      (hi + grpP.length) ctors vc o v.1 hv3 s₇ _ u8 c7.ok
      ⟨hsort, dCtors_ext (p6.ext.trans c7.ext) _ _ hvc, by simpa using hv1⟩ (by rw [hlenG] at k8; exact k8)
    refine ⟨c67.trans c8, v.2, dState_ext c8.ext _ _ hv2, ?_⟩
    simp only [ConLeche.nestFrame, hfind, hb]
    exact FOk.bind hFty (FOk.bind hFc (FOk.bind hFv (FOk.seq hF8 (FOk.pure _))))

end Frame

section Cont

variable {env : Env} {fe : EnvV}

theorem nestContNew_spec (henv : EnvWF env)
    {ctx : Ind.NestCtx} {ctxP : ConLeche.NestCtx} (hc : NestCtxOk ctxP) {fuel : Nat}
    (ih : NestPosSpec (σ := σ) (Pf := Pf) env fe ctx ctxP fuel)
    (prog : List Ind.NestHole) (progP : List ConLeche.NestHole) (kb : Nat) (n : Handle)
    (nP : ConLeche.Name) (us : Handle) (usP : List Level) (ds : List Handle) (dsP : List Expr)
    (nPc : Nat) (cty : Handle) (ctyP : Expr) (ns : Ind.NestState) (nsP : ConLeche.NestState)
    (hds : ∀ d ∈ dsP, Expr.WScoped (ctxP.hiAt progP.length) d)
    (hni : ∀ d, (∀ y ∈ dsP, Expr.WScoped d y) → Expr.WScoped d ctyP) :
    CSpecF σ Pf env fe (fun st => dCtx st env.find? ctx = some ctxP ∧
        dProg st prog = some progP ∧ Store.decodeN st n = some nP ∧
        Store.decodeLs st us = some usP ∧ denoteEList st ds = some dsP ∧
        Store.decodeE st cty = some ctyP ∧ dState st ns = some nsP)
      (Ind.nestContNew .verified fe ctx fuel prog kb n us ds nPc cty ns)
      (fun st r v => v.1 = kindOf r.1 ∧ dState st r.2 = some v.2)
      (ConLeche.nestContNew ctxP (pureOps .verified) env
        (ConLeche.nestPos (pureOps .verified) env ctxP fuel) progP kb nP usP dsP nPc ctyP nsP) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hctx, hprog, hn, hus, hds', hcty, hns⟩ := hp
  obtain ⟨-, -, hfind, -, -, -⟩ := dCtx_fields hctx
  rw [Ind.nestContNew.eq_def] at hrun
  obtain ⟨wp, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, hwp⟩ := nestWalkStack_spec ctx prog ds dsP s₀ s₁ wp hok.state hds' h1
  simp only [RV, hiAt_eq hctx] at hwp
  have hwpP : dProg (IndCtx.store s₀) wp = some (ConLeche.nestWalkStack ctxP progP dsP) := by
    rw [hwp]; simp only [ConLeche.nestWalkStack]
    split
    · rfl
    · exact hprog
  have hwpl : wp.length = (ConLeche.nestWalkStack ctxP progP dsP).length :=
    dProg_length hwpP
  have hdsw : ∀ d ∈ dsP,
      Expr.WScoped (ctxP.hiAt (ConLeche.nestWalkStack ctxP progP dsP).length) d := by
    unfold ConLeche.nestWalkStack; split
    · rename_i hfree
      intro x hx
      exact ConLeche.WScoped.of_fvarsBelow (hds x hx)
        (Expr.fvarB_le (by simpa using List.all_eq_true.mp hfree x hx))
    · exact hds
  have c1 := p1.toCore hok
  obtain ⟨mates, s₁', h3m, h2⟩ := AM.bind_ok h2
  obtain ⟨mr, hmr, hmates⟩ := nestFrameMates_rel c1.ok.state
    ⟨(hI (σ := σ)).view c1.ok.kok, _, _, _, c1.ok.kok, rfl⟩ ctxP hfind (denoteN_ext_pos' hn p1.ext)
  have hmeq := hmr.symm.trans h3m
  simp only [Except.ok.injEq, Prod.mk.injEq] at hmeq
  obtain ⟨rfl, hs1'⟩ := hmeq
  subst hs1'
  dsimp only at h2
  obtain ⟨grp, s₂, h3, h4⟩ := AM.bind_ok h2
  rw [hiAt_eq (dCtx_ext _ p1.ext _ _ hctx), hwpl] at h3
  obtain ⟨c2, grpV, ⟨hgrp, hgs⟩, hFg⟩ := nestGrowGroup_spec henv hc ctx _ us usP ds dsP _ _
    [(n, cty)] [(nP, ctyP)]
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hni)
    s₁ s₂ grp c1.ok ⟨dCtx_ext _ p1.ext _ _ hctx, denoteLs_ext_pos' hus p1.ext,
      denoteEList_ext_pos' p1.ext _ _ hds', hmates,
      by simp [dGrp, dGE, denoteN_ext_pos' hn p1.ext, denote_ext_pos' hcty p1.ext]⟩ h3
  have hx02 := p1.ext.trans c2.ext
  obtain ⟨hk1, hk2, hk3⟩ := dState_inv (dState_ext hx02 _ _ hns)
  obtain ⟨ns2, s₃, h5, h6⟩ := AM.bind_ok h4
  rw [hiAt_eq (dCtx_ext _ hx02 _ _ hctx), hwpl] at h5
  have c12 := c1.trans c2
  obtain ⟨c3, nsP2, hns2, hFf⟩ := nestFrame_spec henv hc ih wp _ _ us usP ds dsP nPc grp
    grpV _ (ConLeche.NestState.mk nsP.keys
      (grpV.map (fun p => (⟨p.1, usP, dsP⟩ : ConLeche.NestKey)) ++ nsP.active) nsP.ctorNfs)
    hdsw (fun x hx => hgs x hx _ hdsw) s₂ s₃ ns2 c12.ok
    ⟨dCtx_ext _ hx02 _ _ hctx, dProg_ext hx02 _ _ hwpP, denoteLs_ext_pos' hus hx02,
      denoteEList_ext_pos' hx02 _ _ hds', hgrp,
      dState_mk hk1 (mapM_option_append (dKeys_grp (denoteLs_ext_pos' hus hx02)
        (denoteEList_ext_pos' hx02 _ _ hds') hgrp) hk2) hk3⟩ h5
  obtain ⟨closed, s₄, h7, h8⟩ := AM.bind_ok h6
  have hx03 := hx02.trans c3.ext
  obtain ⟨p4, hcl⟩ := closedAll_spec (ctx.hiAt 0) ds dsP s₃ s₄ closed c3.ok.state
    (denoteEList_ext_pos' hx03 _ _ hds') h7
  simp only [RV, hiAt_eq hctx] at hcl
  subst hcl
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h8
  have c4 := c12.trans (c3.trans (p4.toCore c3.ok))
  obtain ⟨hn1, hn2, hn3⟩ := dState_inv (dState_ext p4.ext _ _ hns2)
  refine ⟨c4, (.nested (kb != 0), ConLeche.NestState.mk
      (if dsP.all (fun x => decide (x.fvarB ≤ ctxP.hiAt 0)) then
        ConLeche.nestAcceptGroup usP dsP grpV nsP2.keys else nsP2.keys)
      nsP.active nsP2.ctorNfs), ⟨rfl, ?_⟩, ?_⟩
  · refine dState_mk ?_ (by
      obtain ⟨-, ha, -⟩ := dState_inv (dState_ext (hx03.trans p4.ext) _ _ hns); exact ha) hn3
    by_cases hcl : (dsP.all fun x => decide (x.fvarB ≤ ctxP.hiAt 0)) = true
    · rw [ite_eq_left hcl, ite_eq_left hcl]
      exact nestAcceptGroup_denote c4.ok.state.wf (denoteLs_ext_pos' hus (hx03.trans p4.ext))
        (denoteEList_ext_pos' (hx03.trans p4.ext) _ _ hds') grp grpV _ _
        (dGrp_names (dGrp_ext (c3.ext.trans p4.ext) _ _ hgrp)) hn1
    · rw [ite_eq_right hcl, ite_eq_right hcl]
      exact hn1
  · simp only [ConLeche.nestContNew]
    exact FOk.bind hFg (FOk.bind hFf (FOk.pure _))

theorem nestContKey_spec (henv : EnvWF env)
    {ctx : Ind.NestCtx} {ctxP : ConLeche.NestCtx} (hc : NestCtxOk ctxP) {fuel : Nat}
    (ih : NestPosSpec (σ := σ) (Pf := Pf) env fe ctx ctxP fuel)
    (prog : List Ind.NestHole) (progP : List ConLeche.NestHole) (kb : Nat) (n : Handle)
    (nP : ConLeche.Name) (us : Handle) (usP : List Level) (ds : List Handle) (dsP : List Expr)
    (nPc : Nat) (cty : Handle) (ctyP : Expr) (ns : Ind.NestState) (nsP : ConLeche.NestState)
    (hds : ∀ d ∈ dsP, Expr.WScoped (ctxP.hiAt progP.length) d)
    (hni : ∀ d, (∀ y ∈ dsP, Expr.WScoped d y) → Expr.WScoped d ctyP) :
    CSpecF σ Pf env fe (fun st => dCtx st env.find? ctx = some ctxP ∧
        dProg st prog = some progP ∧ Store.decodeN st n = some nP ∧
        Store.decodeLs st us = some usP ∧ denoteEList st ds = some dsP ∧
        Store.decodeE st cty = some ctyP ∧ dState st ns = some nsP)
      (Ind.nestContKey .verified fe ctx fuel prog kb n us ds nPc cty ns)
      (fun st r v => v.1 = kindOf r.1 ∧ dState st r.2 = some v.2)
      (ConLeche.nestContKey ctxP (pureOps .verified) env
        (ConLeche.nestPos (pureOps .verified) env ctxP fuel) progP kb nP usP dsP nPc ctyP nsP) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hctx, hprog, hn, hus, hds', hcty, hns⟩ := hp
  rw [Ind.nestContKey.eq_def] at hrun
  dsimp only at hrun
  have hkey : dKey (IndCtx.store s₀) ⟨n, us, ds⟩ = some ⟨nP, usP, dsP⟩ := by
    simp [dKey, hn, hus, hds']
  obtain ⟨hk1, hk2, hk3⟩ := dState_inv hns
  have hact := contains_key_eq hok.state.wf hkey hk2
  by_cases ha : ns.active.contains ⟨n, us, ds⟩ = true
  · rw [ite_eq_left ha] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  rw [ite_eq_right ha] at hrun
  have ha' : nsP.active.contains ⟨nP, usP, dsP⟩ = false := by
    rw [← hact]; simpa using ha
  obtain ⟨closed, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, hcl⟩ := closedAll_spec (ctx.hiAt 0) ds dsP s₀ s₁ closed hok.state hds' h1
  simp only [RV, hiAt_eq hctx] at hcl
  subst hcl
  have hkeys : ns.keys.contains ⟨n, us, ds⟩ = nsP.keys.contains ⟨nP, usP, dsP⟩ := by
    rw [← Array.contains_toList, ← Array.contains_toList]
    exact contains_key_eq hok.state.wf hkey hk1
  rw [hkeys] at h2
  simp only [ConLeche.nestContKey, ha', Bool.false_eq_true, ↓reduceIte]
  by_cases hhit : ((dsP.all fun x => decide (x.fvarB ≤ ctxP.hiAt 0)) &&
      nsP.keys.contains ⟨nP, usP, dsP⟩) = true
  · rw [ite_eq_left hhit] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    refine ⟨p1.toCore hok, (.nested (kb != 0), nsP), ⟨rfl, dState_ext p1.ext _ _ hns⟩, ?_⟩
    rw [ite_eq_left hhit]
    exact FOk.pure _
  · rw [ite_eq_right hhit] at h2
    have c1 := p1.toCore hok
    obtain ⟨c2, v, hv, hF⟩ := nestContNew_spec henv hc ih prog progP kb n nP us usP ds dsP
      nPc cty ctyP ns nsP hds hni s₁ s' r c1.ok
      ⟨dCtx_ext _ p1.ext _ _ hctx, dProg_ext p1.ext _ _ hprog, denoteN_ext_pos' hn p1.ext,
        denoteLs_ext_pos' hus p1.ext, denoteEList_ext_pos' p1.ext _ _ hds', denote_ext_pos' hcty p1.ext,
        dState_ext p1.ext _ _ hns⟩ h2
    refine ⟨c1.trans c2, v, hv, ?_⟩
    rw [ite_eq_right hhit]
    exact hF

end Cont

section ContCase

variable {env : Env} {fe : EnvV}

theorem paramsLocal_spec (hp : Nat) (ds : List Handle) (dsP : List Expr) :
    PSpec σ (fun st => denoteEList st ds = some dsP)
      (ds.allM fun x => do
        let bb ← bvarB coreWalkFuel x
        if bb != 0 then pure false
        else do
          let fb ← fvarB coreWalkFuel x
          pure (decide (fb ≤ hp)))
      (RV (dsP.all fun x => x.bvarB == 0 && decide (x.fvarB ≤ hp))) := by
  intro s₀ s' r hok hd hrun
  exact allM_E_pstep_pos' (fun _ => True) (fun _ _ => trivial)
    (fun e eP s₀ s' b hok _ hd hrun => by
      obtain ⟨bb, s₁, h1, h2⟩ := AM.bind_ok hrun
      obtain ⟨p1, -, rfl⟩ := bvarB_pstep_pos' hok hd h1
      by_cases hb : (eP.bvarB != 0) = true
      · rw [ite_eq_left hb] at h2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
        refine ⟨p1, ?_⟩
        simp only [bne_iff_ne, ne_eq] at hb
        simp [hb]
      · rw [ite_eq_right hb] at h2
        obtain ⟨fb, s₂, h3, h4⟩ := AM.bind_ok h2
        obtain ⟨p2, -, rfl⟩ := fvarB_pstep_pos' p1.ok (denote_ext_pos' hd p1.ext) h3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
        refine ⟨p1.trans p2, ?_⟩
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hb
        simp [hb])
    ds dsP s₀ s' r hok trivial hd hrun

theorem nestCont_spec (henv : EnvWF env)
    {ctx : Ind.NestCtx} {ctxP : ConLeche.NestCtx} (hc : NestCtxOk ctxP) {fuel : Nat}
    (ih : NestPosSpec (σ := σ) (Pf := Pf) env fe ctx ctxP fuel)
    (prog : List Ind.NestHole) (progP : List ConLeche.NestHole) (kb : Nat) (n : Handle)
    (nP : ConLeche.Name) (us : Handle) (usP : List Level) (args : List Handle)
    (argsP : List Expr) (ns : Ind.NestState) (nsP : ConLeche.NestState) {dep : Nat}
    (hargs : ∀ a ∈ argsP, Expr.WScoped dep a) :
    CSpecF σ Pf env fe (fun st => dCtx st env.find? ctx = some ctxP ∧
        dProg st prog = some progP ∧ Store.decodeN st n = some nP ∧
        Store.decodeLs st us = some usP ∧ denoteEList st args = some argsP ∧
        dState st ns = some nsP)
      (Ind.nestCont .verified fe ctx fuel prog kb n us args ns)
      (fun st r v => v.1 = kindOf r.1 ∧ dState st r.2 = some v.2)
      (ConLeche.nestCont ctxP (pureOps .verified) env
        (ConLeche.nestPos (pureOps .verified) env ctxP fuel) progP kb nP usP argsP nsP) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hctx, hprog, hn, hus, hargs', hns⟩ := hp
  obtain ⟨hcnames, hcnP, hfind, -, -, -⟩ := dCtx_fields hctx
  have hhp : ctx.hiAt prog.length = ctxP.hiAt progP.length := by
    rw [hiAt_eq hctx, dProg_length hprog]
  rw [Ind.nestCont.eq_def] at hrun
  dsimp only at hrun
  obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, ho⟩ := nestContainer_spec ctxP hfind n nP s₀ s₁ o hok.state
    ⟨((hI (σ := σ)).view hok.kok), hn⟩ h1
  cases o with
  | none => exact absurd h2 (fun hc => AM.fail_ok hc)
  | some q =>
  obtain ⟨nPc, cs⟩ := q
  obtain ⟨qP, hqP, hq1, -⟩ := ho
  dsimp only at h2 hq1
  subst hq1
  have hlenA := denoteEList_length_pos' hargs'
  by_cases hl : args.length < qP.1
  · rw [ite_eq_left hl] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  rw [ite_eq_right hl] at h2
  obtain ⟨b, s₂, h3, h4⟩ := AM.bind_ok h2
  have hargs1 := denoteEList_ext_pos' p1.ext _ _ hargs'
  obtain ⟨p2, hb⟩ := anyM_E_pstep_pos' (fun st => denoteNList st ctx.names =
      some ctxP.names)
    (fun hx h => denoteNListE_ext_pos' hx _ _ h)
    (fun e eP s₀ s' b hok' hq hd hrun' =>
      nestOcc_spec ctx.names ctxP.names ctx.nP _ e eP s₀ s' b hok' ⟨hq, hd⟩ hrun')
    _ _ s₁ s₂ b p1.ok (denoteNListE_ext_pos' p1.ext _ _ hcnames) (denoteEList_drop_pos' hargs1 qP.1) h3
  cases b with
  | true => simp only [↓reduceIte] at h4; exact absurd h4 (fun hc => AM.fail_ok hc)
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h4
  obtain ⟨qn, s₃, h5, h6⟩ := AM.bind_ok h4
  have hx02 := p1.ext.trans p2.ext
  unfold pinQuot at h5
  obtain ⟨p3, hqn⟩ := internName_run_pos' ConLeche.quotName (p1.trans p2).ok h5
  have hnq := beq_handle_eq_pos' p3.ok.wf (denoteN_ext_pos' hn (hx02.trans p3.ext)) hqn
  by_cases hq : (n == qn) = true
  · rw [ite_eq_left hq] at h6; exact absurd h6 (fun hc => AM.fail_ok hc)
  rw [ite_eq_right hq] at h6
  obtain ⟨pc, s₄, h7, h8⟩ := AM.bind_ok h6
  obtain ⟨p4, hpc⟩ := paramsLocal_spec (ctx.hiAt prog.length) _ _ s₃ s₄ pc p3.ok
    (denoteEList_take_pos' (denoteEList_ext_pos' (p2.ext.trans p3.ext) _ _ hargs1) qP.1) h7
  simp only [RV, hhp] at hpc
  subst hpc
  by_cases hpc' : (!(List.take qP.1 argsP).all fun x =>
      x.bvarB == 0 && decide (x.fvarB ≤ ctxP.hiAt progP.length)) = true
  · rw [ite_eq_left hpc'] at h8; exact absurd h8 (fun hc => AM.fail_ok hc)
  rw [ite_eq_right hpc'] at h8
  have hpcT : ((List.take qP.1 argsP).all fun x =>
      x.bvarB == 0 && decide (x.fvarB ≤ ctxP.hiAt progP.length)) = true := by
    simpa using hpc'
  have c4 := (p1.trans (p2.trans (p3.trans p4))).toCore hok
  have hx04 := hx02.trans (p3.ext.trans p4.ext)
  obtain ⟨ni, s₅, h9, h10⟩ := AM.bind_ok h8
  obtain ⟨c5, niP, ⟨hni1, hni2, hni3⟩, hFni⟩ := nestInstType_spec henv hc ctx _
    ⟨n, us, args.take qP.1⟩ ⟨nP, usP, argsP.take qP.1⟩ s₄ s₅ ni c4.ok
    ⟨dCtx_ext _ hx04 _ _ hctx, by simp [dKey, denoteN_ext_pos' hn hx04, denoteLs_ext_pos' hus hx04,
      denoteEList_take_pos' (denoteEList_ext_pos' hx04 _ _ hargs') qP.1]⟩ h9
  obtain ⟨nI, cty⟩ := ni
  dsimp only at h10 hni1 hni2
  subst hni1
  by_cases hlen : (args.length != qP.1 + niP.1) = true
  · rw [ite_eq_left hlen] at h10; exact absurd h10 (fun hc => AM.fail_ok hc)
  rw [ite_eq_right hlen] at h10
  have hdsT : ∀ d ∈ List.take qP.1 argsP, Expr.WScoped (ctxP.hiAt progP.length) d := by
    intro d hd
    have h1 := List.all_eq_true.mp hpcT d hd
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    exact ConLeche.WScoped.of_fvarsBelow (hargs d (List.mem_of_mem_take hd))
      (Expr.fvarB_le h1.2)
  have hx05 := hx04.trans c5.ext
  obtain ⟨c6, v, hv, hFv⟩ := nestContKey_spec henv hc ih prog progP kb n nP us usP _ _
    qP.1 cty niP.2 ns nsP hdsT hni3 s₅ s' r c5.ok
    ⟨dCtx_ext _ hx05 _ _ hctx, dProg_ext hx05 _ _ hprog, denoteN_ext_pos' hn hx05,
      denoteLs_ext_pos' hus hx05, denoteEList_take_pos' (denoteEList_ext_pos' hx05 _ _ hargs') qP.1,
      hni2, dState_ext hx05 _ _ hns⟩ h10
  refine ⟨c4.trans (c5.trans c6), v, hv, ?_⟩
  have hc1 : (decide (argsP.length < qP.1) || !(List.drop qP.1 argsP).all fun x =>
      !Expr.nestOcc ctxP.names ctxP.nP (ctxP.hiAt progP.length) x) = false := by
    rw [← hlenA]
    simp only [hl, decide_false, Bool.false_or, Bool.not_eq_false', ← List.not_any_eq_all_not,
      Bool.not_eq_true']
    rw [← hhp, ← hcnP]
    exact hb.symm
  have hc2 : (nP == ConLeche.quotName) = false := by rw [← hnq]; simpa using hq
  have hc4 : (argsP.length == qP.1 + niP.1) = true := by
    rw [← hlenA]; simpa using hlen
  simp only [ConLeche.nestCont, hqP]
  refine FOk.bind FOk.unwrapOr ?_
  simp only [hc1, hc2, hpcT, Bool.false_eq_true, ↓reduceIte]
  rw [hhp] at hFni
  refine FOk.bind hFni ?_
  simp only [hc4, ↓reduceIte]
  exact hFv

end ContCase

section PosFn

variable {env : Env} {fe : EnvV}

theorem nestPos_succ (henv : EnvWF env)
    {ctx : Ind.NestCtx} {ctxP : ConLeche.NestCtx} (hc : NestCtxOk ctxP) {fuel : Nat}
    (ih : NestPosSpec (σ := σ) (Pf := Pf) env fe ctx ctxP fuel) : NestPosSpec (σ := σ) (Pf := Pf) env fe ctx ctxP (fuel + 1) := by
  intro prog progP dep kb e eP ns nsP hw s₀ s' r hok hp hrun
  obtain ⟨hctx, hprog, he, hns⟩ := hp
  obtain ⟨hcnames, hcnP, hfind, -, -, -⟩ := dCtx_fields hctx
  have hhi : ctx.hiAt prog.length = ctxP.hiAt progP.length := by
    rw [hiAt_eq hctx, dProg_length hprog]
  rw [Ind.nestPos.eq_def] at hrun
  dsimp only at hrun
  obtain ⟨w, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨c1, wP, hwd, hww, hFw⟩ := whnf_crun_pos' henv hok he hw h1
  have hn1 := denoteNListE_ext_pos' c1.ext _ _ hcnames
  obtain ⟨b1, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨p2, hb1⟩ := nestOcc_spec ctx.names ctxP.names ctx.nP _ w wP s₁ s₂ b1 c1.ok.state
    ⟨hn1, hwd⟩ h3
  simp only [RV, hhi, hcnP] at hb1
  subst hb1
  have c2 := c1.trans (p2.toCore c1.ok)
  have hx02 := c1.ext.trans p2.ext
  cases hA : Expr.nestOcc ctxP.names ctxP.nP (ctxP.hiAt progP.length) wP with
  | false =>
    rw [hA] at h4
    simp only [Bool.not_false, ↓reduceIte] at h4
    obtain ⟨b2, s₃, h5, h6⟩ := AM.bind_ok h4
    obtain ⟨p3, hb2⟩ := nestOcc_spec ctx.names ctxP.names ctx.nP _ e eP s₂ s₃ b2 c2.ok.state
      ⟨denoteNListE_ext_pos' p2.ext _ _ hn1, denote_ext_pos' he hx02⟩ h5
    simp only [RV, hhi, hcnP] at hb2
    subst hb2
    have c3 := c2.trans (p3.toCore c2.ok)
    refine ⟨?_, (.ordinary, if Expr.nestOcc ctxP.names ctxP.nP (ctxP.hiAt progP.length) eP
      then wP else eP, nsP), ?_, ?_⟩
    · split at h6 <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok h6; exact c3)
    · split at h6
      · rename_i hB
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
        exact ⟨rfl, by rw [ite_eq_left hB]; exact denote_ext_pos' hwd (p2.ext.trans p3.ext),
          dState_ext (c1.ext.trans (p2.ext.trans p3.ext)) _ _ hns, by rw [ite_eq_left hB]; exact hww⟩
      · rename_i hB
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
        exact ⟨rfl, by rw [ite_eq_right hB]; exact denote_ext_pos' he (c1.ext.trans (p2.ext.trans p3.ext)),
          dState_ext (c1.ext.trans (p2.ext.trans p3.ext)) _ _ hns, by rw [ite_eq_right hB]; exact hw⟩
    · simp only [ConLeche.nestPos]
      refine FOk.bind hFw ?_
      simp only [hA, Bool.not_false, ↓reduceIte]
      exact FOk.pure _
  | true =>
  rw [hA] at h4
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
  obtain ⟨tg, s₂', k0, h4⟩ := AM.bind_ok h4
  obtain ⟨hs0, rfl⟩ := tagOf_run_pos' c2.ok.state.wf (denote_ext_pos' hwd p2.ext) k0
  subst s₂'
  by_cases htg : (exprTag_pos' wP == ETag.forallE) = true
  ·
    rw [ite_eq_left htg] at h4
    obtain ⟨aP, bP, rfl⟩ : ∃ a b, wP = .forallE a b := by
      cases wP <;> first | exact ⟨_, _, rfl⟩ | exact absurd htg (by simp only [exprTag_pos']; decide)
    obtain ⟨a, b, hwv, -, -, ha, hb⟩ := decodeE_forallE_inv (denote_ext_pos' hwd p2.ext)
    obtain ⟨o, s₃, h5, h6⟩ := AM.bind_ok h4
    obtain ⟨hs3, rfl⟩ := viewBind_run_pos' hwv h5
    subst s₃
    simp only [Expr.WScoped] at hww
    dsimp only at h6
    obtain ⟨b3, s₄, h7, h8⟩ := AM.bind_ok h6
    obtain ⟨p4, hb3⟩ := nestOcc_spec ctx.names ctxP.names ctx.nP _ a aP s₂ s₄ b3 c2.ok.state
      ⟨denoteNListE_ext_pos' p2.ext _ _ hn1, ha⟩ h7
    simp only [RV, hhi, hcnP] at hb3
    subst hb3
    cases hB : Expr.nestOcc ctxP.names ctxP.nP (ctxP.hiAt progP.length) aP with
    | true => rw [hB] at h8; simp only [↓reduceIte] at h8; exact absurd h8 (fun hc => AM.fail_ok hc)
    | false =>
    rw [hB] at h8
    simp only [Bool.false_eq_true, ↓reduceIte] at h8
    obtain ⟨fv, s₅, h9, h10⟩ := AM.bind_ok h8
    obtain ⟨p5, hfv⟩ := internFVarE_run_pos' p4.ok (denote_ext_pos' ha p4.ext) h9
    obtain ⟨b2, s₆, h11, h12⟩ := AM.bind_ok h10
    have hb5 : Store.decodeE (IndCtx.store s₅) b = some bP := denote_ext_pos' hb (p4.ext.trans p5.ext)
    obtain ⟨p6, hb6⟩ := instantiate1Fast_run_pos' p5.ok hb5 hfv h11
    have c6 := c2.trans ((p4.trans (p5.trans p6)).toCore c2.ok)
    have hx26 := p4.ext.trans (p5.ext.trans p6.ext)
    obtain ⟨q, s₇, h13, h14⟩ := AM.bind_ok h12
    obtain ⟨c7, v1, ⟨hk1, hnb, hns1, hwb⟩, hF1⟩ := ih prog progP (dep + 1) (kb + 1) b2 _ ns nsP
      (Expr.WScoped.instantiate1 hww.1 0 hww.2) s₆ s₇ q c6.ok
      ⟨dCtx_ext _ (hx02.trans hx26) _ _ hctx, dProg_ext (hx02.trans hx26) _ _ hprog, hb6,
        dState_ext (hx02.trans hx26) _ _ hns⟩ h13
    obtain ⟨k, nb, ns2⟩ := q
    dsimp only at h14 hk1 hnb hns1
    obtain ⟨nb2, s₈, h15, h16⟩ := AM.bind_ok h14
    obtain ⟨p8, hnb8⟩ := abstract1Fast_run_pos' c7.ok.state hnb h15
    obtain ⟨rr, s₉, h17, h18⟩ := AM.bind_ok h16
    obtain ⟨p9, hrr⟩ := internForallEE_run_pos' p8.ok
      (denote_ext_pos' ha (hx26.trans (c7.ext.trans p8.ext))) hnb8 h17
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h18
    refine ⟨c6.trans (c7.trans ((p8.trans p9).toCore c7.ok)),
      (v1.1, .forallE aP (v1.2.1.abstract1 dep), v1.2.2),
      ⟨hk1, hrr, dState_ext (p8.ext.trans p9.ext) _ _ hns1, ?_⟩, ?_⟩
    · simp only [Expr.WScoped]
      exact ⟨hww.1, WScoped.abstract1 0 hwb⟩
    · simp only [ConLeche.nestPos]
      refine FOk.bind hFw ?_
      simp only [hA, hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact FOk.bind hF1 (FOk.pure _)
  ·
    rw [ite_eq_right htg] at h4
    have hnf : ∀ a b, wP ≠ .forallE a b := by
      intro a b hwe
      subst hwe
      exact htg (by simp only [exprTag_pos']; decide)
    have hwd2 := denote_ext_pos' hwd p2.ext
    obtain ⟨args, s₃, h5, h6⟩ := AM.bind_ok h4
    obtain ⟨hs3, hargs⟩ := getAppArgs_run_pos' _ c2.ok.state hwd2 h5
    rw [hs3] at h6
    obtain ⟨hd, s₄, h7, h8⟩ := AM.bind_ok h6
    obtain ⟨hs4, hhd⟩ := getAppFn_run_pos' _ c2.ok.state hwd2 h7
    rw [hs4] at h8
    obtain ⟨vw, s₅, h9, h10⟩ := AM.bind_ok h8
    obtain ⟨hs5, hvw⟩ := view_run_pos' h9
    rw [hs5] at h10
    have hn2 := denoteNListE_ext_pos' p2.ext _ _ hn1
    cases vw
    case fvar i ty =>
      obtain ⟨tP, hg, -⟩ := denote_fvar_inv_pos' c2.ok.state.wf hvw hhd
      dsimp only at h10
      have hrel := nestHoleAt_rel (dCtx_ext _ hx02 _ _ hctx) (dProg_ext hx02 _ _ hprog) i
      cases hh : Ind.nestHoleAt ctx prog i with
      | none => rw [hh] at h10; exact absurd h10 (fun hc => AM.fail_ok hc)
      | some h =>
      rw [hh] at h10 hrel
      obtain ⟨hP, hhP, hdh⟩ := hrel
      dsimp only at h10
      obtain ⟨bA, s₆, h11, h12⟩ := AM.bind_ok h10
      obtain ⟨p6, hbA⟩ := anyM_E_pstep_pos' (fun st => denoteNList st ctx.names =
          some ctxP.names)
        (fun hx h => denoteNListE_ext_pos' hx _ _ h)
        (fun e eP s₀ s' b hok' hq hd hrun' =>
          nestOcc_spec ctx.names ctxP.names ctx.nP _ e eP s₀ s' b hok' ⟨hq, hd⟩ hrun')
        args _ s₂ s₆ bA c2.ok.state hn2 hargs h11
      rw [hhi, hcnP] at hbA
      subst hbA
      cases hB : wP.getAppArgs.any fun x =>
          Expr.nestOcc ctxP.names ctxP.nP (ctxP.hiAt progP.length) x with
      | true => rw [hB] at h12; simp only [↓reduceIte] at h12; exact absurd h12 (fun hc => AM.fail_ok hc)
      | false =>
      rw [hB] at h12
      simp only [Bool.false_eq_true, ↓reduceIte] at h12
      simp only [dHole, Option.map_eq_some_iff] at hdh
      obtain ⟨kP, hkP, rfl⟩ := hdh
      have hlen1 := denoteEList_length_pos' hargs
      rw [hlen1] at h12
      by_cases hL : (wP.getAppArgs.length == h.nIdx) = true
      · rw [ite_eq_left hL] at h12
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h12
        have c7 := c2.trans (p6.toCore c2.ok)
        refine ⟨c7, (if i < ctxP.hiAt 0 then
            (if (kb == 0) = true then .recursive (i - ctxP.nP) else .reflexive (i - ctxP.nP))
          else .inProgress, wP, nsP),
          ⟨?_, denote_ext_pos' hwd (p2.ext.trans p6.ext),
            dState_ext (hx02.trans p6.ext) _ _ hns, hww⟩, ?_⟩
        · simp only [hiAt_eq hctx 0, hcnP]
          by_cases hi1 : i < ctxP.hiAt 0 <;> by_cases hkb : (kb == 0) = true <;>
            simp only [hi1, hkb, ite_true, ite_false] <;> rfl
        · simp only [ConLeche.nestPos]
          refine FOk.bind hFw ?_
          simp only [hA, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases wP with
          | forallE a b => exact absurd rfl (hnf a b)
          | _ =>
            simp only [hg, hhP, ← List.not_any_eq_all_not, hB, Bool.not_false, Bool.true_and,
              hL, ↓reduceIte]
            exact FOk.pure _
      · rw [ite_eq_right hL] at h12; exact absurd h12 (fun hc => AM.fail_ok hc)
    case const n us =>
      obtain ⟨nm, ls, hg, hn, hls⟩ := denote_const_inv_pos' c2.ok.state.wf hvw hhd
      dsimp only at h10
      have hcont := contains_handle_eq_pos' c2.ok.state.wf hn hn2
      by_cases hC : ctx.names.contains n = true
      · rw [ite_eq_left hC] at h10; exact absurd h10 (fun hc => AM.fail_ok hc)
      rw [ite_eq_right hC] at h10
      have hC' : ctxP.names.contains nm = false := by rw [← hcont]; simpa using hC
      obtain ⟨q, s₆, h11, h12⟩ := AM.bind_ok h10
      obtain ⟨c6, v1, ⟨hk1, hns1⟩, hF1⟩ := nestCont_spec henv hc ih prog progP kb n nm us ls
        args wP.getAppArgs ns nsP (Expr.WScoped.getAppArgs hww) s₂ s₆ q c2.ok
        ⟨dCtx_ext _ hx02 _ _ hctx, dProg_ext hx02 _ _ hprog, hn, hls, hargs,
          dState_ext hx02 _ _ hns⟩ h11
      obtain ⟨k, ns2⟩ := q
      dsimp only at h12 hk1 hns1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h12
      refine ⟨c2.trans c6, (v1.1, wP, v1.2),
        ⟨hk1, denote_ext_pos' hwd (p2.ext.trans c6.ext), hns1, hww⟩, ?_⟩
      simp only [ConLeche.nestPos]
      refine FOk.bind hFw ?_
      simp only [hA, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases wP with
      | forallE a b => exact absurd rfl (hnf a b)
      | _ =>
        simp only [hg, hC', Bool.false_eq_true, ↓reduceIte]
        exact FOk.bind hF1 (FOk.pure _)
    all_goals exact absurd h10 (fun hc => AM.fail_ok hc)

theorem nestPos_spec (henv : EnvWF env)
    {ctx : Ind.NestCtx} {ctxP : ConLeche.NestCtx} (hc : NestCtxOk ctxP) :
    ∀ fuel, NestPosSpec (σ := σ) (Pf := Pf) env fe ctx ctxP fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro prog progP dep kb e eP ns nsP hw s₀ s' r hok hp hrun
    rw [Ind.nestPos.eq_def] at hrun
    exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih => exact nestPos_succ henv hc ih

end PosFn

/-! ## The member holes, the root crest, uniform occurrences -/

section Root

variable {env : Env} {fe : EnvV}

def holeAtP (ctxP : ConLeche.NestCtx) (mm : Nat) : Option Expr :=
  match ctxP.formers[mm]? with
  | some cv => (ConLeche.instPisWith ctxP.params cv.type).map (.fvar (ctxP.nP + mm) ·)
  | none => none

theorem dCtx_formers {st : Store} {fnd : ConLeche.Name → Option ConstantInfo}
    {c : Ind.NestCtx} {cP : ConLeche.NestCtx} (h : dCtx st fnd c = some cP) :
    c.formers.mapM (Store.decCV st) = some cP.formers := by
  obtain ⟨_, _, _, _, _, rfl, -, -, -, -, -, hf⟩ := dCtx_inv h
  exact hf

theorem nestHolesGo_spec (ctx : Ind.NestCtx) (ctxP : ConLeche.NestCtx) :
    ∀ (ns : List Handle) (nsP : List ConLeche.Name) (mm : Nat) (out : List Handle)
      (outP : List Expr),
      ctxP.names.drop mm = nsP →
      PSpec σ (fun st => dCtx st env.find? ctx = some ctxP ∧
          denoteNList st ns = some nsP ∧ denoteEList st out = some outP)
        (Ind.nestHoles.go ctx mm ns out)
        (ROp REL (((List.range' mm nsP.length).mapM (holeAtP ctxP)).map (outP ++ ·))) := by
  intro ns
  induction ns with
  | nil =>
    intro nsP mm out outP hdrop s₀ s' r hok hp hrun
    obtain ⟨-, hns, hout⟩ := hp
    simp only [denoteNList, Option.some.injEq] at hns
    subst hns
    simp only [Ind.nestHoles.go] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, _, by simp, (denoteEList_eq_mapM_pos' out).symm.trans hout⟩
  | cons n ns ih =>
    intro nsP mm out outP hdrop s₀ s' r hok hp hrun
    obtain ⟨hctx, hns, hout⟩ := hp
    obtain ⟨-, hcnP, -, hpar, -, -⟩ := dCtx_fields hctx
    have hform := mapM_option_getElem?_bind (dCtx_formers hctx) mm
    simp only [denoteNList] at hns
    cases hn : Store.decodeN (IndCtx.store s₀) n with
    | none => rw [hn] at hns; simp at hns
    | some x =>
    cases hns' : denoteNList (IndCtx.store s₀) ns with
    | none => rw [hn, hns'] at hns; simp at hns
    | some xs =>
    rw [hn, hns'] at hns
    obtain rfl := (Option.some.inj hns).symm
    have hdrop' : ctxP.names.drop (mm + 1) = xs := by
      rw [← List.drop_drop, hdrop]; rfl
    simp only [List.length_cons, List.range'_succ, List.mapM_cons, Option.bind_eq_bind,
      Option.pure_def]
    simp only [Ind.nestHoles.go] at hrun
    cases hf : ctx.formers[mm]? with
    | none =>
      rw [hf] at hrun hform
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      refine ⟨PStep.refl hok, ?_⟩
      show _ = none
      simp only [Option.bind_none] at hform
      simp only [holeAtP, hform]
      rfl
    | some cv =>
    rw [hf] at hrun hform
    simp only [Option.bind_some] at hform
    cases hcv : Store.decCV (IndCtx.store s₀) cv with
    | none =>
      exfalso
      rw [hcv] at hform
      have h1 := List.getElem?_eq_none_iff.mp hform
      obtain ⟨h2, -⟩ := List.getElem?_eq_some_iff.mp hf
      have hl := ConLeche.option_mapM_length (dCtx_formers hctx)
      omega
    | some cvP =>
    rw [hcv] at hform
    have hty := denoteCV_type_pos' hcv
    dsimp only at hrun
    obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, ho⟩ := instPisWith_spec ctx.params ctxP.params cv.type cvP.type s₀ s₁ o hok
      ⟨hpar, hty⟩ h1
    have hG : holeAtP ctxP mm =
        (ConLeche.instPisWith ctxP.params cvP.type).map (.fvar (ctxP.nP + mm) ·) := by
      simp only [holeAtP, hform]
    cases o with
    | none =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      refine ⟨p1, ?_⟩
      show _ = none
      simp only [ROp] at ho
      rw [hG, ho]; rfl
    | some t =>
      obtain ⟨tP, htP, ht⟩ := ho
      dsimp only at h2
      obtain ⟨v, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨p2, hv⟩ := internFVarE_run_pos' p1.ok ht h3
      rw [hcnP] at hv
      obtain ⟨p3, hr⟩ := ih xs (mm + 1) (out ++ [v]) (outP ++ [.fvar (ctxP.nP + mm) tP]) hdrop'
        s₂ s' r p2.ok ⟨dCtx_ext _ (p1.ext.trans p2.ext) _ _ hctx,
          denoteNListE_ext_pos' (p1.ext.trans p2.ext) _ _ hns',
          denoteEList_append_pos' (denoteEList_ext_pos' (p1.ext.trans p2.ext) _ _ hout)
            (by simp [denoteEList, hv])⟩ h4
      refine ⟨p1.trans (p2.trans p3), ?_⟩
      rw [hG, htP]
      simp only [Option.map_some, Option.bind_some]
      cases hm : (List.range' (mm + 1) xs.length).mapM (holeAtP ctxP) with
      | none => rw [hm] at hr; exact hr
      | some l =>
        rw [hm] at hr
        cases r with
        | none => simp [ROp] at hr
        | some a =>
          obtain ⟨b, hb, hbr⟩ := hr
          simp only [Option.map_some, Option.some.injEq] at hb
          subst hb
          exact ⟨_, rfl, by simpa using hbr⟩

theorem nestHoles_spec (ctx : Ind.NestCtx) (ctxP : ConLeche.NestCtx) :
    PSpec σ (fun st => dCtx st env.find? ctx = some ctxP)
      (Ind.nestHoles ctx) (ROp REL (ConLeche.nestHoles ctxP)) := by
  intro s₀ s' r hok hctx hrun
  obtain ⟨hcn, -, -, -, -, -⟩ := dCtx_fields hctx
  simp only [Ind.nestHoles] at hrun
  obtain ⟨p, hr⟩ := nestHolesGo_spec (env := env) ctx ctxP ctx.names ctxP.names 0 [] [] rfl
    s₀ s' r hok ⟨hctx, hcn, rfl⟩ hrun
  refine ⟨p, ?_⟩
  have e1 : ConLeche.nestHoles ctxP = (List.range' 0 ctxP.names.length).mapM (holeAtP ctxP) := by
    rw [ConLeche.nestHoles, ← List.range_eq_range']
    rfl
  rw [e1]
  cases hm : (List.range' 0 ctxP.names.length).mapM (holeAtP ctxP) with
  | none => rw [hm] at hr; exact hr
  | some l => rw [hm] at hr; simpa using hr

theorem nestRootCanon_spec (fnd : ConLeche.Name → Option ConstantInfo)
    (ctx : Ind.NestCtx) (ctxP : ConLeche.NestCtx) (cv : CValH) (cvP : ConstantVal) :
    CSpec σ Pf env fe (fun st => dCtx st fnd ctx = some ctxP ∧ Store.decCV st cv = some cvP)
      (Ind.nestRootCanon ctx cv) (ROp RE (ConLeche.nestRootCanon ctxP cvP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hctx, hcv⟩ := hp
  obtain ⟨hcn, -, -, -, hlv, -⟩ := dCtx_fields hctx
  obtain ⟨-, hlps, hty⟩ := decCV_inv_pos' hcv
  simp only [Ind.nestRootCanon] at hrun
  obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨c1, ht⟩ := instLPFast_cstep_pos' hok hlps hlv hty h1
  obtain ⟨p2, hr⟩ := nestCanonCrest_spec ctx.names ctxP.names ctx.lvls _ ctx.nP t _ s₁ s' r
    c1.ok.state ⟨denoteNListE_ext_pos' c1.ext _ _ hcn, denoteLs_ext_pos' hlv c1.ext, ht⟩ h2
  obtain ⟨-, hnP, -, -, -, -⟩ := dCtx_fields hctx
  rw [hnP] at hr
  exact ⟨c1.trans (p2.toCore c1.ok), hr⟩

theorem nestUniformOk_spec (fnd : ConLeche.Name → Option ConstantInfo)
    (ctx : Ind.NestCtx) (ctxP : ConLeche.NestCtx) (cv : CValH) (cvP : ConstantVal) :
    CSpec σ Pf env fe (fun st => dCtx st fnd ctx = some ctxP ∧ Store.decCV st cv = some cvP)
      (Ind.nestUniformOk ctx cv) (RV (ConLeche.nestUniformOk ctxP cvP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hctx, hcv⟩ := hp
  obtain ⟨hcn, hnP, -, -, -, -⟩ := dCtx_fields hctx
  obtain ⟨-, -, hty⟩ := decCV_inv_pos' hcv
  simp only [Ind.nestUniformOk] at hrun
  obtain ⟨b, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, hb⟩ := piDomsOcc_spec ctx.names ctxP.names ctx.nP (ctx.hiAt 0) ctx.nP cv.type
    cvP.type s₀ s₁ b hok.state ⟨hcn, hty⟩ h1
  simp only [RV, hnP, hiAt_eq hctx] at hb
  subst hb
  simp only [RV, ConLeche.nestUniformOk]
  cases hB : Expr.piDomsOcc ctxP.names ctxP.nP (ctxP.hiAt 0) ctxP.nP cvP.type with
  | true =>
    rw [hB] at h2
    simp only [↓reduceIte] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨p1.toCore hok, by simp⟩
  | false =>
  rw [hB] at h2
  simp only [Bool.false_eq_true, ↓reduceIte] at h2
  have c1 := p1.toCore hok
  obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨c2, ho⟩ := nestRootCanon_spec fnd ctx ctxP cv cvP s₁ s₂ o c1.ok
    ⟨dCtx_ext _ p1.ext _ _ hctx, denoteCV_ext_pos' hcv p1.ext⟩ h3
  simp only [Bool.not_false, Bool.true_and]
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    simp only [ROp] at ho
    rw [ho]
    exact ⟨c1.trans c2, rfl⟩
  | some crest =>
    obtain ⟨crestP, hcr, hc⟩ := ho
    rw [hcr]
    dsimp only at h4
    obtain ⟨occ, s₃, h5, h6⟩ := AM.bind_ok h4
    obtain ⟨p3, hocc⟩ := nestOcc_spec ctx.names ctxP.names 0 0 crest crestP s₂ s₃ occ
      c2.ok.state ⟨denoteNListE_ext_pos' (p1.ext.trans c2.ext) _ _ hcn, hc⟩ h5
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
    simp only [RV] at hocc
    exact ⟨c1.trans (c2.trans (p3.toCore c2.ok)), by rw [hocc]⟩

theorem nestUniformAll_spec (fnd : ConLeche.Name → Option ConstantInfo)
    (ctx : Ind.NestCtx) (ctxP : ConLeche.NestCtx) :
    ∀ (cs : List (CValH × Nat)) (csP : List (ConstantVal × Nat)),
      CSpec σ Pf env fe (fun st => dCtx st fnd ctx = some ctxP ∧ dCtors st cs = some csP)
        (cs.allM fun c => Ind.nestUniformOk ctx c.1)
        (RV (csP.all fun c => ConLeche.nestUniformOk ctxP c.1)) := by
  intro cs
  induction cs with
  | nil =>
    intro csP s₀ s' r hok hp hrun
    obtain ⟨-, hcs⟩ := hp
    simp only [dCtors, List.mapM_nil, Option.pure_def, Option.some.injEq] at hcs
    subst hcs
    simp only [List.allM] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, rfl⟩
  | cons c cs ih =>
    intro csP s₀ s' r hok hp hrun
    obtain ⟨hctx, hcs⟩ := hp
    simp only [dCtors, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hcs
    cases hc1 : dCtor (IndCtx.store s₀) c with
    | none => rw [hc1] at hcs; simp at hcs
    | some cP =>
    cases hcs1 : cs.mapM (dCtor (IndCtx.store s₀)) with
    | none => rw [hc1, hcs1] at hcs; simp at hcs
    | some csP' =>
    rw [hc1, hcs1] at hcs
    simp only [Option.bind_some, Option.some.injEq] at hcs
    subst hcs
    simp only [dCtor, Option.map_eq_some_iff] at hc1
    obtain ⟨cvP, hcvP, rfl⟩ := hc1
    simp only [List.allM] at hrun
    obtain ⟨b, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨c1, hb⟩ := nestUniformOk_spec fnd ctx ctxP c.1 cvP s₀ s₁ b hok ⟨hctx, hcvP⟩ h1
    simp only [RV] at hb
    subst hb
    cases hB : ConLeche.nestUniformOk ctxP cvP with
    | false =>
      rw [hB] at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨c1, by simp [hB]⟩
    | true =>
      rw [hB] at h2
      obtain ⟨c2, hr⟩ := ih csP' s₁ s' r c1.ok
        ⟨dCtx_ext _ c1.ext _ _ hctx, dCtors_ext c1.ext _ _ hcs1⟩ h2
      exact ⟨c1.trans c2, by simp only [RV] at hr; simp [hB, hr]⟩

theorem nestUniform_spec (fnd : ConLeche.Name → Option ConstantInfo)
    (ctx : Ind.NestCtx) (ctxP : ConLeche.NestCtx) :
    ∀ (css : List (List (CValH × Nat))) (cssP : List (List (ConstantVal × Nat))),
      CSpecF σ Pf env fe (fun st => dCtx st fnd ctx = some ctxP ∧ css.mapM (dCtors st) = some cssP)
        (Ind.nestUniform ctx css) (fun _ _ _ => True)
        (ConLeche.nestUniform (m := CheckM) ctxP cssP) := by
  have hall : ∀ (css : List (List (CValH × Nat))) (cssP : List (List (ConstantVal × Nat))),
      CSpec σ Pf env fe (fun st => dCtx st fnd ctx = some ctxP ∧ css.mapM (dCtors st) = some cssP)
        (Ind.nestUniform ctx css)
        (fun _ _ => ∀ cs ∈ cssP, ∀ c ∈ cs, ConLeche.nestUniformOk ctxP c.1 = true) := by
    intro css
    induction css with
    | nil =>
      intro cssP s₀ s' r hok hp hrun
      obtain ⟨-, hcs⟩ := hp
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hcs
      subst hcs
      simp only [Ind.nestUniform] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨CoreStep.refl hok, fun _ h => nomatch h⟩
    | cons cs css ih =>
      intro cssP s₀ s' r hok hp hrun
      obtain ⟨hctx, hcs⟩ := hp
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hcs
      cases hc1 : dCtors (IndCtx.store s₀) cs with
      | none => rw [hc1] at hcs; simp at hcs
      | some csP =>
      cases hcs1 : css.mapM (dCtors (IndCtx.store s₀)) with
      | none => rw [hc1, hcs1] at hcs; simp at hcs
      | some cssP' =>
      rw [hc1, hcs1] at hcs
      simp only [Option.bind_some, Option.some.injEq] at hcs
      subst hcs
      simp only [Ind.nestUniform] at hrun
      obtain ⟨b, s₁, h1, h2⟩ := AM.bind_ok hrun
      obtain ⟨c1, hb⟩ := nestUniformAll_spec fnd ctx ctxP cs csP s₀ s₁ b hok ⟨hctx, hc1⟩ h1
      simp only [RV] at hb
      subst hb
      by_cases hB : (csP.all fun c => ConLeche.nestUniformOk ctxP c.1) = true
      · rw [ite_eq_left hB] at h2
        obtain ⟨c2, hr⟩ := ih cssP' s₁ s' r c1.ok
          ⟨dCtx_ext _ c1.ext _ _ hctx, dCtors_ext.list c1.ext _ _ hcs1⟩ h2
        refine ⟨c1.trans c2, fun cs' hcs' c hc => ?_⟩
        rcases List.mem_cons.mp hcs' with rfl | hcs'
        · exact List.all_eq_true.mp hB c hc
        · exact hr cs' hcs' c hc
      · rw [ite_eq_right hB] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  intro css cssP s₀ s' r hok hp hrun
  obtain ⟨c, hr⟩ := hall css cssP s₀ s' r hok hp hrun
  refine ⟨c, (), trivial, ?_⟩
  have hn : cssP.findSome? (·.find? (!ConLeche.nestUniformOk ctxP ·.1)) = none := by
    rw [List.findSome?_eq_none_iff]
    intro cs hcs
    rw [List.find?_eq_none]
    intro c hc
    simp [hr cs hcs c hc]
  simp only [ConLeche.nestUniform, hn]
  exact FOk.pure ()

end Root

/-! ## The root frame and the seeds -/

section Top

variable {env : Env} {fe : EnvV}

@[expose] def dOutss (st : Store) (oss : List (List (List Ind.NestFieldKind × Handle))) :
    Option (List (List (List ConLeche.NestFieldKind × Expr))) :=
  oss.mapM fun os => os.mapM (dOut st)

theorem dOutss_ext : DExt dOutss := by
  intro st st' hx xs ys h
  have h1 : DExt (fun st (os : List (List Ind.NestFieldKind × Handle)) => os.mapM (dOut st)) :=
    dOut_ext.list
  exact mapM_option_ext (fun a b hab => h1 hx a b hab) xs ys h

theorem nestRoot_spec (henv : EnvWF env)
    {ctx : Ind.NestCtx} {ctxP : ConLeche.NestCtx} (hc : NestCtxOk ctxP)
    (holes : List Handle) (holesP : List Expr)
    (hholes : ∀ x ∈ holesP, Expr.WScoped (ctxP.hiAt 0) x)
    (hlen : ctxP.names.length ≤ holesP.length)
    (hpar : ∀ x ∈ ctxP.params, Expr.WScoped (ctxP.hiAt 0) x) :
    ∀ (css : List (List (CValH × Nat))) (cssP : List (List (ConstantVal × Nat)))
      (ns : Ind.NestState) (nsP : ConLeche.NestState)
      (outs : List (List (List Ind.NestFieldKind × Handle)))
      (outsP : List (List (List ConLeche.NestFieldKind × Expr))),
      (∀ cs ∈ cssP, ∀ c ∈ cs, c.1.type.hasFvar = false) →
      CSpecF σ Pf env fe (fun st => dCtx st env.find? ctx = some ctxP ∧
          denoteEList st holes = some holesP ∧ css.mapM (dCtors st) = some cssP ∧
          dState st ns = some nsP ∧ dOutss st outs = some outsP)
        (Ind.nestRoot .verified fe ctx holes css ns outs)
        (fun st r v => dOutss st r.1 = some (outsP ++ v.1) ∧ dState st r.2 = some v.2 ∧
          ∀ os ∈ v.1, ∀ o ∈ os, Expr.WScoped (ctxP.hiAt 0) o.2)
        (ConLeche.nestRoot (pureOps .verified) env ctxP holesP cssP nsP) := by
  intro css
  induction css with
  | nil =>
    intro cssP ns nsP outs outsP hcl s₀ s' r hok hp hrun
    obtain ⟨-, -, hcs, hns, houts⟩ := hp
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hcs
    subst hcs
    simp only [Ind.nestRoot] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨CoreStep.refl hok, ([], nsP), ⟨by simpa using houts, hns, fun _ h => nomatch h⟩, ?_⟩
    simp only [ConLeche.nestRoot]
    exact FOk.pure _
  | cons cs css ih =>
    intro cssP ns nsP outs outsP hcl s₀ s' r hok hp hrun
    obtain ⟨hctx, hholes', hcs, hns, houts⟩ := hp
    obtain ⟨hcn, -, -, hpar', hlv, -⟩ := dCtx_fields hctx
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hcs
    cases hc1 : dCtors (IndCtx.store s₀) cs with
    | none => rw [hc1] at hcs; simp at hcs
    | some csP =>
    cases hcs1 : css.mapM (dCtors (IndCtx.store s₀)) with
    | none => rw [hc1, hcs1] at hcs; simp at hcs
    | some cssP' =>
    rw [hc1, hcs1] at hcs
    simp only [Option.bind_some, Option.some.injEq] at hcs
    subst hcs
    simp only [Ind.nestRoot] at hrun
    rw [hiAt_eq hctx] at hrun
    obtain ⟨q, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨c1, v1, ⟨hv1, hns1, hw1⟩, hF1⟩ := nestCtors_spec henv true 0
      (fun crestP => ConLeche.nestPos (pureOps .verified) env ctxP (whnfWalkFuel crestP))
      (fun _ => by simp) (fun crestP => by simpa using nestPos_spec henv hc _)
      [] [] (ctxP.hiAt 0) ctx.lvls _ ctx.params ctxP.params ctx.names ctxP.names holes holesP
      hpar hholes hlen cs csP ns nsP [] [] (hcl csP List.mem_cons_self) s₀ s₁ q hok
      ⟨hctx, rfl, hlv, hpar', hcn, hholes', hc1, hns, rfl⟩ h1
    obtain ⟨o, ns2⟩ := q
    dsimp only at h2 hv1 hns1
    simp only [List.nil_append] at hv1
    obtain ⟨c2, v2, ⟨hv2, hns2, hw2⟩, hF2⟩ := ih cssP' ns2 v1.2 (outs ++ [o]) (outsP ++ [v1.1])
      (fun cs hcs => hcl cs (List.mem_cons_of_mem _ hcs)) s₁ s' r c1.ok
      ⟨dCtx_ext _ c1.ext _ _ hctx, denoteEList_ext_pos' c1.ext _ _ hholes',
        dCtors_ext.list c1.ext _ _ hcs1, hns1,
        mapM_option_append (dOutss_ext c1.ext _ _ houts) (by simp [hv1])⟩ h2
    refine ⟨c1.trans c2, (v1.1 :: v2.1, v2.2), ⟨by rw [hv2]; simp, hns2, fun os hos o ho => ?_⟩,
      ?_⟩
    · rcases List.mem_cons.mp hos with rfl | hos
      · exact hw1 o ho
      · exact hw2 os hos o ho
    · simp only [ConLeche.nestRoot]
      exact FOk.bind hF1 (FOk.bind hF2 (FOk.pure _))

theorem nestSeedOf_spec (fnd : ConLeche.Name → Option ConstantInfo) (ctx : Ind.NestCtx)
    (ctxP : ConLeche.NestCtx) (holes : List Handle) (holesP : List Expr) (I : Handle)
    (IP : ConLeche.Name) (us : Handle) (usP : List Level) (ds : List Handle) (dsP : List Expr)
    (nPc : Nat) :
    PSpecP σ (fun st => dCtx st fnd ctx = some ctxP ∧ denoteEList st holes = some holesP ∧
        Store.decodeN st I = some IP ∧ Store.decodeLs st us = some usP ∧
        denoteEList st ds = some dsP)
      (Ind.nestSeedOf ctx holes I us ds nPc)
      (fun st r => dKey st r.1 = some (ConLeche.nestSeedOf ctxP holesP IP usP dsP nPc).1 ∧
        r.2 = nPc) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hctx, hholes, hI, hus, hds⟩ := hp
  obtain ⟨hcn, hnP, -, hpar, hlv, -⟩ := dCtx_fields hctx
  simp only [Ind.nestSeedOf] at hrun
  obtain ⟨ds2, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, hds2⟩ := mapM_RE_P (fun st => dCtx st fnd ctx = some ctxP ∧
        denoteEList st holes = some holesP)
    (fun hx h => ⟨dCtx_ext fnd hx _ _ h.1, denoteEList_ext_pos' hx _ _ h.2⟩)
    (G := fun x => (x.replaceApps (ConLeche.nestCanonSub ctxP.names (ctxP.lps.map .param)
      ctxP.nP) 0 ctxP.nP).replaceFVars (ConLeche.nestKeyMap ctxP.params holesP))
    (fun e eP s₀ s' r hok hp hrun => by
      obtain ⟨⟨hctx', hholes'⟩, he⟩ := hp
      obtain ⟨hcn', hnP', -, hpar', hlv', -⟩ := dCtx_fields hctx'
      obtain ⟨y, s₁, k1, k2⟩ := AM.bind_ok hrun
      obtain ⟨q1, hy⟩ := replaceApps_spec ctx.names ctxP.names ctx.lvls _ 0 ctx.nP e eP s₀ s₁ y
        hok ⟨hcn', hlv', he⟩ k1
      rw [hnP'] at hy
      obtain ⟨q2, hr⟩ := replaceFVars_spec (.keyMap ctx.params holes)
        (ConLeche.nestKeyMap ctxP.params holesP) y _ s₁ s' r q1.ok
        ⟨⟨ctxP.params, holesP, denoteEList_ext_pos' q1.ext _ _ hpar',
          denoteEList_ext_pos' q1.ext _ _ hholes', rfl⟩, hy⟩ k2
      exact ⟨q1.trans q2, hr⟩)
    ds dsP s₀ s₁ ds2 hok ⟨⟨hctx, hholes⟩, hds⟩ h1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
  exact ⟨p1, by simp [dKey, denoteN_ext_pos' hI p1.ext, denoteLs_ext_pos' hus p1.ext,
    (denoteEList_eq_mapM_pos' ds2).trans hds2, ConLeche.nestSeedOf], rfl⟩

theorem seedFuel_spec :
    ∀ (ds : List Handle) (dsP : List Expr) (a : Nat),
      PSpec σ (fun st => denoteEList st ds = some dsP)
        (ds.foldlM (fun a d => do
          let w ← Ind.whnfWalkFuel d
          pure (max a w)) a)
        (RV (dsP.foldl (fun a d => max a (ConLeche.whnfWalkFuel d)) a)) := by
  intro ds
  induction ds with
  | nil =>
    intro dsP a s₀ s' r hok hd hrun
    simp only [denoteEList, Option.some.injEq] at hd
    subst hd
    simp only [List.foldlM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons d ds ih =>
    intro dsP a s₀ s' r hok hd hrun
    obtain ⟨x, xs, hx, hxs, rfl⟩ := denoteEList_cons_inv_pos' hd
    simp only [List.foldlM_cons] at hrun
    obtain ⟨a1, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨w, s₂, h3, h4⟩ := AM.bind_ok h1
    obtain ⟨p1, hw⟩ := whnfWalkFuel_spec d x s₀ s₂ w hok hx h3
    simp only [RV] at hw
    subst hw
    obtain ⟨rfl, hs⟩ := AM.pure_ok h4
    subst hs
    obtain ⟨p2, hr⟩ := ih xs _ s₁ s' r p1.ok (denoteEList_ext_pos' p1.ext _ _ hxs) h2
    exact ⟨p1.trans p2, by simpa using hr⟩

theorem nestSeeds_spec (henv : EnvWF env)
    {ctx : Ind.NestCtx} {ctxP : ConLeche.NestCtx} (hc : NestCtxOk ctxP) :
    ∀ (ks : List (Ind.NestKey × Nat)) (ksP : List (ConLeche.NestKey × Nat))
      (ns : Ind.NestState) (nsP : ConLeche.NestState),
      (∀ k ∈ ksP, ∀ x ∈ k.1.ds, Expr.WScoped (ctxP.hiAt 0) x) →
      CSpecF σ Pf env fe (fun st => dCtx st env.find? ctx = some ctxP ∧
          ks.mapM (fun k => (dKey st k.1).map (·, k.2)) = some ksP ∧ dState st ns = some nsP)
        (Ind.nestSeeds .verified fe ctx ks ns) (fun st r v => dState st r = some v)
        (ConLeche.nestSeeds (pureOps .verified) env ctxP ksP nsP) := by
  intro ks
  induction ks with
  | nil =>
    intro ksP ns nsP hw s₀ s' r hok hp hrun
    obtain ⟨-, hks, hns⟩ := hp
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hks
    subst hks
    simp only [Ind.nestSeeds] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, nsP, hns, by simp only [ConLeche.nestSeeds]; exact FOk.pure _⟩
  | cons k ks ih =>
    intro ksP ns nsP hw s₀ s' r hok hp hrun
    obtain ⟨hctx, hks, hns⟩ := hp
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hks
    cases hk1 : (dKey (IndCtx.store s₀) k.1).map (·, k.2) with
    | none => rw [hk1] at hks; simp at hks
    | some kP =>
    cases hks1 : ks.mapM (fun k => (dKey (IndCtx.store s₀) k.1).map (·, k.2)) with
    | none => rw [hk1, hks1] at hks; simp at hks
    | some ksP' =>
    rw [hk1, hks1] at hks
    simp only [Option.bind_some, Option.some.injEq] at hks
    subst hks
    simp only [Option.map_eq_some_iff] at hk1
    obtain ⟨keyP, hkey, rfl⟩ := hk1
    obtain ⟨key, nPc⟩ := k
    dsimp only at hkey
    obtain ⟨hkc, hkl, hkd⟩ := dKey_inv hkey
    simp only [Ind.nestSeeds] at hrun
    obtain ⟨f, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, hf⟩ := seedFuel_spec key.ds keyP.ds Ind.fuelSlack s₀ s₁ f hok.state hkd h1
    simp only [RV, show Ind.fuelSlack = ConLeche.fuelSlack from rfl] at hf
    subst hf
    have c1 := p1.toCore hok
    obtain ⟨q, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨c2, niP, ⟨-, hni2, hni3⟩, hFni⟩ := nestInstType_spec henv hc ctx (ctx.hiAt 0) key keyP
      s₁ s₂ q c1.ok ⟨dCtx_ext _ p1.ext _ _ hctx, dKey_ext p1.ext _ _ hkey⟩ h3
    obtain ⟨nI, cty⟩ := q
    dsimp only at h4 hni2
    rw [hiAt_eq hctx] at hFni
    obtain ⟨q, s₃, h5, h6⟩ := AM.bind_ok h4
    have hx02 := p1.ext.trans c2.ext
    obtain ⟨c3, v1, ⟨-, hns1⟩, hF1⟩ := nestContKey_spec henv hc
      (nestPos_spec henv hc (keyP.ds.foldl (fun a d => max a (ConLeche.whnfWalkFuel d))
        ConLeche.fuelSlack))
      [] [] 0 key.cname keyP.cname key.lvls keyP.lvls key.ds keyP.ds nPc cty niP.2 ns nsP
      (hw _ List.mem_cons_self) hni3 s₂ s₃ q c2.ok
      ⟨dCtx_ext _ hx02 _ _ hctx, rfl, denoteN_ext_pos' hkc hx02, denoteLs_ext_pos' hkl hx02,
        denoteEList_ext_pos' hx02 _ _ hkd, hni2, dState_ext hx02 _ _ hns⟩ h5
    obtain ⟨kk, ns2⟩ := q
    dsimp only at h6 hns1
    obtain ⟨c4, v, hv, hF⟩ := ih ksP' ns2 v1.2
      (fun k hk => hw k (List.mem_cons_of_mem _ hk)) s₃ s' r c3.ok
      ⟨dCtx_ext _ (hx02.trans c3.ext) _ _ hctx,
        mapM_option_ext (fun a b h => by
          simp only [Option.map_eq_some_iff] at h ⊢
          obtain ⟨x, hx, rfl⟩ := h
          exact ⟨x, dKey_ext (hx02.trans c3.ext) _ _ hx, rfl⟩) _ _ hks1, hns1⟩ h6
    refine ⟨c1.trans (c2.trans (c3.trans c4)), v, hv, ?_⟩
    simp only [ConLeche.nestSeeds]
    exact FOk.bind hFni (FOk.bind hF1 hF)

end Top

end ConLecheX86.Link.Ind
