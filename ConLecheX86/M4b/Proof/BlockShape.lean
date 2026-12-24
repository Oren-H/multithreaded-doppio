-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M4b.Proof.StructParts
public import ConLecheX86.M4b.Proof.PosWalks
public import ConLecheX86.M4b.Proof.FieldTele
import all Init.Data.List.Control
public import ConLecheX86.M4b.Proof.Rel
public import ConLeche.Verify.Inductives.NestScope
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Compat

@[expose] public section

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}

theorem failDanglingE_ok_bs' {α : Type} {r : α} {s s' : σ}
    (h : (failDanglingE : AM σ α) s = .ok (r, s')) : False :=
  AM.fail_ok h

theorem getStore_run_bs' {s s' : σ} {st : Store}
    (h : (getStore : AM σ Store) s = .ok (st, s')) : st = IndCtx.store s ∧ s' = s := by
  have e : (getStore : AM σ Store) s = .ok (IndCtx.store s, s) := rfl
  rw [e] at h
  have he := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem tagOf_run_bs' {s s' : σ} {h : Handle} {t : ETag}
    (hrun : tagOf h s = .ok (t, s')) :
    s' = s ∧ (t = ETag.forallE ↔ ∃ ty b, (IndCtx.store s).viewE? h = some (.forallE ty b)) ∧
      (t = ETag.const ↔ ∃ n us, (IndCtx.store s).viewE? h = some (.const n us)) ∧
      (t = ETag.app ↔ ∃ f a, (IndCtx.store s).viewE? h = some (.app f a)) := by
  unfold tagOf at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_run_bs' h1
  cases hv : (IndCtx.store s₁).viewE? h with
  | none => rw [hv] at h2; exact absurd h2 (fun hc => failDanglingE_ok_bs' hc)
  | some v =>
    rw [hv] at h2
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; simp)

theorem viewBind_run_bs' {s s' : σ} {h : Handle} {r : Option (Handle × Handle)}
    (hrun : viewBind h s = .ok (r, s')) :
    s' = s ∧ ∀ ty b, (IndCtx.store s).viewE? h = some (.forallE ty b) → r = some (ty, b) := by
  unfold viewBind at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_run_bs' h1
  cases hv : (IndCtx.store s₁).viewE? h with
  | none =>
    rw [hv] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨rfl, fun _ _ hh => nomatch hh⟩
  | some v =>
    rw [hv] at h2
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; refine ⟨rfl, ?_⟩; intro ty b hh; simp_all)

theorem viewConst_run_bs' {s s' : σ} {h : Handle} {r : Option (Handle × Handle)}
    (hrun : viewConst h s = .ok (r, s')) :
    s' = s ∧ ∀ n us, (IndCtx.store s).viewE? h = some (.const n us) → r = some (n, us) := by
  unfold viewConst at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_run_bs' h1
  cases hv : (IndCtx.store s₁).viewE? h with
  | none =>
    rw [hv] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨rfl, fun _ _ hh => nomatch hh⟩
  | some v =>
    rw [hv] at h2
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; refine ⟨rfl, ?_⟩; intro ty b hh; simp_all)

theorem viewApp_run_bs' {s s' : σ} {h : Handle} {r : Option (Handle × Handle)}
    (hrun : viewApp h s = .ok (r, s')) :
    s' = s ∧ ∀ f a, (IndCtx.store s).viewE? h = some (.app f a) → r = some (f, a) := by
  unfold viewApp at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_run_bs' h1
  cases hv : (IndCtx.store s₁).viewE? h with
  | none =>
    rw [hv] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨rfl, fun _ _ hh => nomatch hh⟩
  | some v =>
    rw [hv] at h2
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; refine ⟨rfl, ?_⟩; intro ty b hh; simp_all)

theorem view_run_bs' {s s' : σ} {h : Handle} {v : NodeE}
    (hrun : view h s = .ok (v, s')) : s' = s ∧ (IndCtx.store s).viewE? h = some v := by
  unfold view at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_run_bs' h1
  cases hv : (IndCtx.store s₁).viewE? h with
  | none => rw [hv] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hv] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨rfl, rfl⟩

theorem addWord_run_bs' {s s' : σ} {a b c : Nat}
    (hrun : (addWord a b : AM σ Nat) s = .ok (c, s')) : s' = s ∧ c = a + b := by
  unfold addWord at hrun
  split at hrun
  · exact absurd hrun (fun hc => AM.fail_ok hc)
  · obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

theorem denote_forallE_inv_bs' {st : Store} (hwf : st.WF) {h ty b : Handle} {hP : Expr}
    (hv : st.viewE? h = some (.forallE ty b)) (hd : st.decodeE h = some hP) :
    ∃ dP bP, hP = .forallE dP bP ∧ st.decodeE ty = some dP ∧ st.decodeE b = some bP := by
  rw [decodeE_of_view hwf hv] at hd
  obtain ⟨x, y, hx, hy, hxy⟩ := opt2_eq_some.mp hd
  exact ⟨x, y, hxy.symm, hx, hy⟩

theorem denote_const_inv_bs' {st : Store} (hwf : st.WF) {h n us : Handle} {hP : Expr}
    (hv : st.viewE? h = some (.const n us)) (hd : st.decodeE h = some hP) :
    ∃ nm ls, hP = .const nm ls ∧ st.decodeN n = some nm ∧ st.decodeLs us = some ls := by
  rw [decodeE_of_view hwf hv] at hd
  obtain ⟨x, y, hx, hy, hxy⟩ := opt2_eq_some.mp hd
  exact ⟨x, y, hxy.symm, hx, hy⟩

theorem denote_app_inv_bs' {st : Store} (hwf : st.WF) {h f a : Handle} {hP : Expr}
    (hv : st.viewE? h = some (.app f a)) (hd : st.decodeE h = some hP) :
    ∃ fP aP, hP = .app fP aP ∧ st.decodeE f = some fP ∧ st.decodeE a = some aP := by
  rw [decodeE_of_view hwf hv] at hd
  obtain ⟨x, y, hx, hy, hxy⟩ := opt2_eq_some.mp hd
  exact ⟨x, y, hxy.symm, hx, hy⟩

theorem getAppFn_run_bs' : ∀ (fuel : Nat) {s s' : σ} {h r : Handle} {e : Expr}, StateOK s →
    Store.decodeE (IndCtx.store s) h = some e → getAppFn fuel h s = .ok (r, s') →
    s' = s ∧ Store.decodeE (IndCtx.store s) r = some e.getAppFn := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s' h r e _ _ hrun
    simp only [getAppFn] at hrun
    exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ n ih =>
    intro s s' h r e hok hd hrun
    simp only [getAppFn] at hrun
    obtain ⟨t, s₁, h0, h1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, -, -, htag⟩ := tagOf_run_bs' h0
    by_cases htg : (t == ETag.app) = true
    · rw [ite_eq_left htg] at h1
      obtain ⟨f, a, hv⟩ := htag.mp (by simpa using htg)
      obtain ⟨o, s₂, h2, h3⟩ := AM.bind_ok h1
      obtain ⟨rfl, ho⟩ := viewApp_run_bs' h2
      rw [ho f a hv] at h3
      obtain ⟨fP, aP, rfl, hf, -⟩ := denote_app_inv_bs' hok.wf hv hd
      obtain ⟨rfl, hr⟩ := ih hok hf h3
      exact ⟨rfl, by simpa [Expr.getAppFn] using hr⟩
    · rw [ite_eq_right htg] at h1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h1
      refine ⟨rfl, ?_⟩
      cases e with
      | app f a =>
        obtain ⟨fh, ah, hv, -⟩ := decodeE_app_inv hd
        exact absurd (by simpa using htag.mpr ⟨fh, ah, hv⟩) htg
      | _ => simpa [Expr.getAppFn] using hd

theorem denoteEList_cons_bs' {st : Store} {h : Handle} {hs : List Handle} {x : Expr}
    {xs : List Expr} (hh : st.decodeE h = some x) (hhs : denoteEList st hs = some xs) :
    denoteEList st (h :: hs) = some (x :: xs) := by
  simp only [denoteEList, hh, hhs]

theorem stripPis_run_bs' : ∀ (k : Nat) {s s' : σ} {h : Handle} {e : Expr}
    {r : Option (List Handle × Handle)}, StateOK s →
    Store.decodeE (IndCtx.store s) h = some e → stripPis k h s = .ok (r, s') →
    s' = s ∧ ROp (fun q st p => denoteEList st p.1 = some q.1 ∧ Store.decodeE st p.2 = some q.2)
      (e.stripPis k) (IndCtx.store s) r := by
  intro k
  induction k with
  | zero =>
    intro s s' h e r _ hd hrun
    simp only [stripPis] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, _, rfl, rfl, hd⟩
  | succ n ih =>
    intro s s' h e r hok hd hrun
    simp only [stripPis] at hrun
    obtain ⟨t, s₁, h0, h1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, htag, -, -⟩ := tagOf_run_bs' h0
    by_cases htg : (t == ETag.forallE) = true
    · rw [ite_eq_left htg] at h1
      obtain ⟨ty, b, hv⟩ := htag.mp (by simpa using htg)
      obtain ⟨o, s₂, h2, h3⟩ := AM.bind_ok h1
      obtain ⟨rfl, ho⟩ := viewBind_run_bs' h2
      rw [ho ty b hv] at h3
      obtain ⟨dP, bP, rfl, hdd, hbd⟩ := denote_forallE_inv_bs' hok.wf hv hd
      dsimp only at h3
      obtain ⟨q, s₃, h4, h5⟩ := AM.bind_ok h3
      obtain ⟨rfl, hq⟩ := ih hok hbd h4
      cases q with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h5
        refine ⟨rfl, ?_⟩
        simp only [ROp] at hq ⊢
        simp [Expr.stripPis, hq]
      | some p =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h5
        refine ⟨rfl, ?_⟩
        obtain ⟨⟨xs, x⟩, hx, h1', h2'⟩ := hq
        refine ⟨(dP :: xs, x), ?_, denoteEList_cons_bs' hdd h1', h2'⟩
        simp [Expr.stripPis, hx]
    · rw [ite_eq_right htg] at h1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h1
      refine ⟨rfl, ?_⟩
      show Expr.stripPis (n + 1) e = none
      cases e with
      | forallE d b =>
        obtain ⟨ty, b', hv, -⟩ := decodeE_forallE_inv hd
        exact absurd (by simpa using htag.mpr ⟨ty, b', hv⟩) htg
      | _ => rfl

theorem view_forallE_of_denote_bs' {st : Store} {h : Handle} {d b : Expr}
    (hd : st.decodeE h = some (.forallE d b)) : ∃ ty b', st.viewE? h = some (.forallE ty b') := by
  obtain ⟨ty, b', hv, -⟩ := decodeE_forallE_inv hd
  exact ⟨ty, b', hv⟩

theorem view_const_of_denote_bs' {st : Store} {h : Handle} {n : Name} {us : List Level}
    (hd : st.decodeE h = some (.const n us)) : ∃ nh ush, st.viewE? h = some (.const nh ush) := by
  obtain ⟨nh, ush, hv, -⟩ := decodeE_const_inv hd
  exact ⟨nh, ush, hv⟩

/-! ### Name-handle lists -/

theorem denoteNListE_ext_bs' {st st' : Store} (hx : Store.Ext st st') :
    ∀ (xs : List Handle) (ys : List Name), denoteNList st xs = some ys →
      denoteNList st' xs = some ys
  | [], _, h => h
  | b :: bs, ys, h => by
    simp only [denoteNList] at h ⊢
    cases hb : st.decodeN b with
    | none => rw [hb] at h; simp at h
    | some x =>
      cases hr : denoteNList st bs with
      | none => rw [hb, hr] at h; simp at h
      | some zs =>
        rw [hb, hr] at h
        rw [decodeN_ext hx hb, denoteNListE_ext_bs' hx bs zs hr]
        exact h

theorem denoteNList_cons_inv_bs' {st : Store} {h : Handle} {hs : List Handle} {ys : List Name}
    (hd : denoteNList st (h :: hs) = some ys) :
    ∃ y ys', ys = y :: ys' ∧ st.decodeN h = some y ∧ denoteNList st hs = some ys' := by
  simp only [denoteNList] at hd
  cases hb : st.decodeN h with
  | none => rw [hb] at hd; simp at hd
  | some x =>
    cases hr : denoteNList st hs with
    | none => rw [hb, hr] at hd; simp at hd
    | some zs =>
      rw [hb, hr] at hd
      exact ⟨x, zs, (Option.some.inj hd).symm, rfl, rfl⟩

theorem denoteNList_length_bs' {st : Store} :
    ∀ (xs : List Handle) (ys : List Name), denoteNList st xs = some ys → xs.length = ys.length
  | [], ys, h => by
    simp only [denoteNList, Option.some.injEq] at h
    subst h; rfl
  | x :: xs, ys, h => by
    obtain ⟨y, ys', rfl, -, h2⟩ := denoteNList_cons_inv_bs' h
    simp [denoteNList_length_bs' xs ys' h2]

theorem findIdx_handle_eq_bs' {st : Store} (hwf : st.WF) {n : Handle} {nm : Name}
    (hn : st.decodeN n = some nm) :
    ∀ {names : List Handle} {namesP : List Name}, denoteNList st names = some namesP →
      names.findIdx? (· == n) = namesP.findIdx? (· == nm)
  | [], namesP, h => by
    simp only [denoteNList, Option.some.injEq] at h
    subst h; rfl
  | a :: as, namesP, h => by
    obtain ⟨y, ys', rfl, ha, has⟩ := denoteNList_cons_inv_bs' h
    rw [List.findIdx?_cons, List.findIdx?_cons, findIdx_handle_eq_bs' hwf hn has,
      beq_decodeN hwf ha hn]

theorem contains_handle_eq_bs' {st : Store} (hwf : st.WF) {n : Handle} {nm : Name}
    (hn : st.decodeN n = some nm) :
    ∀ {bs : List Handle} {bsP : List Name}, denoteNList st bs = some bsP →
      bs.contains n = bsP.contains nm
  | [], bsP, h => by
    simp only [denoteNList, Option.some.injEq] at h
    subst h; rfl
  | a :: as, bsP, h => by
    obtain ⟨y, ys', rfl, ha, has⟩ := denoteNList_cons_inv_bs' h
    simp only [List.contains_cons, contains_handle_eq_bs' hwf hn has]
    rw [beq_decodeN hwf hn ha]

theorem denoteNList_contains_bs' {st : Store} (hwf : st.WF) (bs : List Handle) (bsP : List Name)
    (hb : denoteNList st bs = some bsP) (n : Handle) (nm : Name) (hn : st.decodeN n = some nm) :
    bs.contains n = bsP.contains nm :=
  contains_handle_eq_bs' hwf hn hb

theorem beq_nhandleList_eq_bs' {st : Store} (hwf : st.WF) :
    ∀ {as bs : List Handle} {asP bsP : List Name}, denoteNList st as = some asP →
      denoteNList st bs = some bsP → (as == bs) = (asP == bsP)
  | [], [], _, _, ha, hb => by
    simp only [denoteNList, Option.some.injEq] at ha hb
    subst ha hb; rfl
  | [], b :: bs, _, _, ha, hb => by
    simp only [denoteNList, Option.some.injEq] at ha
    obtain ⟨y, ys', rfl, -, -⟩ := denoteNList_cons_inv_bs' hb
    subst ha; rfl
  | a :: as, [], _, _, ha, hb => by
    simp only [denoteNList, Option.some.injEq] at hb
    obtain ⟨y, ys', rfl, -, -⟩ := denoteNList_cons_inv_bs' ha
    subst hb; rfl
  | a :: as, b :: bs, _, _, ha, hb => by
    obtain ⟨x, xs', rfl, hax, has⟩ := denoteNList_cons_inv_bs' ha
    obtain ⟨y, ys', rfl, hby, hbs⟩ := denoteNList_cons_inv_bs' hb
    simp only [List.cons_beq_cons, beq_nhandleList_eq_bs' hwf has hbs, beq_decodeN hwf hax hby]

/-! ### Constant values -/

theorem denoteCV_name_bs' {st : Store} {c : CValH} {cP : ConstantVal}
    (h : Store.decCV st c = some cP) : st.decodeN c.name = some cP.name := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
  exact ha

theorem denoteCV_lps_bs' {st : Store} {c : CValH} {cP : ConstantVal}
    (h : Store.decCV st c = some cP) : denoteNList st c.levelParams = some cP.levelParams := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
  rw [denoteNList_eq_mapM]
  exact hb

theorem denoteCV_type_bs' {st : Store} {c : CValH} {cP : ConstantVal}
    (h : Store.decCV st c = some cP) : st.decodeE c.type = some cP.type := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
  exact hc

theorem denoteRules_ext_bs' {st st' : Store} (hx : Store.Ext st st') :
    ∀ (rs : List RecRuleH) (ys : List RecRule), denoteRules st rs = some ys →
      denoteRules st' rs = some ys := by
  intro rs ys h
  rw [denoteRules_eq_mapM] at h ⊢
  exact mapM_option_ext (fun _ _ hr => decRule_ext hx hr) rs ys h

/-! ### Store steps of the pure grade -/

theorem PStep.of_grows_bs' {s : σ} {st' : Store} (hok : StateOK s) (hwf' : st'.WF)
    (hg : Kept.Grows (IndCtx.store s) st') : PStep s (IndCtx.setStore s st') := by
  have e := (hI (σ := σ)).store_set s st'
  refine ⟨⟨?_, ?_⟩, ?_, fun P env V hk => (hI (σ := σ)).grow hk hg hwf'⟩
  · rw [e]; exact hwf'
  · rw [e]; exact hg.ext.ctx.trans hok.ctx
  · rw [e]; exact hg.ext

theorem intern_run_bs' {v : Node} {s s' : σ} {h : Handle}
    (hrun : (intern v : AM σ Handle) s = .ok (h, s')) :
    ∃ st', (IndCtx.store s).intern v = some (h, st') ∧ s' = IndCtx.setStore s st' := by
  unfold intern at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_run_bs' h1
  cases hf : (IndCtx.store s₁).intern v with
  | none => rw [hf] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨a', st'⟩ := p
    rw [hf] at h2
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
    have e3 := AM.modify_ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨st', rfl, e3⟩

theorem intern_pstep_bs' {v : Node} {s s' : σ} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : (intern v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern v = some (h, IndCtx.store s') := by
  obtain ⟨st', hi, rfl⟩ := intern_run_bs' hrun
  have hg := Kept.intern_grows hok.wf hk hi
  obtain ⟨hwf', -, -, -⟩ := intern_spec hok.wf hk hi
  refine ⟨PStep.of_grows_bs' hok hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hi

theorem zeroLevel_run_bs' {s s' : σ} {z : Handle} (hok : StateOK s)
    (hrun : (zeroLevel : AM σ Handle) s = .ok (z, s')) :
    PStep s s' ∧ Store.decodeL (IndCtx.store s') z = some .zero := by
  obtain ⟨p, hi⟩ := intern_pstep_bs' (v := .l .zero) hok trivial hrun
  exact ⟨p, (mkLZero_spec hok.wf hi).2.2⟩

theorem internS_run_bs' {s s' : σ} {x : String} {h : Handle} (hok : StateOK s)
    (hrun : (internS x : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeS (IndCtx.store s') h = some x := by
  obtain ⟨p, hi⟩ := intern_pstep_bs' (v := .s x) hok trivial hrun
  exact ⟨p, (internS_spec hok.wf hi).2.2⟩

theorem internNAnon_run_bs' {s s' : σ} {h : Handle} (hok : StateOK s)
    (hrun : (internNNode NodeN.anonymous : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeN (IndCtx.store s') h = some .anonymous := by
  obtain ⟨p, hi⟩ := intern_pstep_bs' (v := .n .anonymous) hok trivial hrun
  exact ⟨p, (mkNAnon_spec hok.wf hi).2.2⟩

theorem internNStr_run_bs' {s s' : σ} {p x h : Handle} {np : Name} {sx : String}
    (hok : StateOK s) (hp : Store.decodeN (IndCtx.store s) p = some np)
    (hx : Store.decodeS (IndCtx.store s) x = some sx)
    (hrun : (internNNode (.str p x) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeN (IndCtx.store s') h = some (.str np sx) := by
  have hk : (IndCtx.store s).KidsOK (.n (.str p x)) := by
    simp only [Store.KidsOK, hp, hx, Option.isSome_some, and_self]
  obtain ⟨q, hi⟩ := intern_pstep_bs' hok hk hrun
  exact ⟨q, (mkNStr_spec hok.wf hp hx hi).2.2⟩

theorem internNNum_run_bs' {s s' : σ} {p h : Handle} {k : Nat} {np : Name}
    (hok : StateOK s) (hp : Store.decodeN (IndCtx.store s) p = some np)
    (hrun : (internNNode (.num p k) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeN (IndCtx.store s') h = some (.num np k) := by
  have hk : (IndCtx.store s).KidsOK (.n (.num p k)) := by
    simp only [Store.KidsOK, hp, Option.isSome_some]
  obtain ⟨q, hi⟩ := intern_pstep_bs' hok hk hrun
  exact ⟨q, (mkNNum_spec hok.wf hp hi).2.2⟩

theorem internStrN_run_bs' {s s' : σ} {n h : Handle} {nm : Name} {x : String} (hok : StateOK s)
    (hn : Store.decodeN (IndCtx.store s) n = some nm)
    (hrun : (do internNNode (.str n (← internS x)) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeN (IndCtx.store s') h = some (nm.str x) := by
  obtain ⟨sh, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, hs⟩ := internS_run_bs' hok h1
  obtain ⟨p2, hd⟩ := internNStr_run_bs' p1.ok (decodeN_ext p1.ext hn) hs h2
  exact ⟨p1.trans p2, hd⟩

theorem internName_run_bs' : ∀ (n : Name) {s s' : σ} {h : Handle}, StateOK s →
    (internName n : AM σ Handle) s = .ok (h, s') →
    PStep s s' ∧ Store.decodeN (IndCtx.store s') h = some n
  | .anonymous, s, s', h, hok, hrun => by
    simp only [internName] at hrun
    exact internNAnon_run_bs' hok hrun
  | .str pre x, s, s', h, hok, hrun => by
    simp only [internName] at hrun
    obtain ⟨p, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, hp⟩ := internName_run_bs' pre hok h1
    obtain ⟨sh, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨p2, hs⟩ := internS_run_bs' p1.ok h3
    obtain ⟨p3, hd⟩ := internNStr_run_bs' p2.ok (decodeN_ext p2.ext hp) hs h4
    exact ⟨(p1.trans p2).trans p3, hd⟩
  | .num pre k, s, s', h, hok, hrun => by
    simp only [internName] at hrun
    obtain ⟨p, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, hp⟩ := internName_run_bs' pre hok h1
    obtain ⟨p2, hd⟩ := internNNum_run_bs' p1.ok hp h2
    exact ⟨p1.trans p2, hd⟩

theorem internNames_run_bs' : ∀ (ns : List Name) {s s' : σ} {hs : List Handle}, StateOK s →
    (ns.mapM internName : AM σ (List Handle)) s = .ok (hs, s') →
    PStep s s' ∧ denoteNL (IndCtx.store s') hs ns
  | [], s, s', hs, hok, hrun => by
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, trivial⟩
  | n :: ns, s, s', hs, hok, hrun => by
    simp only [List.mapM_cons] at hrun
    obtain ⟨h, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, hd⟩ := internName_run_bs' n hok h1
    obtain ⟨t, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨p2, ht⟩ := internNames_run_bs' ns p1.ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨p1.trans p2, decodeN_ext p2.ext hd, ht⟩

theorem denoteNL_toList_bs' {st : Store} :
    ∀ (hs : List Handle) (ns : List Name), denoteNL st hs ns → denoteNList st hs = some ns
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | h :: hs, n :: ns, hd => by
    simp only [denoteNList, hd.1, denoteNL_toList_bs' hs ns hd.2]

theorem lvlEq?_run_bs' {P env : Env} {V : EnvV} {s s' : σ} {u v : Handle} {lu lv : Level}
    {r : Option Bool} (hk : KOK P env V s) (hu : Store.decodeL (IndCtx.store s) u = some lu)
    (hv : Store.decodeL (IndCtx.store s) v = some lv) (hrun : (lvlEq? u v : AM σ _) s = .ok (r, s')) :
    PStep s s' ∧ r = some (Level.isEquiv lu lv) := by
  obtain ⟨hk', hx, hr⟩ := (hI (σ := σ)).isEquivL hk hu hv hrun
  refine ⟨⟨⟨(hI (σ := σ)).wf hk', (hI (σ := σ)).ctx hk'⟩, hx, fun P' env' V' hk2 => ?_⟩, hr⟩
  exact ((hI (σ := σ)).isEquivL hk2 hu hv hrun).1

theorem mapM_pstep_bs' {α β γ : Type} (f : α → AM σ β) (g : α → γ)
    (R : Store → β → γ → Prop) (P : α → Store → Prop)
    (hRx : ∀ {st st' : Store} {b : β} {c : γ}, Store.Ext st st' → R st b c → R st' b c)
    (hPx : ∀ {a : α} {st st' : Store}, Store.Ext st st' → P a st → P a st')
    (hf : ∀ (a : α) (s₀ s' : σ) (b : β), StateOK s₀ → P a (IndCtx.store s₀) →
      f a s₀ = .ok (b, s') → PStep s₀ s' ∧ R (IndCtx.store s') b (g a)) :
    ∀ (xs : List α) (s₀ s' : σ) (bs : List β), StateOK s₀ →
      (∀ a ∈ xs, P a (IndCtx.store s₀)) → xs.mapM f s₀ = .ok (bs, s') →
      PStep s₀ s' ∧ ListRel R (IndCtx.store s') bs (xs.map g) := by
  intro xs
  induction xs with
  | nil =>
    intro s₀ s' bs hok _ hrun
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, trivial⟩
  | cons a as ih =>
    intro s₀ s' bs hok hP hrun
    simp only [List.mapM_cons] at hrun
    obtain ⟨b, s1, k1, hz1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hb⟩ := hf a s₀ s1 b hok (hP a (by simp)) k1
    obtain ⟨cs, s2, k2, hz2⟩ := AM.bind_ok hz1
    obtain ⟨p2, hcs⟩ := ih s1 s2 cs p1.ok
      (fun a' ha' => hPx p1.ext (hP a' (List.mem_cons_of_mem _ ha'))) k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hz2
    exact ⟨p1.trans p2, hRx p2.ext hb, hcs⟩

theorem denoteEList_length_bs' {st : Store} :
    ∀ {bs : List Handle} {xs : List Expr}, denoteEList st bs = some xs → bs.length = xs.length
  | [], xs, h => by
    simp only [denoteEList, Option.some.injEq] at h
    subst h; rfl
  | b :: bs, xs, h => by
    simp only [denoteEList] at h
    cases hb : st.decodeE b with
    | none => rw [hb] at h; simp at h
    | some x =>
      cases hr : denoteEList st bs with
      | none => rw [hb, hr] at h; simp at h
      | some ys =>
        rw [hb, hr] at h
        obtain rfl := (Option.some.inj h).symm
        simp [denoteEList_length_bs' hr]

theorem denoteCtors3_length_bs' {st : Store} :
    ∀ {cs : List (CValH × Nat × Nat)} {csP : List (ConstantVal × Nat × Nat)},
      denoteCtors3 st cs = some csP → cs.length = csP.length
  | [], csP, h => by
    simp only [denoteCtors3, Option.some.injEq] at h
    subst h; rfl
  | (cv, a, b) :: cs, csP, h => by
    simp only [denoteCtors3] at h
    cases h1 : Store.decCV st cv with
    | none => rw [h1] at h; simp at h
    | some x =>
      cases h2 : denoteCtors3 st cs with
      | none => rw [h1, h2] at h; simp at h
      | some xs =>
        rw [h1, h2] at h
        obtain rfl := (Option.some.inj h).symm
        simp [denoteCtors3_length_bs' h2]

theorem numCtorsOf_spec {st : Store} :
    ∀ {ms : List Ind.MemberShape} {msP : List ConLeche.MemberShape},
      ms.mapM (dMember st) = some msP → Ind.numCtorsOf ms = ConLeche.numCtorsOf msP := by
  intro ms
  induction ms with
  | nil =>
    intro msP h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | cons m ms ih =>
    intro msP h
    obtain ⟨mP, msP', rfl, hm, hms⟩ := mapM_option_cons_inv h
    obtain ⟨-, -, hcs, -⟩ := dMember_inv hm
    simp only [Ind.numCtorsOf, ConLeche.numCtorsOf, ih hms,
      ConLeche.option_mapM_length (f := dCtor st) hcs]

theorem BlockShape.k_spec {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    (h : dShape st p = some pP) : p.k = pP.k := by
  obtain ⟨hms, -, -, -, -, -, -⟩ := dShape_inv h
  simp only [Ind.BlockShape.k, ConLeche.BlockShape.k, ConLeche.option_mapM_length hms]

theorem BlockShape.numCtors_spec {st : Store} {p : Ind.BlockShape}
    {pP : ConLeche.BlockShape} (h : dShape st p = some pP) :
    p.numCtors = pP.numCtors := by
  obtain ⟨hms, -, -, -, -, -, -⟩ := dShape_inv h
  exact numCtorsOf_spec hms

theorem BlockShape.derivedFlags_spec {st : Store} {p : Ind.BlockShape}
    {pP : ConLeche.BlockShape} (h : dShape st p = some pP) (i : Nat) :
    p.derivedFlags i = pP.derivedFlags i := by
  obtain ⟨hms, -, -, -, -, hlg, hip⟩ := dShape_inv h
  have hg := mapM_option_getElem?_bind hms i
  have hlen := ConLeche.option_mapM_length hms
  have hd0c : (default : ConLeche.MemberShape).ctors = [] := rfl
  have hd0n : (default : ConLeche.MemberShape).nIdx = 0 := rfl
  unfold Ind.BlockShape.derivedFlags ConLeche.BlockShape.derivedFlags
  rw [List.getD_eq_getElem?_getD, hg, hlg, hip]
  cases hm : p.members[i]? with
  | none =>
    simp only [Option.bind_none, Option.getD_none, hd0c, hd0n]
    cases pP.isProp <;> simp [hlen]
  | some m =>
    cases hd : dMember st m with
    | none =>
      exfalso
      rw [hm, Option.bind_some, hd] at hg
      have h1 := (List.getElem?_eq_some_iff.mp hm).1
      have h2 := List.getElem?_eq_none_iff.mp hg
      omega
    | some mP =>
      obtain ⟨-, hnI, hcs, -⟩ := dMember_inv hd
      simp only [Option.bind_some, hd, Option.getD_some]
      cases hc : m.ctors with
      | nil =>
        rw [hc] at hcs
        simp only [dCtors, List.mapM_nil, Option.pure_def, Option.some.injEq] at hcs
        rw [← hcs]; cases pP.isProp <;> simp [hlen]
      | cons c rest =>
        rw [hc] at hcs
        obtain ⟨cP, restP, hcsP, hcP, hrestP⟩ := mapM_option_cons_inv hcs
        rw [hcsP]
        cases rest with
        | cons c' rest' =>
          obtain ⟨_, _, rfl, -, -⟩ := mapM_option_cons_inv hrestP
          cases pP.isProp <;> simp [hlen]
        | nil =>
          simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hrestP
          subst hrestP
          simp only [dCtor, Option.map_eq_some_iff] at hcP
          obtain ⟨cv, -, rfl⟩ := hcP
          rw [hnI]
          by_cases hl : p.members.length = 1 <;> cases pP.isProp <;> simp [hlen, hl]

theorem BlockShape.flagsAt_spec {st : Store} {p : Ind.BlockShape}
    {pP : ConLeche.BlockShape} (h : dShape st p = some pP) (i : Nat) :
    p.flagsAt i = pP.flagsAt i := by
  unfold Ind.BlockShape.flagsAt ConLeche.BlockShape.flagsAt
  rw [dShape_flags h, BlockShape.derivedFlags_spec h]
  cases pP.flags <;> rfl

theorem BlockShape.noRules_spec {st : Store} {p : Ind.BlockShape}
    {pP : ConLeche.BlockShape} (h : dShape st p = some pP) :
    p.noRules = pP.noRules := by
  have hlg := (dShape_inv h).2.2.2.2.2.1
  unfold Ind.BlockShape.noRules ConLeche.BlockShape.noRules
  rw [dShape_flags h, hlg]
  cases pP.flags <;> cases pP.large <;> rfl

theorem BlockShape.boundedProp_spec {st : Store} {p : Ind.BlockShape}
    {pP : ConLeche.BlockShape} (h : dShape st p = some pP) :
    p.boundedProp = pP.boundedProp := by
  obtain ⟨-, -, -, -, -, hlg, hip⟩ := dShape_inv h
  unfold Ind.BlockShape.boundedProp ConLeche.BlockShape.boundedProp
  rw [BlockShape.flagsAt_spec h, hlg, hip]
  cases pP.isProp <;> cases pP.large <;> cases (pP.flagsAt 0).isImpredicative <;> rfl

theorem projMembersFrom_spec {st : Store} {p : Ind.BlockShape}
    {pP : ConLeche.BlockShape} (h : dShape st p = some pP) :
    ∀ (i : Nat) (ms : List Ind.MemberShape) (msP : List ConLeche.MemberShape),
      ms.mapM (dMember st) = some msP →
      (Ind.projMembersFrom p i ms).mapM (dMember st) = some (ConLeche.projMembersFrom pP i msP) := by
  intro i ms
  induction ms generalizing i with
  | nil =>
    intro msP hm
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm; rfl
  | cons m ms ih =>
    intro msP hm
    obtain ⟨mP, msP', rfl, hm1, hms⟩ := mapM_option_cons_inv hm
    have ih' := ih (i + 1) msP' hms
    unfold Ind.projMembersFrom ConLeche.projMembersFrom
    dsimp +instances only [Ind.BlockShape.projAllowed, ConLeche.BlockShape.projAllowed]
    rw [BlockShape.flagsAt_spec h]
    split
    · simp only [List.mapM_cons, hm1, ih', Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    · exact ih'

theorem BlockShape.projMembers_spec {st : Store} {p : Ind.BlockShape}
    {pP : ConLeche.BlockShape} (h : dShape st p = some pP) :
    p.projMembers.mapM (dMember st) = some pP.projMembers := by
  exact projMembersFrom_spec h 0 p.members pP.members (dShape_inv h).1

theorem memberNames_go {st : Store} :
    ∀ {ms : List Ind.MemberShape} {msP : List ConLeche.MemberShape},
      ms.mapM (dMember st) = some msP →
      denoteNList st (ms.map (·.cvT.name)) = some (msP.map (·.cvT.name)) := by
  intro ms
  induction ms with
  | nil =>
    intro msP h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | cons m ms ih =>
    intro msP h
    obtain ⟨mP, msP', rfl, hm, hms⟩ := mapM_option_cons_inv h
    obtain ⟨hcv, -, -⟩ := dMember_inv hm
    simp only [List.map_cons, denoteNList, denoteCV_name_bs' hcv, ih hms]

theorem BlockShape.memberNames_spec {st : Store} {p : Ind.BlockShape}
    {pP : ConLeche.BlockShape} (h : dShape st p = some pP) :
    denoteNList st p.memberNames = some pP.memberNames := by
  obtain ⟨hms, -, -, -, -, -, -⟩ := dShape_inv h
  exact memberNames_go hms

theorem BlockShape.nIdxs_spec {st : Store} {p : Ind.BlockShape}
    {pP : ConLeche.BlockShape} (h : dShape st p = some pP) : p.nIdxs = pP.nIdxs := by
  obtain ⟨hms, -, -, -, -, -, -⟩ := dShape_inv h
  simp only [Ind.BlockShape.nIdxs, ConLeche.BlockShape.nIdxs]
  clear h
  generalize pP.members = ms at hms ⊢
  generalize p.members = xs at hms
  induction xs generalizing ms with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hms
    subst hms; rfl
  | cons m xs ih =>
    obtain ⟨mP, msP', rfl, hm, hxs⟩ := mapM_option_cons_inv hms
    simp only [List.map_cons, ih msP' hxs, (dMember_inv hm).2.1]

theorem BlockShape.lps_spec {st : Store} {p : Ind.BlockShape}
    {pP : ConLeche.BlockShape} (h : dShape st p = some pP) :
    denoteNList st p.lps = some pP.lps := by
  obtain ⟨hms, -, -, -, -, -, -⟩ := dShape_inv h
  simp only [Ind.BlockShape.lps, ConLeche.BlockShape.lps]
  generalize pP.members = ms at hms ⊢
  cases hm : p.members with
  | nil =>
    rw [hm] at hms
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hms
    subst hms; rfl
  | cons m xs =>
    rw [hm] at hms
    obtain ⟨mP, msP', rfl, hm, -⟩ := mapM_option_cons_inv hms
    obtain ⟨hcv, -, -⟩ := dMember_inv hm
    simpa using denoteCV_lps_bs' hcv

theorem BlockShape.allCtors_spec {st : Store} {p : Ind.BlockShape}
    {pP : ConLeche.BlockShape} (h : dShape st p = some pP) :
    dCtors st p.allCtors = some pP.allCtors := by
  obtain ⟨hms, -, -, -, -, -, -⟩ := dShape_inv h
  simp only [Ind.BlockShape.allCtors, ConLeche.BlockShape.allCtors]
  clear h
  generalize pP.members = ms at hms ⊢
  generalize p.members = xs at hms
  induction xs generalizing ms with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hms
    subst hms; rfl
  | cons m xs ih =>
    obtain ⟨mP, msP', rfl, hm, hxs⟩ := mapM_option_cons_inv hms
    obtain ⟨-, -, hcs, -⟩ := dMember_inv hm
    have h2 := ih msP' hxs
    simp only [dCtors] at h2 hcs ⊢
    simp only [List.map_cons, List.flatten_cons, List.mapM_append, hcs, h2,
      Option.bind_eq_bind, Option.pure_def, Option.bind_some]

/-! ## `withSort` -/

theorem isProp_match_eq (b : Bool) :
    (match some b with
      | some true => true
      | some false => false
      | none => false) = b := by
  cases b <;> rfl

theorem lvlEqZero_run {env : Env} {fe : EnvV}
    {s₀ s s₁ s' : σ} {y z : Handle} {sP : Level} {v : Option Bool}
    (hc : CheckOK Pf env fe s₀) (q : PStep s₀ s) (hy : Store.decodeL (IndCtx.store s) y = some sP)
    (hz : Ind.zeroLevel s = .ok (z, s₁)) (hr : Ind.lvlEq? y z s₁ = .ok (v, s')) :
    PStep s₀ s' ∧ v = some (Level.isEquiv sP .zero) := by
  obtain ⟨pz, hzl⟩ := zeroLevel_run_bs' q.ok hz
  have hk := (q.trans pz).kok _ _ _ hc.kok
  obtain ⟨pr, ha⟩ := lvlEq?_run_bs' hk (decodeL_ext pz.ext hy) hzl hr
  exact ⟨(q.trans pz).trans pr, ha⟩

theorem BlockShape.withSort_spec {env : Env} (fe : EnvV)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape) (s : Handle) (sP : Level) :
    CSpec σ Pf env fe (fun st => dShape st p = some pP ∧ Store.decodeL st s = some sP)
      (Ind.BlockShape.withSort p s)
      (fun st r => dShape st r = some (pP.withSort sP)) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hp, hs⟩ := hpre
  simp only [Ind.BlockShape.withSort] at hrun
  obtain ⟨z, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨a, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨q, ha⟩ := lvlEqZero_run hok (PStep.refl hok.state) hs h1 h3
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
  refine ⟨q.toCore hok, ?_⟩
  obtain ⟨hms, hrs, hnP, hel, -, hlg, -⟩ := dShape_inv (dShape_ext q.ext _ _ hp)
  simp only [dShape, hms, hrs, hnP, hel, hlg, decodeL_ext q.ext hs, ha,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, dShape_flags hp]
  simp only [ConLeche.BlockShape.withSort]
  generalize Level.isEquiv sP Level.zero = v
  cases v <;> rfl

/-! ## The split -/

def dRecT (st : Store) (r : CValH × Nat × Nat × Bool × List RecRuleH) :
    Option (ConstantVal × Nat × Nat × Bool × List RecRule) := do
  let cv ← Store.decCV st r.1
  let rules ← denoteRules st r.2.2.2.2
  pure (cv, r.2.1, r.2.2.1, r.2.2.2.1, rules)

theorem dRecT_ext : DExt dRecT := by
  intro st st' hx r y h
  simp only [dRecT, Option.bind_eq_bind, Option.pure_def] at h ⊢
  cases h1 : Store.decCV st r.1 with
  | none => rw [h1] at h; exact nomatch h
  | some cv =>
  cases h2 : denoteRules st r.2.2.2.2 with
  | none => rw [h1, h2] at h; exact nomatch h
  | some rules =>
  rw [h1, h2] at h
  rw [decCV_ext hx h1, denoteRules_ext_bs' hx _ _ h2]
  exact h

theorem dRecT_inv {st : Store} {r : CValH × Nat × Nat × Bool × List RecRuleH}
    {q : ConstantVal × Nat × Nat × Bool × List RecRule} (h : dRecT st r = some q) :
    Store.decCV st r.1 = some q.1 ∧ r.2.1 = q.2.1 ∧ r.2.2.1 = q.2.2.1 ∧
      denoteRules st r.2.2.2.2 = some q.2.2.2.2 ∧ r.2.2.2.1 = q.2.2.2.1 := by
  simp only [dRecT, Option.bind_eq_bind, Option.pure_def] at h
  cases h1 : Store.decCV st r.1 with
  | none => rw [h1] at h; exact nomatch h
  | some cv =>
  cases h2 : denoteRules st r.2.2.2.2 with
  | none => rw [h1, h2] at h; exact nomatch h
  | some rules =>
  rw [h1, h2] at h
  obtain rfl := (Option.some.inj h).symm
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem denoteCIList_cons_inv {st : Store} {c : CInfoH} {cs : List CInfoH}
    {xs : List ConstantInfo} (h : denoteCIList st (c :: cs) = some xs) :
    ∃ x xs', xs = x :: xs' ∧ Store.decCI st c = some x ∧
      denoteCIList st cs = some xs' := by
  simp only [denoteCIList] at h
  cases hc : Store.decCI st c with
  | none => rw [hc] at h; simp at h
  | some x =>
    cases hcs : denoteCIList st cs with
    | none => rw [hc, hcs] at h; simp at h
    | some xs' =>
      rw [hc, hcs] at h
      exact ⟨x, xs', (Option.some.inj h).symm, rfl, rfl⟩

def CIShape (st : Store) : CInfoH → ConstantInfo → Prop
  | .axiomInfo _, .axiomInfo _ => True
  | .defnInfo _ _ _, .defnInfo _ _ _ => True
  | .thmInfo _, .thmInfo _ => True
  | .indInfo v _, .indInfo cv _ => Store.decCV st v = some cv
  | .ctorInfo v a b _, .ctorInfo cv a' b' _ => Store.decCV st v = some cv ∧ a = a' ∧ b = b'
  | .recInfo v a b k rs, .recInfo cv a' b' k' rs' =>
    Store.decCV st v = some cv ∧ a = a' ∧ b = b' ∧ k = k' ∧
      denoteRules st rs = some rs'
  | _, _ => False

theorem denoteCI_shape {st : Store} {c : CInfoH} {x : ConstantInfo}
    (h : Store.decCI st c = some x) : CIShape st c x := by
  cases c with
  | axiomInfo v =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨cv, _, rfl⟩ := h; trivial
  | defnInfo v e hint =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨cv, _, x, _, rfl⟩ := h; trivial
  | thmInfo v =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨cv, _, rfl⟩ := h; trivial
  | indInfo v caps =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨cv, hcv, x, _, rfl⟩ := h; exact hcv
  | ctorInfo v a b T =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨cv, hcv, x, _, rfl⟩ := h; exact ⟨hcv, rfl, rfl⟩
  | recInfo v a b k rs =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨cv, hcv, x, hx, rfl⟩ := h
    exact ⟨hcv, rfl, rfl, rfl, by rw [denoteRules_eq_mapM]; exact hx⟩

theorem blockSplitRecs_spec (st : Store) :
    ∀ (block : List CInfoH) (blockP : List ConstantInfo),
      denoteCIList st block = some blockP →
      ROp (fun q st r => r.mapM (dRecT st) = some q) (ConLeche.blockSplitRecs blockP) st
        (Ind.blockSplitRecs block) := by
  intro block
  induction block with
  | nil =>
    intro blockP h
    simp only [denoteCIList, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl⟩
  | cons c cs ih =>
    intro blockP h
    obtain ⟨x, xs, rfl, hc, hcs⟩ := denoteCIList_cons_inv h
    have hsh := denoteCI_shape hc
    cases c <;> cases x <;> (try exact hsh.elim) <;> (try rfl)
    rename_i v mI rP k rs cv mI' rP' k' rs'
    obtain ⟨hv, rfl, rfl, rfl, hr⟩ := hsh
    have hih := ih xs hcs
    simp only [Ind.blockSplitRecs, ConLeche.blockSplitRecs]
    cases ha : Ind.blockSplitRecs cs with
    | none =>
      rw [ha] at hih
      simp only [ROp] at hih
      simp only [hih, Option.map_none]
      rfl
    | some a =>
      rw [ha] at hih
      obtain ⟨b, hb, hrel⟩ := hih
      simp only [hb, Option.map_some]
      refine ⟨_, rfl, mapM_option_cons ?_ hrel⟩
      simp only [dRecT, hv, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem blockSplitCtors_spec (st : Store) :
    ∀ (block : List CInfoH) (blockP : List ConstantInfo),
      denoteCIList st block = some blockP →
      ROp (fun q st r => denoteCtors3 st r.1 = some q.1 ∧ r.2.mapM (dRecT st) = some q.2)
        (ConLeche.blockSplitCtors blockP) st (Ind.blockSplitCtors block) := by
  intro block
  induction block with
  | nil =>
    intro blockP h
    simp only [denoteCIList, Option.some.injEq] at h
    subst h
    exact ⟨([], []), rfl, rfl, rfl⟩
  | cons c cs ih =>
    intro blockP h
    have hR := blockSplitRecs_spec st _ _ h
    obtain ⟨x, xs, rfl, hc, hcs⟩ := denoteCIList_cons_inv h
    have hsh := denoteCI_shape hc
    by_cases hk : ∃ v a b t, c = .ctorInfo v a b t
    · obtain ⟨v, a, b, t, rfl⟩ := hk
      cases x <;> (try exact hsh.elim)
      rename_i cv a' b' t'
      obtain ⟨hv, rfl, rfl⟩ := hsh
      have hih := ih xs hcs
      simp only [Ind.blockSplitCtors, ConLeche.blockSplitCtors]
      cases ha : Ind.blockSplitCtors cs with
      | none =>
        rw [ha] at hih
        simp only [ROp] at hih
        simp only [hih, Option.map_none]
        rfl
      | some a =>
        rw [ha] at hih
        obtain ⟨b, hb, h1, h2⟩ := hih
        simp only [hb, Option.map_some]
        refine ⟨_, rfl, ?_, h2⟩
        simp only [denoteCtors3, hv, h1]
    · have e1 : Ind.blockSplitCtors (c :: cs) =
          (match Ind.blockSplitRecs (c :: cs) with
           | some rs => some ([], rs)
           | none => none) := by
        cases c <;> first | rfl | exact absurd ⟨_, _, _, _, rfl⟩ hk
      have e2 : ConLeche.blockSplitCtors (x :: xs) =
          (ConLeche.blockSplitRecs (x :: xs)).map fun rs => ([], rs) := by
        cases c <;> cases x <;> (try exact hsh.elim) <;> first | rfl | exact absurd ⟨_, _, _, _, rfl⟩ hk
      rw [e1, e2]
      cases ha : Ind.blockSplitRecs (c :: cs) with
      | none =>
        rw [ha] at hR
        simp only [ROp] at hR
        simp only [hR, Option.map_none]
        rfl
      | some a =>
        rw [ha] at hR
        obtain ⟨b, hb, h1⟩ := hR
        simp only [hb, Option.map_some]
        exact ⟨_, rfl, rfl, h1⟩

@[expose] def RSplit (q : List ConstantVal × List (ConstantVal × Nat × Nat) ×
      List (ConstantVal × Nat × Nat × Bool × List RecRule)) (st : Store)
    (r : List CValH × List (CValH × Nat × Nat) ×
      List (CValH × Nat × Nat × Bool × List RecRuleH)) : Prop :=
  r.1.mapM (Store.decCV st) = some q.1 ∧ denoteCtors3 st r.2.1 = some q.2.1 ∧
    r.2.2.mapM (dRecT st) = some q.2.2

theorem blockSplit_spec (st : Store) :
    ∀ (block : List CInfoH) (blockP : List ConstantInfo),
      denoteCIList st block = some blockP →
      ROp RSplit (ConLeche.blockSplit blockP) st (Ind.blockSplit block) := by
  intro block
  induction block with
  | nil =>
    intro blockP h
    simp only [denoteCIList, Option.some.injEq] at h
    subst h
    exact ⟨([], [], []), rfl, rfl, rfl, rfl⟩
  | cons c cs ih =>
    intro blockP h
    have hC := blockSplitCtors_spec st _ _ h
    obtain ⟨x, xs, rfl, hc, hcs⟩ := denoteCIList_cons_inv h
    have hsh := denoteCI_shape hc
    by_cases hk : ∃ v caps, c = .indInfo v caps
    · obtain ⟨v, caps, rfl⟩ := hk
      cases x <;> (try exact hsh.elim)
      rename_i cv caps'
      have hih := ih xs hcs
      simp only [Ind.blockSplit, ConLeche.blockSplit]
      cases ha : Ind.blockSplit cs with
      | none =>
        rw [ha] at hih
        simp only [ROp] at hih
        simp only [hih, Option.map_none]
        rfl
      | some a =>
        rw [ha] at hih
        obtain ⟨b, hb, h1, h2, h3⟩ := hih
        simp only [hb, Option.map_some]
        exact ⟨_, rfl, mapM_option_cons hsh h1, h2, h3⟩
    · have e1 : Ind.blockSplit (c :: cs) =
          (match Ind.blockSplitCtors (c :: cs) with
           | some q => some ([], q.1, q.2)
           | none => none) := by
        cases c <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hk
      have e2 : ConLeche.blockSplit (x :: xs) =
          (ConLeche.blockSplitCtors (x :: xs)).map fun q => ([], q.1, q.2) := by
        cases c <;> cases x <;> (try exact hsh.elim) <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hk
      rw [e1, e2]
      cases ha : Ind.blockSplitCtors (c :: cs) with
      | none =>
        rw [ha] at hC
        simp only [ROp] at hC
        simp only [hC, Option.map_none]
        rfl
      | some a =>
        rw [ha] at hC
        obtain ⟨b, hb, h1, h2⟩ := hC
        simp only [hb, Option.map_some]
        exact ⟨_, rfl, rfl, h1, h2⟩

/-! ## The per-member readers -/

theorem recTargetOf_spec (names : List Handle) (namesP : List ConLeche.Name) (mI : Nat)
    (ty : Handle) (tyP : Expr) :
    PSpec σ (fun st => denoteNList st names = some namesP ∧
        Store.decodeE st ty = some tyP)
      (Ind.recTargetOf names mI ty) (RV (ConLeche.recTargetOf namesP mI tyP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hN, hd⟩ := hp
  have hlen := denoteNList_length_bs' _ _ hN
  simp only [Ind.recTargetOf] at hrun
  obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hbp⟩ := stripPis_run_bs' mI hok hd h1
  cases o with
  | none =>
    simp only [ROp] at hbp
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    refine ⟨PStep.refl hok, ?_⟩
    show names.length = _
    simp only [ConLeche.recTargetOf, hbp, hlen]
  | some q =>
    obtain ⟨bs, e⟩ := q
    obtain ⟨⟨xs, x⟩, hsp, -, hx⟩ := hbp
    dsimp only at h2 hx
    obtain ⟨t, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨rfl, htag, -, -⟩ := tagOf_run_bs' h3
    by_cases htg : (t == ETag.forallE) = true
    · rw [ite_eq_left htg] at h4
      obtain ⟨ty', b', hv⟩ := htag.mp (by simpa using htg)
      obtain ⟨o, s₃, h5, h6⟩ := AM.bind_ok h4
      obtain ⟨rfl, ho⟩ := viewBind_run_bs' h5
      rw [ho ty' b' hv] at h6
      obtain ⟨dP, bP, rfl, hdd, -⟩ := denote_forallE_inv_bs' hok.wf hv hx
      dsimp only at h6
      obtain ⟨hh, s₄, h7, h8⟩ := AM.bind_ok h6
      obtain ⟨rfl, hhd⟩ := getAppFn_run_bs' _ hok hdd h7
      obtain ⟨t2, s₅, h9, h10⟩ := AM.bind_ok h8
      obtain ⟨rfl, -, htag2, -⟩ := tagOf_run_bs' h9
      by_cases htc : (t2 == ETag.const) = true
      · rw [ite_eq_left htc] at h10
        obtain ⟨n', us', hv2⟩ := htag2.mp (by simpa using htc)
        obtain ⟨o, s₆, h11, h12⟩ := AM.bind_ok h10
        obtain ⟨rfl, ho2⟩ := viewConst_run_bs' h11
        rw [ho2 n' us' hv2] at h12
        obtain ⟨nm, ls, hc, hn, -⟩ := denote_const_inv_bs' hok.wf hv2 hhd
        dsimp only at h12
        have hf := findIdx_handle_eq_bs' hok.wf hn hN
        cases hfi : names.findIdx? (· == n') with
        | none =>
          rw [hfi] at h12
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h12
          refine ⟨PStep.refl hok, ?_⟩
          show names.length = _
          simp only [ConLeche.recTargetOf, hsp, hc]
          rw [← hf, hfi, hlen]; rfl
        | some t =>
          rw [hfi] at h12
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h12
          refine ⟨PStep.refl hok, ?_⟩
          show _ = ConLeche.recTargetOf namesP mI tyP
          simp only [ConLeche.recTargetOf, hsp, hc]
          rw [← hf, hfi]; rfl
      · rw [ite_eq_right htc] at h10
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h10
        refine ⟨PStep.refl hok, ?_⟩
        show names.length = _
        simp only [ConLeche.recTargetOf, hsp]
        rw [hlen]
        generalize hg : dP.getAppFn = g at hhd
        cases g with
        | const c us =>
          obtain ⟨nh, ush, hv2⟩ := view_const_of_denote_bs' hhd
          exact absurd (by simpa using htag2.mpr ⟨nh, ush, hv2⟩) htc
        | _ => rfl
    · rw [ite_eq_right htg] at h4
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
      refine ⟨PStep.refl hok, ?_⟩
      show names.length = _
      simp only [ConLeche.recTargetOf, hsp]
      rw [hlen]
      cases x with
      | forallE d b =>
        obtain ⟨ty', b', hv⟩ := view_forallE_of_denote_bs' hx
        exact absurd (by simpa using htag.mpr ⟨ty', b', hv⟩) htg
      | _ => rfl

def blockCountsTail (nPd k nC nR : Nat) : Option (Nat × Nat) → Option (Nat × Nat)
  | none => none
  | some (mI, rP) =>
    if rP < nC + k || mI < rP then none
    else if rP - (nC + k) == nPd then some (nPd, mI - rP)
    else if k < nR && nPd + nR + nC ≤ rP then some (nPd, mI - rP)
    else none

@[expose] def recCounts (r : Option (ConLeche.Name × Nat × Nat)) : Option (Nat × Nat) :=
  r.map fun q => (q.2.1, q.2.2)

private theorem blockCounts_eq (nPd k nC nR : Nat) (cvTP : ConstantVal)
    (r : Option (ConLeche.Name × Nat × Nat)) :
    (ConLeche.blockCounts nPd k nC nR cvTP r).toOption =
      (match (cvTP.type.piBinders).2 with
       | .sort _ =>
         if nPd ≤ (cvTP.type.piBinders).1.length then
           some (nPd, (cvTP.type.piBinders).1.length - nPd) else none
       | _ => blockCountsTail nPd k nC nR (recCounts r)) := by
  simp only [ConLeche.blockCounts]
  cases h : cvTP.type.piBinders with
  | mk bs body =>
    cases body <;> rcases r with _ | ⟨rn, mI, rP⟩ <;>
      simp only [recCounts, blockCountsTail, Option.map_none, Option.map_some] <;>
      (repeat' split) <;> simp_all [Except.toOption]

theorem blockCounts_spec (nPd k nC nR : Nat) (cvT : CValH) (cvTP : ConstantVal)
    (r : Option (ConLeche.Name × Nat × Nat)) :
    PSpec σ (fun st => Store.decCV st cvT = some cvTP)
      (Ind.blockCounts nPd k nC nR cvT (recCounts r))
      (fun _ x => x.toOption = (ConLeche.blockCounts nPd k nC nR cvTP r).toOption) := by
  intro s₀ s' x hok hcv hrun
  simp only [Ind.blockCounts] at hrun
  obtain ⟨q, s1, k1, hz1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hbs, hbody⟩ :=
    piBinders_spec Ind.coreWalkFuel cvT.type cvTP.type s₀ s1 q hok
      (denoteCV_type_bs' hcv) k1
  obtain ⟨bs, res⟩ := q
  dsimp only at hz1 hbs hbody
  obtain ⟨v, s2, k2, hz2⟩ := AM.bind_ok hz1
  obtain ⟨rfl, hview⟩ := view_run_bs' k2
  have hlen : bs.length = (cvTP.type.piBinders).1.length := denoteEList_length_bs' hbs
  rw [blockCounts_eq]
  cases v
  case sort u =>
    have hEq : ∃ l, (cvTP.type.piBinders).2 = .sort l := by
      have hd := decodeE_of_view p1.ok.wf hview
      rw [hbody] at hd
      cases hl : (IndCtx.store s2).decodeL u with
      | none => simp [hl] at hd
      | some l => simp only [hl, Option.map_some, Option.some.injEq] at hd; exact ⟨l, hd⟩
    obtain ⟨l, hEq⟩ := hEq
    dsimp only at hz2
    rw [hEq, ← hlen]
    split at hz2
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok hz2
      exact ⟨p1, by simp_all [Except.toOption]⟩
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok hz2
      exact ⟨p1, by simp_all [Except.toOption]⟩
  all_goals
    (have hns : ∀ l, (cvTP.type.piBinders).2 ≠ .sort l := by
       intro l hl
       rw [hl] at hbody
       obtain ⟨uh, hv', -⟩ := decodeE_sort_inv hbody
       rw [hview] at hv'
       simp at hv'
     have hm : (match (cvTP.type.piBinders).2 with
         | .sort _ =>
           if nPd ≤ (cvTP.type.piBinders).1.length then
             some (nPd, (cvTP.type.piBinders).1.length - nPd) else none
         | _ => blockCountsTail nPd k nC nR (recCounts r)) =
           blockCountsTail nPd k nC nR (recCounts r) := by
       generalize (cvTP.type.piBinders).2 = e at hns
       cases e <;> first | rfl | exact absurd rfl (hns _)
     rw [hm]
     dsimp only at hz2
     generalize recCounts r = rr at hz2 ⊢
     rcases rr with _ | ⟨mI, rP⟩
     · obtain ⟨rfl, rfl⟩ := AM.pure_ok hz2
       exact ⟨p1, rfl⟩
     · dsimp only at hz2
       simp only [blockCountsTail]
       replace hz2 := AM.bind_ok hz2
       obtain ⟨ck, s3, k3, hz2⟩ := hz2
       obtain ⟨hs3, rfl⟩ := addWord_run_bs' k3
       subst hs3
       split at hz2
       · rename_i hc; obtain ⟨rfl, rfl⟩ := AM.pure_ok hz2
         exact ⟨p1, by simp [hc, Except.toOption]⟩
       · rename_i hc
         split at hz2
         · rename_i hc2; obtain ⟨rfl, rfl⟩ := AM.pure_ok hz2
           exact ⟨p1, by simp [hc, hc2, Except.toOption]⟩
         · rename_i hc2
           split at hz2
           · rename_i hc3
             replace hz2 := AM.bind_ok hz2
             obtain ⟨a1, s4, k4, hz2⟩ := hz2
             obtain ⟨hs4, rfl⟩ := addWord_run_bs' k4
             subst hs4
             replace hz2 := AM.bind_ok hz2
             obtain ⟨a2, s5, k5, hz2⟩ := hz2
             obtain ⟨hs5, rfl⟩ := addWord_run_bs' k5
             subst hs5
             split at hz2
             · rename_i hc4; obtain ⟨rfl, rfl⟩ := AM.pure_ok hz2
               exact ⟨p1, by simp [hc, hc2, hc3, hc4, Except.toOption]⟩
             · rename_i hc4; obtain ⟨rfl, rfl⟩ := AM.pure_ok hz2
               exact ⟨p1, by simp [hc, hc2, hc3, hc4, Except.toOption]⟩
           · rename_i hc3; obtain ⟨rfl, rfl⟩ := AM.pure_ok hz2
             exact ⟨p1, by simp [hc, hc2, hc3, Except.toOption]⟩)

theorem ctorMember?_spec (names : List Handle) (namesP : List ConLeche.Name) (lvls : Handle)
    (lpsP : List ConLeche.Name) (nP : Nat) (c : CValH × Nat)
    (cP : ConstantVal × Nat) :
    PSpec σ (fun st => denoteNList st names = some namesP ∧
        Store.decodeLs st lvls = some (lpsP.map Level.param) ∧ dCtor st c = some cP)
      (Ind.ctorMember? names lvls nP c) (RV (ConLeche.ctorMember? namesP lpsP nP cP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hN, hL, hc⟩ := hp
  simp only [dCtor, Option.map_eq_some_iff] at hc
  obtain ⟨cv, hcv, rfl⟩ := hc
  simp only [Ind.ctorMember?] at hrun
  obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hbp⟩ := stripPis_run_bs' _ hok (denoteCV_type_bs' hcv) h1
  cases o with
  | none =>
    simp only [ROp] at hbp
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    refine ⟨PStep.refl hok, ?_⟩
    show none = _
    simp only [ConLeche.ctorMember?, hbp]
  | some q =>
    obtain ⟨bs, e⟩ := q
    obtain ⟨⟨xs, x⟩, hsp, -, hx⟩ := hbp
    dsimp only at h2 hx
    obtain ⟨hh, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨rfl, hhd⟩ := getAppFn_run_bs' _ hok hx h3
    obtain ⟨p4, h5⟩ := memberIdxAt?_spec names namesP lvls _ hh _ _ s' r hok
      ⟨hN, hL, hhd⟩ h4
    refine ⟨p4, ?_⟩
    simp only [RV] at h5 ⊢
    rw [h5]
    simp only [ConLeche.ctorMember?, hsp]

theorem filterAuxM_pstep {α β : Type} (d : Store → α → Option β) (hd : DExt d)
    (P : Store → Prop) (hP : ∀ {st st' : Store}, Store.Ext st st' → P st → P st')
    (f : α → AM σ Bool) (g : β → Bool)
    (hf : ∀ (a : α) (aP : β) (s₀ s' : σ) (b : Bool), StateOK s₀ → P (IndCtx.store s₀) →
      d (IndCtx.store s₀) a = some aP → f a s₀ = .ok (b, s') → PStep s₀ s' ∧ b = g aP) :
    ∀ (xs : List α) (xsP : List β) (acc : List α) (accP : List β) (s₀ s' : σ)
      (r : List α), StateOK s₀ → P (IndCtx.store s₀) → xs.mapM (d (IndCtx.store s₀)) = some xsP →
      acc.mapM (d (IndCtx.store s₀)) = some accP → List.filterAuxM f xs acc s₀ = .ok (r, s') →
      PStep s₀ s' ∧ r.mapM (d (IndCtx.store s')) = some ((xsP.filter g).reverse ++ accP) := by
  intro xs
  induction xs with
  | nil =>
    intro xsP acc accP s₀ s' r hok _ hxs hacc hrun
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hxs
    subst hxs
    simp only [List.filterAuxM] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, by simpa using hacc⟩
  | cons a as ih =>
    intro xsP acc accP s₀ s' r hok hp hxs hacc hrun
    obtain ⟨aP, asP, rfl, ha, has⟩ := mapM_option_cons_inv hxs
    simp only [List.filterAuxM] at hrun
    obtain ⟨b, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, rfl⟩ := hf a aP s₀ s₁ b hok hp ha h1
    have hacc' : (cond (g aP) (a :: acc) acc).mapM (d (IndCtx.store s₁)) =
        some (cond (g aP) (aP :: accP) accP) := by
      cases g aP
      · exact mapM_option_ext (fun x y h => hd p1.ext x y h) _ _ hacc
      · exact mapM_option_cons (hd p1.ext _ _ ha)
          (mapM_option_ext (fun x y h => hd p1.ext x y h) _ _ hacc)
    obtain ⟨p2, hr⟩ := ih asP _ _ s₁ s' r p1.ok (hP p1.ext hp)
      (mapM_option_ext (fun x y h => hd p1.ext x y h) _ _ has) hacc' h2
    refine ⟨p1.trans p2, ?_⟩
    rw [hr]
    cases hg : g aP <;> simp [hg]

theorem filterM_pstep {α β : Type} (d : Store → α → Option β) (hd : DExt d)
    (P : Store → Prop) (hP : ∀ {st st' : Store}, Store.Ext st st' → P st → P st')
    (f : α → AM σ Bool) (g : β → Bool)
    (hf : ∀ (a : α) (aP : β) (s₀ s' : σ) (b : Bool), StateOK s₀ → P (IndCtx.store s₀) →
      d (IndCtx.store s₀) a = some aP → f a s₀ = .ok (b, s') → PStep s₀ s' ∧ b = g aP)
    (xs : List α) (xsP : List β) (s₀ s' : σ) (r : List α) (hok : StateOK s₀)
    (hp : P (IndCtx.store s₀)) (hxs : xs.mapM (d (IndCtx.store s₀)) = some xsP)
    (hrun : xs.filterM f s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ r.mapM (d (IndCtx.store s')) = some (xsP.filter g) := by
  simp only [List.filterM] at hrun
  obtain ⟨as, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, has⟩ := filterAuxM_pstep d hd P hP f g hf xs xsP [] [] s₀ s₁ as hok hp hxs rfl h1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
  refine ⟨p1, ?_⟩
  simpa using mapM_option_reverse has

theorem ListRel.toMapM {β γ : Type} {d : Store → β → Option γ} {st : Store} :
    ∀ {bs : List β} {cs : List γ}, ListRel (fun st b c => d st b = some c) st bs cs →
      bs.mapM (d st) = some cs := by
  intro bs
  induction bs with
  | nil => intro cs h; cases cs with
    | nil => rfl
    | cons _ _ => exact h.elim
  | cons b bs ih =>
    intro cs h
    cases cs with
    | nil => exact h.elim
    | cons c cs => exact mapM_option_cons h.1 (ih h.2)

theorem blockGroups_spec (names : List Handle) (namesP : List ConLeche.Name) (lvls : Handle)
    (lpsP : List ConLeche.Name) (nP k : Nat) (cs : List (CValH × Nat))
    (csP : List (ConstantVal × Nat)) :
    PSpec σ (fun st => denoteNList st names = some namesP ∧
        Store.decodeLs st lvls = some (lpsP.map Level.param) ∧ dCtors st cs = some csP)
      (Ind.blockGroups names lvls nP k cs)
      (fun st r => r.mapM (dCtors st) = some (ConLeche.blockGroups namesP lpsP nP k csP)) := by
  intro s₀ s' r hok hp hrun
  simp only [Ind.blockGroups] at hrun
  simp only [ConLeche.blockGroups]
  have hPx : ∀ {st st' : Store}, Store.Ext st st' →
      (denoteNList st names = some namesP ∧
        Store.decodeLs st lvls = some (lpsP.map Level.param) ∧ dCtors st cs = some csP) →
      (denoteNList st' names = some namesP ∧
        Store.decodeLs st' lvls = some (lpsP.map Level.param) ∧ dCtors st' cs = some csP) :=
    fun hx h => ⟨denoteNListE_ext_bs' hx _ _ h.1, decodeLs_ext hx h.2.1,
      dCtors_ext hx _ _ h.2.2⟩
  split at hrun
  · rename_i hk
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨PStep.refl hok, ?_⟩
    rw [ite_eq_left hk]
    exact mapM_option_cons hp.2.2 rfl
  · rename_i hk
    rw [ite_eq_right hk]
    obtain ⟨p1, hrel⟩ := mapM_pstep_bs' _ (fun m => csP.filter fun c =>
        ConLeche.ctorMember? namesP lpsP nP c == some m)
      (fun st b c => dCtors st b = some c)
      (fun _ st => denoteNList st names = some namesP ∧
        Store.decodeLs st lvls = some (lpsP.map Level.param) ∧ dCtors st cs = some csP)
      (fun hx h => dCtors_ext hx _ _ h) (fun hx h => hPx hx h)
      (by
        intro m s₁ s₂ b hok1 hp1 hrun1
        exact filterM_pstep dCtor dCtor_ext
          (fun st => denoteNList st names = some namesP ∧
            Store.decodeLs st lvls = some (lpsP.map Level.param))
          (fun hx h => ⟨denoteNListE_ext_bs' hx _ _ h.1, decodeLs_ext hx h.2⟩) _ _
          (by
            intro c cP t₀ t' bb hokt hpt hct hrunt
            obtain ⟨o, t₁, g1, g2⟩ := AM.bind_ok hrunt
            obtain ⟨q1, ho⟩ := ctorMember?_spec names namesP lvls lpsP nP c cP t₀ t₁ o hokt
              ⟨hpt.1, hpt.2, hct⟩ g1
            simp only [RV] at ho
            subst ho
            cases hcm : ConLeche.ctorMember? namesP lpsP nP cP with
            | none =>
              rw [hcm] at g2
              obtain ⟨rfl, rfl⟩ := AM.pure_ok g2
              exact ⟨q1, rfl⟩
            | some t =>
              rw [hcm] at g2
              obtain ⟨rfl, rfl⟩ := AM.pure_ok g2
              exact ⟨q1, by simp⟩)
          cs csP s₁ s₂ b hok1 ⟨hp1.1, hp1.2.1⟩ hp1.2.2 hrun1)
      (List.range k) s₀ s' r hok (fun _ _ => hp) hrun
    exact ⟨p1, ListRel.toMapM hrel⟩

/-! ## The recursor records' pins -/

theorem blockRecLpsOk_spec {st : Store} (hwf : Store.WF st) {p : Ind.BlockShape}
    {pP : ConLeche.BlockShape} (h : dShape st p = some pP) :
    Ind.blockRecLpsOk p = ConLeche.blockRecLpsOk pP := by
  have hlps := BlockShape.lps_spec h
  obtain ⟨-, hrs, -, hel, -, hl, -⟩ := dShape_inv h
  have hcons : denoteNList st (p.elim :: p.lps) = some (pP.elim :: pP.lps) := by
    simp only [denoteNList, hel, hlps]
  simp only [Ind.blockRecLpsOk, ConLeche.blockRecLpsOk, ← hl]
  generalize pP.lps = L at hlps hcons
  generalize pP.recs = rs at hrs ⊢
  clear h
  generalize p.recs = xs at hrs
  induction xs generalizing rs with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hrs
    subst hrs; rfl
  | cons x xs ih =>
    obtain ⟨y, ys, rfl, hx, hxs⟩ := mapM_option_cons_inv hrs
    obtain ⟨hcv, -, -, -, -⟩ := dRec_inv hx
    simp only [List.all_cons, ih ys hxs]
    congr 1
    cases p.large
    · exact beq_nhandleList_eq_bs' hwf (denoteCV_lps_bs' hcv) hlps
    · exact beq_nhandleList_eq_bs' hwf (denoteCV_lps_bs' hcv) hcons

theorem recNames_run : ∀ (ms : List Ind.MemberShape) (msP : List ConLeche.MemberShape)
    (s₀ s' : σ) (want : List Handle), StateOK s₀ →
    ms.mapM (dMember (IndCtx.store s₀)) = some msP →
    (ms.mapM (fun m => do internNNode (.str m.cvT.name (← internS "rec"))) : AM σ (List Handle))
      s₀ = .ok (want, s') →
    PStep s₀ s' ∧
      denoteNList (IndCtx.store s') want = some (msP.map fun m => m.cvT.name.str "rec") := by
  intro ms
  induction ms with
  | nil =>
    intro msP s₀ s' want hok hms hrun
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hms
    subst hms
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons m ms ih =>
    intro msP s₀ s' want hok hms hrun
    obtain ⟨mP, msP', rfl, hm, hxs⟩ := mapM_option_cons_inv hms
    obtain ⟨hcv, -, -⟩ := dMember_inv hm
    simp only [List.mapM_cons] at hrun
    obtain ⟨n, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, hn⟩ := internStrN_run_bs' hok (denoteCV_name_bs' hcv) h1
    obtain ⟨ns, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨p2, hns⟩ := ih msP' s₁ s₂ ns p1.ok
      (mapM_option_ext (fun x y h => dMember_ext p1.ext x y h) _ _ hxs) h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    refine ⟨p1.trans p2, ?_⟩
    simp only [List.map_cons, denoteNList, decodeN_ext p2.ext hn, hns]

theorem recShapeNames_go {st : Store} :
    ∀ {rs : List Ind.RecShape} {rsP : List ConLeche.RecShape},
      rs.mapM (dRec st) = some rsP →
      denoteNList st (rs.map (·.cvR.name)) = some (rsP.map (·.cvR.name)) := by
  intro rs
  induction rs with
  | nil =>
    intro rsP h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | cons r rs ih =>
    intro rsP h
    obtain ⟨rP, rsP', rfl, hr, hrs⟩ := mapM_option_cons_inv h
    obtain ⟨hcv, -, -, -, -⟩ := dRec_inv hr
    simp only [List.map_cons, denoteNList, denoteCV_name_bs' hcv, ih hrs]

theorem all_contains_eq {st : Store} (hwf : Store.WF st) {bs : List Handle}
    {bsP : List ConLeche.Name} (hb : denoteNList st bs = some bsP) :
    ∀ {as : List Handle} {asP : List ConLeche.Name},
      denoteNList st as = some asP →
      (as.all fun n => bs.contains n) = (asP.all fun n => bsP.contains n) := by
  intro as
  induction as with
  | nil =>
    intro asP h
    simp only [denoteNList, Option.some.injEq] at h
    subst h; rfl
  | cons a as ih =>
    intro asP h
    simp only [denoteNList] at h
    cases ha : Store.decodeN st a with
    | none => rw [ha] at h; simp at h
    | some x =>
      cases has : denoteNList st as with
      | none => rw [ha, has] at h; simp at h
      | some xs =>
        rw [ha, has] at h
        obtain rfl := Option.some.inj h
        simp only [List.all_cons, contains_handle_eq_bs' hwf ha hb, ih has]

theorem blockRecNameSetOk_spec (members : List Ind.MemberShape) (recs : List Ind.RecShape)
    (pP : ConLeche.BlockShape) :
    PSpec σ (fun st => members.mapM (dMember st) = some pP.members ∧
        recs.mapM (dRec st) = some pP.recs)
      (Ind.blockRecNameSetOk members recs) (RV (ConLeche.blockRecNameSetOk pP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hms, hrs⟩ := hp
  simp only [Ind.blockRecNameSetOk] at hrun
  obtain ⟨want, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, hw⟩ := recNames_run members pP.members s₀ s₁ want hok hms h1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
  refine ⟨p1, ?_⟩
  have hg := recShapeNames_go (mapM_option_ext (fun x y h => dRec_ext p1.ext x y h) _ _ hrs)
  simp only [RV, ConLeche.blockRecNameSetOk]
  rw [denoteNList_length_bs' _ _ hg, denoteNList_length_bs' _ _ hw, all_contains_eq p1.ok.wf hg hw,
    all_contains_eq p1.ok.wf hw hg]

theorem litGuardNames_run {s s' : σ} {ns : List Handle} (hok : StateOK s)
    (hr : Ind.litGuardNamesSh s = .ok (ns, s')) :
    PStep s s' ∧ denoteNL (IndCtx.store s') ns ConLeche.litGuardNames := by
  exact internNames_run_bs' _ hok hr

theorem natOpNames_runB {s s' : σ} {ns : List Handle} (hok : StateOK s)
    (hr : Ind.natOpNamesSh s = .ok (ns, s')) :
    PStep s s' ∧ denoteNL (IndCtx.store s') ns ConLeche.natOpNames := by
  exact internNames_run_bs' _ hok hr

theorem natDivModNames_runB {s s' : σ} {ns : List Handle} (hok : StateOK s)
    (hr : Ind.natDivModNamesSh s = .ok (ns, s')) :
    PStep s s' ∧ denoteNL (IndCtx.store s') ns ConLeche.natDivModNames := by
  exact internNames_run_bs' _ hok hr

theorem byteOpNames_runB {s s' : σ} {ns : List Handle} (hok : StateOK s)
    (hr : Ind.byteOpNamesSh s = .ok (ns, s')) :
    PStep s s' ∧ denoteNL (IndCtx.store s') ns ConLeche.byteOpNames := by
  exact internNames_run_bs' _ hok hr

theorem ofListGateNames_runB {s s' : σ} {ns : List Handle} (hok : StateOK s)
    (hr : Ind.ofListGateNamesSh s = .ok (ns, s')) :
    PStep s s' ∧ denoteNL (IndCtx.store s') ns ConLeche.ofListGateNames := by
  exact internNames_run_bs' _ hok hr

theorem reservedRecBool_run {s s' : σ} {n : Handle} {nm : ConLeche.Name} {b : Bool}
    (hok : StateOK s) (hn : Store.decodeN (IndCtx.store s) n = some nm)
    (hr : Ind.reservedRecBoolSh n s = .ok (b, s')) :
    PStep s s' ∧ b = (nm == ConLeche.boolName || nm == ConLeche.boolTrueName ||
      nm == ConLeche.boolFalseName) := by
  simp only [Ind.reservedRecBoolSh] at hr
  obtain ⟨n1, s1, g1, r1⟩ := AM.bind_ok hr
  obtain ⟨p1, d1⟩ := internName_run_bs' ConLeche.boolName hok g1
  have hn1 := decodeN_ext p1.ext hn
  rw [← beq_decodeN p1.ok.wf hn1 d1] at r1
  split at r1
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r1
    exact ⟨p1, by simp only [hc, Bool.true_or]⟩
  · rename_i hc
    simp only [Bool.not_eq_true] at hc
    obtain ⟨n2, s2, g2, r2⟩ := AM.bind_ok r1
    obtain ⟨p2, d2⟩ := internName_run_bs' ConLeche.boolTrueName p1.ok g2
    have hn2 := decodeN_ext p2.ext hn1
    rw [← beq_decodeN p2.ok.wf hn2 d2] at r2
    split at r2
    · rename_i hc2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok r2
      exact ⟨p1.trans p2, by simp only [hc, hc2, Bool.true_or, Bool.or_true]⟩
    · rename_i hc2
      simp only [Bool.not_eq_true] at hc2
      obtain ⟨n3, s3, g3, r3⟩ := AM.bind_ok r2
      obtain ⟨p3, d3⟩ := internName_run_bs' ConLeche.boolFalseName p2.ok g3
      rw [← beq_decodeN p3.ok.wf (decodeN_ext p3.ext hn2) d3] at r3
      obtain ⟨rfl, rfl⟩ := AM.pure_ok r3
      exact ⟨(p1.trans p2).trans p3, by simp only [hc, hc2, Bool.false_or]⟩

theorem reservedRecName_run {s s' : σ} {n : Handle} {nm : ConLeche.Name} {b : Bool}
    (hok : StateOK s) (hn : Store.decodeN (IndCtx.store s) n = some nm)
    (hr : Ind.reservedRecName n s = .ok (b, s')) :
    PStep s s' ∧ b = ConLeche.reservedRecName nm := by
  simp only [Ind.reservedRecName] at hr
  simp only [ConLeche.reservedRecName]
  obtain ⟨ls, s₂, h3, h4⟩ := AM.bind_ok hr
  obtain ⟨p1, hls⟩ := litGuardNames_run hok h3
  have hn1 := decodeN_ext p1.ext hn
  rw [denoteNList_contains_bs' p1.ok.wf _ _ (denoteNL_toList_bs' _ _ hls) _ _ hn1] at h4
  split at h4
  · rename_i hc2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨p1, by simp only [hc2, Bool.true_or]⟩
  · rename_i hc2
    simp only [Bool.not_eq_true] at hc2
    obtain ⟨os, s₃, h5, h6⟩ := AM.bind_ok h4
    obtain ⟨p2, hos⟩ := natOpNames_runB p1.ok h5
    have hn2 := decodeN_ext p2.ext hn1
    rw [denoteNList_contains_bs' p2.ok.wf _ _ (denoteNL_toList_bs' _ _ hos) _ _ hn2] at h6
    split at h6
    · rename_i hc3
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
      exact ⟨p1.trans p2, by simp only [hc2, hc3, Bool.true_or, Bool.false_or]⟩
    · rename_i hc3
      simp only [Bool.not_eq_true] at hc3
      obtain ⟨ds, s₄, h7, h8⟩ := AM.bind_ok h6
      obtain ⟨p3, hds⟩ := natDivModNames_runB p2.ok h7
      have hn3 := decodeN_ext p3.ext hn2
      rw [denoteNList_contains_bs' p3.ok.wf _ _ (denoteNL_toList_bs' _ _ hds) _ _ hn3] at h8
      split at h8
      · rename_i hc4
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h8
        exact ⟨(p1.trans p2).trans p3, by simp only [hc2, hc3, hc4, Bool.true_or, Bool.false_or]⟩
      · rename_i hc4
        simp only [Bool.not_eq_true] at hc4
        obtain ⟨bs, s₅, h9, h10⟩ := AM.bind_ok h8
        obtain ⟨p4, hbs⟩ := byteOpNames_runB p3.ok h9
        have p14 := ((p1.trans p2).trans p3).trans p4
        have hn4 := decodeN_ext p4.ext hn3
        rw [denoteNList_contains_bs' p4.ok.wf _ _ (denoteNL_toList_bs' _ _ hbs) _ _ hn4] at h10
        split at h10
        · rename_i hc5
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h10
          exact ⟨p14, by simp only [hc2, hc3, hc4, hc5, Bool.true_or, Bool.false_or]⟩
        · rename_i hc5
          simp only [Bool.not_eq_true] at hc5
          obtain ⟨gs, s₆, h11, h12⟩ := AM.bind_ok h10
          obtain ⟨p5, hgs⟩ := ofListGateNames_runB p4.ok h11
          have hn5 := decodeN_ext p5.ext hn4
          rw [denoteNList_contains_bs' p5.ok.wf _ _ (denoteNL_toList_bs' _ _ hgs) _ _ hn5] at h12
          split at h12
          · rename_i hc6
            obtain ⟨rfl, rfl⟩ := AM.pure_ok h12
            exact ⟨p14.trans p5, by simp only [hc2, hc3, hc4, hc5, hc6, Bool.true_or, Bool.false_or]⟩
          · rename_i hc6
            simp only [Bool.not_eq_true] at hc6
            obtain ⟨p6, hb⟩ := reservedRecBool_run p5.ok hn5 h12
            exact ⟨(p14.trans p5).trans p6, by
              rw [hb]; simp only [hc2, hc3, hc4, hc5, hc6, Bool.false_or, Bool.or_assoc]⟩

theorem blockRecNamesUnreserved_spec (pP : ConLeche.BlockShape) :
    ∀ (recs : List Ind.RecShape),
    PSpecP σ (fun st => recs.mapM (dRec st) = some pP.recs)
      (Ind.blockRecNamesUnreserved recs) (RV (ConLeche.blockRecNamesUnreserved pP)) := by
  intro recs
  simp only [ConLeche.blockRecNamesUnreserved]
  generalize pP.recs = rsP
  induction recs generalizing rsP with
  | nil =>
    intro s₀ s' r hok hrs hrun
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hrs
    subst hrs
    simp only [Ind.blockRecNamesUnreserved] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons rc rest ih =>
    intro s₀ s' r hok hrs hrun
    obtain ⟨rP, rsP', rfl, hr, hrest⟩ := mapM_option_cons_inv hrs
    obtain ⟨hcv, -, -, -, -⟩ := dRec_inv hr
    simp only [Ind.blockRecNamesUnreserved] at hrun
    obtain ⟨b, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, rfl⟩ := reservedRecName_run hok (denoteCV_name_bs' hcv) h1
    simp only [List.all_cons]
    split at h2
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨p1, by simp [hc]⟩
    · rename_i hc
      obtain ⟨p2, h3⟩ := ih rsP' s₁ s' r p1.ok
        (mapM_option_ext (fun x y h => dRec_ext p1.ext x y h) _ _ hrest) h2
      refine ⟨p1.trans p2, ?_⟩
      simp only [RV] at h3 ⊢
      simp [hc, h3]

/-! ## The members' counts -/

theorem recForMember_run (names : List Handle) (namesP : List ConLeche.Name) (m : Nat) :
    ∀ (rs : List (CValH × Nat × Nat × Bool × List RecRuleH))
      (rsP : List (ConstantVal × Nat × Nat × Bool × List RecRule)) (s₀ s' : σ)
      (o : Option (CValH × Nat × Nat × Bool × List RecRuleH)), StateOK s₀ →
      denoteNList (IndCtx.store s₀) names = some namesP →
      rs.mapM (dRecT (IndCtx.store s₀)) = some rsP →
      (rs.findM? (fun q => (do pure ((← Ind.recTargetOf names q.2.1 q.1.type) == m) :
        AM σ Bool)) : AM σ _) s₀ = .ok (o, s') →
      PStep s₀ s' ∧ o.map (fun q => (q.2.1, q.2.2.1)) =
        (rsP.find? fun q => ConLeche.recTargetOf namesP q.2.1 q.1.type == m).map
          (fun q => (q.2.1, q.2.2.1)) := by
  intro rs
  induction rs with
  | nil =>
    intro rsP s₀ s' o hok _ hrs hrun
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hrs
    subst hrs
    simp only [List.findM?] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons q qs ih =>
    intro rsP s₀ s' o hok hN hrs hrun
    obtain ⟨qP, qsP, rfl, hq, hqs⟩ := mapM_option_cons_inv hrs
    obtain ⟨hcv, hmI, hrP, -⟩ := dRecT_inv hq
    simp only [List.findM?] at hrun
    obtain ⟨b, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨t, s₂, h3, h4⟩ := AM.bind_ok h1
    obtain ⟨p3, ht⟩ := recTargetOf_spec names namesP q.2.1 q.1.type qP.1.type s₀ s₂ t hok
      ⟨hN, denoteCV_type_bs' hcv⟩ h3
    simp only [RV] at ht
    subst ht
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    simp only [List.find?_cons]
    cases hb : (ConLeche.recTargetOf namesP qP.2.1 qP.1.type == m) with
    | true =>
      rw [hmI, hb] at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨p3, by simp [hmI, hrP]⟩
    | false =>
      rw [hmI, hb] at h2
      obtain ⟨p4, h5⟩ := ih qsP _ s' o p3.ok (denoteNListE_ext_bs' p3.ext _ _ hN)
        (mapM_option_ext (fun x y h => dRecT_ext p3.ext x y h) _ _ hqs) h2
      exact ⟨p3.trans p4, h5⟩

theorem toOption_eq_none {ε α : Type} {x : Except ε α} (h : x.toOption = none) :
    ∃ e, x = .error e := by
  cases x with
  | error e => exact ⟨e, rfl⟩
  | ok a => simp [Except.toOption] at h

theorem toOption_eq_some {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) :
    x = .ok a := by
  cases x with
  | error e => simp [Except.toOption] at h
  | ok b => simp only [Except.toOption, Option.some.injEq] at h; rw [h]

theorem blockMemberCounts_spec (nPd k nC : Nat) (names : List Handle)
    (namesP : List ConLeche.Name) (rs : List (CValH × Nat × Nat × Bool × List RecRuleH))
    (rsP : List (ConstantVal × Nat × Nat × Bool × List RecRule)) :
    ∀ (m : Nat) (cvTs : List CValH) (cvTsP : List ConstantVal),
    PSpec σ (fun st => denoteNList st names = some namesP ∧
        rs.mapM (dRecT st) = some rsP ∧ cvTs.mapM (Store.decCV st) = some cvTsP)
      (Ind.blockMemberCounts nPd k nC names rs m cvTs)
      (fun _ x => x.toOption =
        (ConLeche.blockMemberCounts nPd k nC namesP rsP m cvTsP).toOption) := by
  intro m cvTs
  induction cvTs generalizing m with
  | nil =>
    intro cvTsP s₀ s' r hok hp hrun
    obtain ⟨-, -, hc⟩ := hp
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hc
    subst hc
    simp only [Ind.blockMemberCounts] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons cvT ts ih =>
    intro cvTsP s₀ s' r hok hp hrun
    obtain ⟨hN, hrs, hc⟩ := hp
    obtain ⟨cvTP, tsP, rfl, hcv, hts⟩ := mapM_option_cons_inv hc
    have hlen : rs.length = rsP.length := (ConLeche.option_mapM_length hrs).symm
    simp only [Ind.blockMemberCounts] at hrun
    obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, ho⟩ := recForMember_run names namesP m rs rsP s₀ s₁ o hok hN hrs h1
    obtain ⟨c, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨rr, hrr, h3⟩ : ∃ rr, rr = recCounts ((rsP.find? fun q =>
          ConLeche.recTargetOf namesP q.2.1 q.1.type == m).map
            fun q => (q.1.name, q.2.1, q.2.2.1)) ∧
        Ind.blockCounts nPd k nC rs.length cvT rr s₁ = .ok (c, s₂) := by
      have ho' : (rsP.find? fun q => ConLeche.recTargetOf namesP q.2.1 q.1.type == m).map
          (fun q => (q.2.1, q.2.2.1)) = recCounts ((rsP.find? fun q =>
            ConLeche.recTargetOf namesP q.2.1 q.1.type == m).map
              fun q => (q.1.name, q.2.1, q.2.2.1)) := by
        rw [recCounts, Option.map_map]; rfl
      cases o with
      | none => exact ⟨none, by rw [← ho', ← ho]; rfl, h3⟩
      | some q => exact ⟨_, by rw [← ho', ← ho]; rfl, h3⟩
    subst hrr
    rw [hlen] at h3
    obtain ⟨p3, hc3⟩ := blockCounts_spec nPd k nC rsP.length cvT cvTP _ s₁ s₂ c p1.ok
      (decCV_ext p1.ext hcv) h3
    simp only [ConLeche.blockMemberCounts]
    cases c with
    | error e =>
      dsimp only at h4
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
      obtain ⟨e', he'⟩ := toOption_eq_none hc3.symm
      refine ⟨p1.trans p3, ?_⟩
      rw [he']; rfl
    | ok cc =>
      have hbc := toOption_eq_some hc3.symm
      rw [hbc]
      dsimp only at h4
      obtain ⟨ns, s₃, h5, h6⟩ := AM.bind_ok h4
      have x3 := p1.ext.trans p3.ext
      obtain ⟨p5, hns⟩ := ih (m + 1) tsP s₂ s₃ ns p3.ok
        ⟨denoteNListE_ext_bs' x3 _ _ hN,
         mapM_option_ext (fun x y h => dRecT_ext x3 x y h) _ _ hrs,
         mapM_option_ext (fun x y h => decCV_ext x3 h) _ _ hts⟩ h5
      cases ns with
      | error e =>
        dsimp only at h6
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
        obtain ⟨e', he'⟩ := toOption_eq_none hns.symm
        refine ⟨(p1.trans p3).trans p5, ?_⟩
        rw [he']; rfl
      | ok ns =>
        dsimp only at h6
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
        rw [toOption_eq_some hns.symm]
        exact ⟨(p1.trans p3).trans p5, rfl⟩

/-! ## The recogniser -/

def resSortOfP (ty : Expr) (k : Nat) : Level :=
  match ty.stripPis k with
  | some (_, .sort s) => s
  | _ => .zero

def largeOfP (lps : List ConLeche.Name) : List ConLeche.Name → Option ConLeche.Name
  | elim :: relps => if relps == lps && !lps.contains elim then some elim else none
  | [] => none

def shapeTailP (nPd : Nat) (cvT0 cvR0 : ConstantVal) (cvTs : List ConstantVal)
    (cs : List (ConstantVal × Nat × Nat)) (rs : List (ConstantVal × Nat × Nat × Bool × List RecRule))
    (nIdxs : List Nat) : Option ConLeche.BlockShape :=
  let lps := cvT0.levelParams
  let names := cvTs.map (·.name)
  let k := cvTs.length
  let s := resSortOfP cvT0.type (nPd + nIdxs.headD 0)
  let isProp := Level.isEquiv s .zero
  let ctors : List (ConstantVal × Nat) := cs.map fun c => (c.1, c.2.2)
  let groups := ConLeche.blockGroups names lps nPd k ctors
  let members := ((cvTs.zip nIdxs).zip groups).map
    fun (a : (ConstantVal × Nat) × List (ConstantVal × Nat)) =>
      (⟨a.1.1, a.1.1, a.1.2, a.2⟩ : ConLeche.MemberShape)
  let recsL := rs.map fun (r : ConstantVal × Nat × Nat × Bool × List RecRule) =>
    (⟨r.1, r.2.2.1, r.2.1, ConLeche.recTargetOf names r.2.1 r.1.type,
      r.2.2.2.2, r.2.2.2.1⟩ : ConLeche.RecShape)
  match largeOfP lps cvR0.levelParams with
  | some elim => some ⟨members, recsL, nPd, elim, s, true, isProp, none⟩
  | none => some ⟨members, recsL, nPd, .anonymous, s, false, isProp, none⟩

def shapeOfSplitP (nPd : Nat) (cvTs : List ConstantVal) (cs : List (ConstantVal × Nat × Nat))
    (rs : List (ConstantVal × Nat × Nat × Bool × List RecRule)) : Option ConLeche.BlockShape :=
  match cvTs, rs with
  | cvT0 :: _, (cvR0, _, _, _, _) :: _ =>
    let lps := cvT0.levelParams
    let names := cvTs.map (·.name)
    let k := cvTs.length
    match (ConLeche.blockMemberCounts nPd k cs.length names rs 0 cvTs).toOption with
    | none => none
    | some nIdxs =>
      if (cvTs.all fun c => c.levelParams == lps) && (cs.all fun c => c.2.1 == nPd) &&
          (cs.all fun c => c.1.levelParams == lps) then
        shapeTailP nPd cvT0 cvR0 cvTs cs rs nIdxs
      else none
  | _, _ => none

theorem all_false_of_find?_bne {α β : Type} [BEq β] {l : List α} {f : α → β} {v : β} {x : α}
    (h : l.find? (fun y => f y != v) = some x) : (l.all fun y => f y == v) = false := by
  rw [List.all_eq_false]
  exact ⟨x, List.mem_of_find?_eq_some h, by simpa [bne] using List.find?_some h⟩

theorem all_true_of_find?_bne {α β : Type} [BEq β] {l : List α} {f : α → β} {v : β}
    (h : l.find? (fun y => f y != v) = none) : (l.all fun y => f y == v) = true := by
  rw [List.all_eq_true]
  intro x hx
  simpa [bne] using List.find?_eq_none.mp h x hx

theorem readBlockShape_eq (nPd : Nat) (block : List ConstantInfo) :
    (ConLeche.readBlockShape nPd block).toOption =
      (ConLeche.blockSplit block).bind fun q => shapeOfSplitP nPd q.1 q.2.1 q.2.2 := by
  unfold ConLeche.readBlockShape
  rcases ConLeche.blockSplit block with _ | ⟨cvTs, cs, rs⟩
  · rfl
  · simp only [Option.bind_some, shapeOfSplitP]
    rcases cvTs with _ | ⟨cvT0, cvTs⟩ <;> rcases rs with _ | ⟨⟨cvR0, a, b, c, d⟩, rs⟩
    · rfl
    · rfl
    · rfl
    · dsimp only
      split
      · rename_i e he
        rw [he]; rfl
      · rename_i nIdxs he
        rw [he]
        dsimp only [Except.toOption]
        cases h1 : (cvT0 :: cvTs).find? (fun c => c.levelParams != cvT0.levelParams) with
        | some x => simp [all_false_of_find?_bne h1]
        | none =>
          cases h2 : cs.find? (fun c => c.2.1 != nPd) with
          | some x => simp [all_true_of_find?_bne h1, all_false_of_find?_bne h2]
          | none =>
            cases h3 : cs.find? (fun c => c.1.levelParams != cvT0.levelParams) with
            | some x =>
              simp only [all_true_of_find?_bne h1, all_true_of_find?_bne h2,
                all_false_of_find?_bne h3, Bool.and_false, Bool.false_eq_true, ite_false]
            | none =>
              simp only [all_true_of_find?_bne h1, all_true_of_find?_bne h2,
                all_true_of_find?_bne h3, Bool.and_self, ite_true, shapeTailP, largeOfP]
              cases cvR0.levelParams with
              | nil => rfl
              | cons e r =>
                by_cases hc : (r = cvT0.levelParams ∧ ¬e ∈ cvT0.levelParams) <;>
                  simp [hc, resSortOfP] <;> exact ⟨rfl, rfl⟩

def shapeTailM (nPd : Nat) (cvT0 cvR0 : CValH) (cvTs : List CValH)
    (cs : List (CValH × Nat × Nat)) (rs : List (CValH × Nat × Nat × Bool × List RecRuleH))
    (nIdxs : List Nat) (y : Handle) : AM σ (Except Ind.CheckError Ind.BlockShape) := do
  let z ← zeroLevel
  let eq ← lvlEq? y z
  let lvls ← paramLevels cvT0.levelParams
  let groups ← Ind.blockGroups (cvTs.map (·.name)) lvls nPd cvTs.length
    (cs.map fun c => (c.1, c.2.2))
  let recsL ← rs.mapM fun r => do
    let tgt ← Ind.recTargetOf (cvTs.map (·.name)) r.2.1 r.1.type
    pure (⟨r.1, r.2.2.1, r.2.1, tgt, r.2.2.2.2, r.2.2.2.1⟩ : Ind.RecShape)
  match (match cvR0.levelParams with
      | [] => none
      | elim :: relps =>
        if (relps == cvT0.levelParams && !cvT0.levelParams.contains elim) = true then some elim
        else none) with
  | some elim =>
    pure (.ok { members := ((cvTs.zip nIdxs).zip groups).map
                   (fun a => { cvT := a.1.1, declared := a.1.1, nIdx := a.1.2, ctors := a.2 }),
                 recs := recsL, nP := nPd, elim := elim, resSort := y, large := true,
                 isProp := match eq with
                   | some true => true
                   | some false => false
                   | none => false })
  | none => do
    let anon ← internNNode NodeN.anonymous
    pure (.ok { members := ((cvTs.zip nIdxs).zip groups).map
                   (fun a => { cvT := a.1.1, declared := a.1.1, nIdx := a.1.2, ctors := a.2 }),
                 recs := recsL, nP := nPd, elim := anon, resSort := y, large := false,
                 isProp := match eq with
                   | some true => true
                   | some false => false
                   | none => false })

theorem cvNames_go {st : Store} :
    ∀ {cvs : List CValH} {cvsP : List ConstantVal},
      cvs.mapM (Store.decCV st) = some cvsP →
      denoteNList st (cvs.map (·.name)) = some (cvsP.map (·.name)) := by
  intro cvs
  induction cvs with
  | nil =>
    intro cvsP h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | cons c cs ih =>
    intro cvsP h
    obtain ⟨cP, csP, rfl, hc, hcs⟩ := mapM_option_cons_inv h
    simp only [List.map_cons, denoteNList, denoteCV_name_bs' hc, ih hcs]

theorem denoteCtors3_dCtors {st : Store} :
    ∀ (cs : List (CValH × Nat × Nat)) (csP : List (ConstantVal × Nat × Nat)),
      denoteCtors3 st cs = some csP →
      dCtors st (cs.map fun c => (c.1, c.2.2)) = some (csP.map fun c => (c.1, c.2.2)) := by
  intro cs
  induction cs with
  | nil => intro csP h; simp only [denoteCtors3, Option.some.injEq] at h; subst h; rfl
  | cons c cs ih =>
    intro csP h
    obtain ⟨cv, a, b⟩ := c
    simp only [denoteCtors3] at h
    cases h1 : Store.decCV st cv with
    | none => rw [h1] at h; simp at h
    | some x =>
      cases h2 : denoteCtors3 st cs with
      | none => rw [h1, h2] at h; simp at h
      | some xs =>
        rw [h1, h2] at h
        obtain rfl := (Option.some.inj h).symm
        have := ih xs h2
        simp only [dCtors] at this ⊢
        simp only [List.map_cons]
        exact mapM_option_cons (by simp [dCtor, h1]) this

theorem denoteCtors3_ext {st st' : Store} (hx : Store.Ext st st') :
    ∀ (cs : List (CValH × Nat × Nat)) (csP : List (ConstantVal × Nat × Nat)),
      denoteCtors3 st cs = some csP → denoteCtors3 st' cs = some csP := by
  intro cs
  induction cs with
  | nil => intro csP h; exact h
  | cons c cs ih =>
    intro csP h
    obtain ⟨cv, a, b⟩ := c
    simp only [denoteCtors3] at h ⊢
    cases h1 : Store.decCV st cv with
    | none => rw [h1] at h; simp at h
    | some x =>
      cases h2 : denoteCtors3 st cs with
      | none => rw [h1, h2] at h; simp at h
      | some xs =>
        rw [h1, h2] at h
        rw [decCV_ext hx h1, ih xs h2]
        exact h

theorem recsL_run (names : List Handle) (namesP : List ConLeche.Name) :
    ∀ (rs : List (CValH × Nat × Nat × Bool × List RecRuleH))
      (rsP : List (ConstantVal × Nat × Nat × Bool × List RecRule)) (s₀ s' : σ)
      (out : List Ind.RecShape), StateOK s₀ →
      denoteNList (IndCtx.store s₀) names = some namesP →
      rs.mapM (dRecT (IndCtx.store s₀)) = some rsP →
      (rs.mapM fun r => (do
          let tgt ← Ind.recTargetOf names r.2.1 r.1.type
          pure (⟨r.1, r.2.2.1, r.2.1, tgt, r.2.2.2.2, r.2.2.2.1⟩ : Ind.RecShape) :
            AM σ Ind.RecShape)) s₀ =
        .ok (out, s') →
      PStep s₀ s' ∧ out.mapM (dRec (IndCtx.store s')) = some (rsP.map fun r =>
        (⟨r.1, r.2.2.1, r.2.1, ConLeche.recTargetOf namesP r.2.1 r.1.type,
          r.2.2.2.2, r.2.2.2.1⟩ : ConLeche.RecShape)) := by
  intro rs
  induction rs with
  | nil =>
    intro rsP s₀ s' out hok _ hrs hrun
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hrs
    subst hrs
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons q qs ih =>
    intro rsP s₀ s' out hok hN hrs hrun
    obtain ⟨qP, qsP, rfl, hq, hqs⟩ := mapM_option_cons_inv hrs
    obtain ⟨hcv, hmI, hrP, hru, hk⟩ := dRecT_inv hq
    simp only [List.mapM_cons] at hrun
    obtain ⟨x, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨t, s₂, h3, h4⟩ := AM.bind_ok h1
    obtain ⟨p3, ht⟩ := recTargetOf_spec names namesP q.2.1 q.1.type qP.1.type s₀ s₂ t hok
      ⟨hN, denoteCV_type_bs' hcv⟩ h3
    simp only [RV] at ht
    subst ht
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    obtain ⟨xs, s₃, h5, h6⟩ := AM.bind_ok h2
    obtain ⟨p5, h7⟩ := ih qsP _ s₃ xs p3.ok (denoteNListE_ext_bs' p3.ext _ _ hN)
      (mapM_option_ext (fun x y h => dRecT_ext p3.ext x y h) _ _ hqs) h5
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
    refine ⟨p3.trans p5, ?_⟩
    have x5 := p3.ext.trans p5.ext
    simp only [List.map_cons]
    refine mapM_option_cons ?_ h7
    simp only [dRec, decCV_ext x5 hcv, denoteRules_ext_bs' x5 _ _ hru,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, hmI, hrP, hk]

theorem members_denote {st : Store} :
    ∀ (cvTs : List CValH) (cvTsP : List ConstantVal) (nIdxs : List Nat)
      (groups : List (List (CValH × Nat))) (groupsP : List (List (ConstantVal × Nat))),
      cvTs.mapM (Store.decCV st) = some cvTsP → groups.mapM (dCtors st) = some groupsP →
      (((cvTs.zip nIdxs).zip groups).map
          (fun a => ({ cvT := a.1.1, declared := a.1.1, nIdx := a.1.2, ctors := a.2 } : Ind.MemberShape))).mapM
        (dMember st) =
        some (((cvTsP.zip nIdxs).zip groupsP).map
          (fun a => (⟨a.1.1, a.1.1, a.1.2, a.2⟩ : ConLeche.MemberShape))) := by
  intro cvTs
  induction cvTs with
  | nil =>
    intro cvTsP nIdxs groups groupsP h1 _
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h1
    subst h1; rfl
  | cons c cs ih =>
    intro cvTsP nIdxs groups groupsP h1 h2
    obtain ⟨cP, csP, rfl, hc, hcs⟩ := mapM_option_cons_inv h1
    cases nIdxs with
    | nil => rfl
    | cons n ns =>
      cases groups with
      | nil =>
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h2
        subst h2; rfl
      | cons g gs =>
        obtain ⟨gP, gsP, rfl, hg, hgs⟩ := mapM_option_cons_inv h2
        simp only [List.zip_cons_cons, List.map_cons]
        refine mapM_option_cons ?_ (ih csP ns gs gsP hcs hgs)
        simp only [dMember, hc, hg, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem shapeTail_run {env : Env} {fe : EnvV} (nPd : Nat)
    (cvT0 cvR0 : CValH) (cvT0P cvR0P : ConstantVal) (cvTs : List CValH)
    (cvTsP : List ConstantVal) (cs : List (CValH × Nat × Nat))
    (csP : List (ConstantVal × Nat × Nat)) (rs : List (CValH × Nat × Nat × Bool × List RecRuleH))
    (rsP : List (ConstantVal × Nat × Nat × Bool × List RecRule)) (nIdxs : List Nat) (y : Handle)
    {s₀ s s' : σ} {r : Except Ind.CheckError Ind.BlockShape}
    (hc : CheckOK Pf env fe s₀) (q : PStep s₀ s)
    (hT0 : Store.decCV (IndCtx.store s) cvT0 = some cvT0P)
    (hR0 : Store.decCV (IndCtx.store s) cvR0 = some cvR0P)
    (hTs : cvTs.mapM (Store.decCV (IndCtx.store s)) = some cvTsP)
    (hcs : denoteCtors3 (IndCtx.store s) cs = some csP) (hrs : rs.mapM (dRecT (IndCtx.store s)) = some rsP)
    (hy : Store.decodeL (IndCtx.store s) y = some (resSortOfP cvT0P.type (nPd + nIdxs.headD 0)))
    (hrun : shapeTailM nPd cvT0 cvR0 cvTs cs rs nIdxs y s = .ok (r, s')) :
    PStep s₀ s' ∧ ROp (fun q st p => dShape st p = some q)
      (shapeTailP nPd cvT0P cvR0P cvTsP csP rsP nIdxs) (IndCtx.store s') r.toOption := by
  simp only [shapeTailM] at hrun
  obtain ⟨z, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨e, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨pz, hzl⟩ := zeroLevel_run_bs' q.ok k1
  obtain ⟨pe, he⟩ := lvlEq?_run_bs' ((q.trans pz).kok _ _ _ hc.kok) (decodeL_ext pz.ext hy) hzl k2
  have q2 : PStep s s2 := pz.trans pe
  obtain ⟨lvls, s3, k3, z3⟩ := AM.bind_ok z2
  have hlps := denoteCV_lps_bs' hT0
  obtain ⟨p3, hl⟩ := paramLevels_spec _ _ s2 s3 lvls q2.ok
    (denoteNListE_ext_bs' q2.ext _ _ hlps) k3
  have x3 := q2.ext.trans p3.ext
  obtain ⟨groups, s4, k4, z4⟩ := AM.bind_ok z3
  have hlenT : cvTs.length = cvTsP.length := (ConLeche.option_mapM_length hTs).symm
  rw [hlenT] at k4
  have g1 := denoteNListE_ext_bs' x3 _ _ (cvNames_go hTs)
  have g3 := dCtors_ext x3 _ _ (denoteCtors3_dCtors cs csP hcs)
  have G := blockGroups_spec (σ := σ) (cvTs.map (·.name)) (cvTsP.map (·.name)) lvls
    cvT0P.levelParams nPd cvTsP.length (cs.map fun c => (c.1, c.2.2))
    (csP.map fun c => (c.1, c.2.2))
  have G2 := G s3 s4 groups p3.ok ⟨g1, hl, g3⟩
  have k4' : Ind.blockGroups (cvTs.map (·.name)) lvls nPd cvTsP.length
      (cs.map fun c => (c.1, c.2.2)) s3 = .ok (groups, s4) := k4
  have R := G2 k4'
  have p4 := R.1
  have hg : groups.mapM (dCtors (IndCtx.store s4)) = some (ConLeche.blockGroups (cvTsP.map (·.name))
      cvT0P.levelParams nPd cvTsP.length (csP.map fun c => (c.1, c.2.2))) := R.2
  have x4 := x3.trans p4.ext
  obtain ⟨recsL, s5, k5, z5⟩ := AM.bind_ok z4
  obtain ⟨p5, hR⟩ := recsL_run (cvTs.map (·.name)) (cvTsP.map (·.name)) rs rsP s4 s5 recsL
    p4.ok (denoteNListE_ext_bs' x4 _ _ (cvNames_go hTs))
    (mapM_option_ext (fun a b h => dRecT_ext x4 a b h) _ _ hrs) k5
  have x5 := x4.trans p5.ext
  have q5 : PStep s s5 := ((q2.trans p3).trans p4).trans p5
  have hmem := members_denote cvTs cvTsP nIdxs groups _
    (mapM_option_ext (fun a b h => decCV_ext (x4.trans p5.ext) h) _ _ hTs)
    (mapM_option_ext (fun a b h => dCtors_ext p5.ext a b h) _ _ hg)
  have hy5 : Store.decodeL (IndCtx.store s5) y = some (resSortOfP cvT0P.type (nPd + nIdxs.headD 0)) :=
    decodeL_ext x5 hy
  have hRlps := denoteCV_lps_bs' hR0
  simp only [shapeTailP]
  cases hlp : cvR0.levelParams with
  | nil =>
    have hlpP : cvR0P.levelParams = [] := by
      rw [hlp] at hRlps; simp [denoteNList] at hRlps; exact hRlps
    rw [hlp] at z5
    simp only [hlpP, largeOfP]
    obtain ⟨anon, sA, kA, zA⟩ := AM.bind_ok z5
    obtain ⟨pA, hanon⟩ := internNAnon_run_bs' p5.ok kA
    obtain ⟨rfl, rfl⟩ := AM.pure_ok zA
    refine ⟨q.trans (q5.trans pA), _, rfl, ?_⟩
    simp only [dShape, mapM_option_ext (fun a b h => dMember_ext pA.ext a b h) _ _ hmem,
      mapM_option_ext (fun a b h => dRec_ext pA.ext a b h) _ _ hR, hanon,
      decodeL_ext pA.ext hy5, he, isProp_match_eq, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
  | cons elim relps =>
    rw [hlp] at hRlps
    simp only [denoteNList] at hRlps
    cases helim : Store.decodeN (IndCtx.store s) elim with
    | none => rw [helim] at hRlps; simp at hRlps
    | some elimP =>
    cases hrel : denoteNList (IndCtx.store s) relps with
    | none => rw [helim, hrel] at hRlps; simp at hRlps
    | some relpsP =>
    rw [helim, hrel] at hRlps
    have hlpP : cvR0P.levelParams = elimP :: relpsP := (Option.some.inj hRlps).symm
    have xs5 : Store.Ext (IndCtx.store s) (IndCtx.store s5) := q5.ext
    have g8 : (relps == cvT0.levelParams) = (relpsP == cvT0P.levelParams) :=
      beq_nhandleList_eq_bs' p5.ok.wf (denoteNListE_ext_bs' xs5 _ _ hrel)
        (denoteNListE_ext_bs' xs5 _ _ hlps)
    have g9 : cvT0.levelParams.contains elim = cvT0P.levelParams.contains elimP :=
      denoteNList_contains_bs' p5.ok.wf _ _ (denoteNListE_ext_bs' xs5 _ _ hlps) _ _
        (decodeN_ext xs5 helim)
    rw [hlp] at z5
    dsimp only at z5
    simp only [hlpP, largeOfP]
    rw [g8, g9] at z5
    by_cases hc2 : (relpsP == cvT0P.levelParams && !cvT0P.levelParams.contains elimP) = true
    · rw [ite_eq_left hc2] at z5 ⊢
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z5
      refine ⟨q.trans q5, _, rfl, ?_⟩
      simp only [dShape, hmem, hR, decodeN_ext xs5 helim, hy5, he, isProp_match_eq,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    · rw [ite_eq_right hc2] at z5 ⊢
      obtain ⟨anon, sA, kA, zA⟩ := AM.bind_ok z5
      obtain ⟨pA, hanon⟩ := internNAnon_run_bs' p5.ok kA
      obtain ⟨rfl, rfl⟩ := AM.pure_ok zA
      refine ⟨q.trans (q5.trans pA), _, rfl, ?_⟩
      simp only [dShape, mapM_option_ext (fun a b h => dMember_ext pA.ext a b h) _ _ hmem,
        mapM_option_ext (fun a b h => dRec_ext pA.ext a b h) _ _ hR, hanon,
        decodeL_ext pA.ext hy5, he, isProp_match_eq, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]

theorem all_mapM_eq {α β : Type} {d : α → Option β} {f : α → Bool} {g : β → Bool}
    (h : ∀ x y, d x = some y → f x = g y) :
    ∀ (xs : List α) (ys : List β), xs.mapM d = some ys → xs.all f = ys.all g := by
  intro xs
  induction xs with
  | nil =>
    intro ys hm
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm; rfl
  | cons x xs ih =>
    intro ys hm
    obtain ⟨y, ys', rfl, hx, hxs⟩ := mapM_option_cons_inv hm
    simp only [List.all_cons, h x y hx, ih ys' hxs]

theorem all_ctors3_eq {st : Store} {f : CValH × Nat × Nat → Bool}
    {g : ConstantVal × Nat × Nat → Bool}
    (h : ∀ cv a b cvP, Store.decCV st cv = some cvP → f (cv, a, b) = g (cvP, a, b)) :
    ∀ (cs : List (CValH × Nat × Nat)) (csP : List (ConstantVal × Nat × Nat)),
      denoteCtors3 st cs = some csP → cs.all f = csP.all g := by
  intro cs
  induction cs with
  | nil => intro csP hc; simp only [denoteCtors3, Option.some.injEq] at hc; subst hc; rfl
  | cons c cs ih =>
    intro csP hc
    obtain ⟨cv, a, b⟩ := c
    simp only [denoteCtors3] at hc
    cases h1 : Store.decCV st cv with
    | none => rw [h1] at hc; simp at hc
    | some x =>
      cases h2 : denoteCtors3 st cs with
      | none => rw [h1, h2] at hc; simp at hc
      | some xs =>
        rw [h1, h2] at hc
        obtain rfl := (Option.some.inj hc).symm
        simp only [List.all_cons, h cv a b x h1, ih xs h2]

theorem readBlockShape_run {env : Env} {fe : EnvV} (nPd : Nat)
    (block : List CInfoH) (blockP : List ConstantInfo) (s₀ s' : σ)
    (r : Except Ind.CheckError Ind.BlockShape) (hc : CheckOK Pf env fe s₀)
    (hb : denoteCIList (IndCtx.store s₀) block = some blockP)
    (hrun : Ind.readBlockShape nPd block s₀ = .ok (r, s')) :
    PStep s₀ s' ∧
      ROp (fun q st p => dShape st p = some q) (ConLeche.readBlockShape nPd blockP).toOption
        (IndCtx.store s') r.toOption := by
  have hok := hc.state
  rw [readBlockShape_eq]
  have hsp := blockSplit_spec (IndCtx.store s₀) block blockP hb
  unfold Ind.readBlockShape at hrun
  cases hA : Ind.blockSplit block with
  | none =>
    rw [hA] at hrun hsp
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨PStep.refl hok, ?_⟩
    simp only [ROp] at hsp ⊢
    rw [hsp]; rfl
  | some a =>
    rw [hA] at hrun hsp
    obtain ⟨q, hq, hrel⟩ := hsp
    rw [hq, Option.bind_some]
    obtain ⟨cvTs, cs, rs⟩ := a
    obtain ⟨cvTsP, csP, rsP⟩ := q
    obtain ⟨hTs, hcs, hrs⟩ := hrel
    dsimp only at hTs hcs hrs hrun ⊢
    rcases cvTs with _ | ⟨cvT0, cvTs'⟩
    · simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hTs
      subst hTs
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨PStep.refl hok, rfl⟩
    rcases rs with _ | ⟨⟨cvR0, mI0, rP0, rules0⟩, rs'⟩
    · simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hrs
      subst hrs
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      refine ⟨PStep.refl hok, ?_⟩
      show _ = none
      rcases cvTsP <;> rfl
    obtain ⟨cvT0P, cvTsP', rfl, hT0, -⟩ := mapM_option_cons_inv hTs
    obtain ⟨r0P, rsP', rfl, hr0, -⟩ := mapM_option_cons_inv hrs
    obtain ⟨hR0, -, -, -⟩ := dRecT_inv hr0
    obtain ⟨cvR0P, mI0P, rP0P, rules0P⟩ := r0P
    dsimp only at hR0 hrun
    simp only [shapeOfSplitP]
    generalize hTsL : cvT0 :: cvTs' = cvTs at hTs hrun
    generalize hrsL : (cvR0, mI0, rP0, rules0) :: rs' = rs at hrs hrun
    generalize hTsP : cvT0P :: cvTsP' = cvTsP at hTs ⊢
    generalize hrsP : (cvR0P, mI0P, rP0P, rules0P) :: rsP' = rsP at hrs ⊢
    have hlenT : cvTs.length = cvTsP.length := (ConLeche.option_mapM_length hTs).symm
    have hlenC : cs.length = csP.length := denoteCtors3_length_bs' hcs
    obtain ⟨cnt, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hcnt⟩ := blockMemberCounts_spec nPd cvTs.length cs.length
      (cvTs.map (·.name)) (cvTsP.map (·.name)) rs rsP 0 cvTs cvTsP s₀ s1 cnt hok
      ⟨cvNames_go hTs, hrs, hTs⟩ k1
    rw [hlenT, hlenC] at hcnt
    cases cnt with
    | error e =>
      dsimp only at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      refine ⟨p1, ?_⟩
      show _ = none
      rw [← hcnt]; rfl
    | ok nIdxs =>
    rw [← hcnt]
    dsimp only [Except.toOption] at z1 ⊢
    have x1 := p1.ext
    have hwf := p1.ok.wf
    have hlps := denoteNListE_ext_bs' x1 _ _ (denoteCV_lps_bs' hT0)
    have E1 : (cvTs.all fun c => c.levelParams == cvT0.levelParams)
        = (cvTsP.all fun c => c.levelParams == cvT0P.levelParams) :=
      all_mapM_eq (fun x y h => beq_nhandleList_eq_bs' hwf (denoteCV_lps_bs' h) hlps)
        cvTs cvTsP (mapM_option_ext (fun a b h => decCV_ext x1 h) _ _ hTs)
    have E2 : (cs.all fun c => c.2.1 == nPd) = (csP.all fun c => c.2.1 == nPd) :=
      all_ctors3_eq (fun cv a b cvP h => rfl) cs csP (denoteCtors3_ext x1 _ _ hcs)
    have E3 : (cs.all fun c => c.1.levelParams == cvT0.levelParams)
        = (csP.all fun c => c.1.levelParams == cvT0P.levelParams) :=
      all_ctors3_eq (fun cv a b cvP h => by
        simp only
        rw [beq_nhandleList_eq_bs' hwf (denoteCV_lps_bs' h) hlps])
        cs csP (denoteCtors3_ext x1 _ _ hcs)
    rw [E1, E2, E3] at z1
    by_cases h1 : (cvTsP.all fun c => c.levelParams == cvT0P.levelParams) = true
    case neg =>
      rw [ite_eq_left (by simpa using h1)] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      refine ⟨p1, ?_⟩
      show _ = none
      simp [h1]
    rw [ite_eq_right (by simpa using h1)] at z1
    by_cases h2 : (csP.all fun c => c.2.1 == nPd) = true
    case neg =>
      rw [ite_eq_left (by simpa using h2)] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      refine ⟨p1, ?_⟩
      show _ = none
      simp [h2]
    rw [ite_eq_right (by simpa using h2)] at z1
    by_cases h3 : (csP.all fun c => c.1.levelParams == cvT0P.levelParams) = true
    case neg =>
      rw [ite_eq_left (by simpa using h3)] at z1
      split at z1 <;>
        (obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
         refine ⟨p1, ?_⟩
         show _ = none
         simp [h3])
    rw [ite_eq_right (by simpa using h3)] at z1
    simp only [show ((cvTsP.all fun c => c.levelParams == cvT0P.levelParams) &&
        (csP.all fun c => c.2.1 == nPd) &&
        (csP.all fun c => c.1.levelParams == cvT0P.levelParams)) = true by simp [h1, h2, h3],
      ↓reduceIte]
    obtain ⟨o, s3, k3, z3⟩ := AM.bind_ok z1
    obtain ⟨hs3, hbp⟩ := stripPis_run_bs' _ p1.ok (decodeE_ext x1 (denoteCV_type_bs' hT0)) k3
    subst s3
    have hY : ∃ y s4, PStep s1 s4 ∧
        Store.decodeL (IndCtx.store s4) y = some (resSortOfP cvT0P.type (nPd + nIdxs.headD 0)) ∧
        shapeTailM nPd cvT0 cvR0 cvTs cs rs nIdxs y s4 = .ok (r, s') := by
      cases o with
      | none =>
        simp only [ROp] at hbp
        obtain ⟨y, s4, k4, z4⟩ := AM.bind_ok z3
        obtain ⟨pz, hz⟩ := zeroLevel_run_bs' p1.ok k4
        exact ⟨y, s4, pz, by simp only [resSortOfP, hbp]; exact hz, z4⟩
      | some qq =>
        obtain ⟨bs, e⟩ := qq
        obtain ⟨⟨xs, x⟩, hsp, -, hx⟩ := hbp
        dsimp only at z3 hx
        obtain ⟨v, s5, k5, z5⟩ := AM.bind_ok z3
        obtain ⟨hs5, hview⟩ := view_run_bs' k5
        subst s5
        cases v
        case sort u =>
          refine ⟨u, s1, PStep.refl p1.ok, ?_, z5⟩
          have hd := decodeE_of_view p1.ok.wf hview
          rw [hx] at hd
          cases hl : (IndCtx.store s1).decodeL u with
          | none => simp [hl] at hd
          | some l =>
            simp only [hl, Option.map_some, Option.some.injEq] at hd
            subst hd
            simp only [resSortOfP, hsp]
        all_goals
          (obtain ⟨y, s4, k4, z4⟩ := AM.bind_ok z5
           obtain ⟨pz, hz⟩ := zeroLevel_run_bs' p1.ok k4
           refine ⟨y, s4, pz, ?_, z4⟩
           simp only [resSortOfP, hsp]
           cases x
           case sort l =>
             exfalso
             obtain ⟨uh, hv', -⟩ := decodeE_sort_inv hx
             rw [hview] at hv'
             simp at hv'
           all_goals exact hz)
    obtain ⟨y, s4, p4, hy, z4⟩ := hY
    have x4 := x1.trans p4.ext
    exact shapeTail_run nPd cvT0 cvR0 cvT0P cvR0P cvTs cvTsP cs csP rs rsP nIdxs y hc (p1.trans p4)
      (decCV_ext x4 hT0) (decCV_ext x4 hR0)
      (mapM_option_ext (fun a b h => decCV_ext x4 h) _ _ hTs)
      (denoteCtors3_ext x4 _ _ hcs) (mapM_option_ext (fun a b h => dRecT_ext x4 a b h) _ _ hrs)
      hy z4

theorem blockFlagRecs_denote {st : Store} :
    ∀ (block : List CInfoH) (b : List ConstantInfo),
      denoteCIList st block = some b →
      ConLeche.blockFlagRecs b = Ind.blockFlagRecs block := by
  intro block
  induction block with
  | nil =>
    intro b h
    simp only [denoteCIList, Option.some.injEq] at h
    subst h; rfl
  | cons c cs ih =>
    intro b h
    obtain ⟨x, xs, rfl, h1, h2⟩ := denoteCIList_cons_inv h
    cases c with
    | indInfo v caps =>
      simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h1
      obtain ⟨cv, -, capsP, hcaps, rfl⟩ := h1
      simp only [Store.decCaps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hcaps
      obtain ⟨a, -, b', -, rfl⟩ := hcaps
      simp only [ConLeche.blockFlagRecs, Ind.blockFlagRecs, ih xs h2]
    | _ =>
      simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h1
      first
      | (obtain ⟨_, -, rfl⟩ := h1; rfl)
      | (obtain ⟨_, -, _, -, rfl⟩ := h1; rfl)

theorem dShape_setFlags {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    (f : Option (List IndFlags)) (h : dShape st p = some pP) :
    dShape st { p with flags := f } = some { pP with flags := f } := by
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
  | some so =>
  rw [h1, h2, h3, h4] at h
  obtain rfl := (Option.some.inj h).symm
  rfl

theorem readBlock_run {env : Env} {fe : EnvV} (nPd : Nat)
    (block : List CInfoH) (blockP : List ConstantInfo) (s₀ s' : σ)
    (r : Except Ind.CheckError Ind.BlockShape) (hc : CheckOK Pf env fe s₀)
    (hb : denoteCIList (IndCtx.store s₀) block = some blockP)
    (hrun : Ind.readBlock nPd block s₀ = .ok (r, s')) :
    PStep s₀ s' ∧
      ROp (fun q st p => dShape st p = some q) (ConLeche.readBlock nPd blockP).toOption
        (IndCtx.store s') r.toOption := by
  unfold Ind.readBlock at hrun
  obtain ⟨r0, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hrel⟩ := readBlockShape_run nPd block blockP s₀ s1 r0 hc hb k1
  have hfl : ConLeche.blockFlagsOf blockP = Ind.blockFlagsOf block := by
    simp only [ConLeche.blockFlagsOf, Ind.blockFlagsOf, blockFlagRecs_denote block blockP hb]
  unfold ConLeche.readBlock
  cases r0 with
  | error e =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    refine ⟨p1, ?_⟩
    simp only [ROp, Except.toOption] at hrel ⊢
    cases h : ConLeche.readBlockShape nPd blockP with
    | error _ => rfl
    | ok _ => rw [h] at hrel; exact nomatch hrel
  | ok p =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    refine ⟨p1, ?_⟩
    obtain ⟨q, hq, hd⟩ := hrel
    cases h : ConLeche.readBlockShape nPd blockP with
    | error _ => rw [h] at hq; exact nomatch hq
    | ok q' =>
      rw [h] at hq
      obtain rfl := (Option.some.inj hq)
      refine ⟨{ q' with flags := ConLeche.blockFlagsOf blockP }, rfl, ?_⟩
      rw [hfl]
      exact dShape_setFlags _ hd

theorem readBlock_spec {env : Env} (fe : EnvV) (nP : Nat)
    (block : List CInfoH) (b : List ConstantInfo) :
    CSpec σ Pf env fe (fun st => denoteCIList st block = some b)
      (Ind.readBlock nP block)
      (fun st r => ROp (fun q st p => dShape st p = some q) (ConLeche.readBlock nP b).toOption
        st r.toOption) := by
  intro s₀ s' r hok hb hrun
  obtain ⟨p1, hrel⟩ := readBlock_run nP block b s₀ s' r hok hb hrun
  exact ⟨p1.toCore hok, hrel⟩

end ConLecheX86.Link.Ind
