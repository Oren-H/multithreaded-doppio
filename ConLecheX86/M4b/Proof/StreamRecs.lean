-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module
public import ConLecheX86.M4b.Proof.RecCheck
public import ConLeche.Kernel.Inductives.StreamRecs
public import ConLeche.Verify.Cached.BridgeCS3
public import ConLeche.Verify.Inductives.StreamRecsInv
public import ConLeche.Verify.IndFrame
public import ConLecheX86.M4b.Proof.BlockShape
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Compat
public import ConLecheX86.M3a.LiftLink
public import ConLecheX86.M3a.Inst1Link

@[expose] public section

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}

namespace SRB

open ConLecheX86.Link

theorem mapM_option_cons_inv_sr' {α β : Type} {f : α → Option β} {x : α} {xs : List α}
    {ys : List β} (h : (x :: xs).mapM f = some ys) :
    ∃ y ys', ys = y :: ys' ∧ f x = some y ∧ xs.mapM f = some ys' := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨y, hy, ys', hys, rfl⟩ := h
  exact ⟨y, ys', rfl, hy, hys⟩

theorem mapM_option_nil_inv_sr' {α β : Type} {f : α → Option β} {ys : List β}
    (h : ([] : List α).mapM f = some ys) : ys = [] := by
  simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
  exact h.symm

theorem failDanglingE_ok_sr' {α : Type} {r : α} {s s' : σ}
    (h : (failDanglingE : AM σ α) s = .ok (r, s')) : False :=
  AM.fail_ok h

theorem getStore_run_sr' {s s' : σ} {st : Store}
    (h : (getStore : AM σ Store) s = .ok (st, s')) : st = IndCtx.store s ∧ s' = s := by
  have e : (getStore : AM σ Store) s = .ok (IndCtx.store s, s) := rfl
  rw [e] at h
  have he := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem getStore_bind_sr' {α : Type} (f : Store → AM σ α) (s : σ) :
    ((getStore : AM σ Store) >>= f) s = f (IndCtx.store s) s := rfl

def nodeTag_sr' : NodeE → ETag
  | .bvar _ => .bvar
  | .fvar _ _ => .fvar
  | .sort _ => .sort
  | .const _ _ => .const
  | .app _ _ => .app
  | .lam _ _ => .lam
  | .forallE _ _ => .forallE
  | .letE _ _ _ => .letE
  | .natLit _ | .strLit _ => .lit
  | .proj _ _ _ => .proj

theorem tagOf_run_sr' {s s' : σ} {h : Handle} {t : ETag}
    (hrun : tagOf h s = .ok (t, s')) :
    s' = s ∧ ∃ v, (IndCtx.store s).viewE? h = some v ∧ t = nodeTag_sr' v := by
  unfold tagOf at hrun
  rw [getStore_bind_sr'] at hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => rw [hv] at hrun; exact absurd hrun (fun hc => failDanglingE_ok_sr' hc)
  | some v =>
    rw [hv] at hrun
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, _, rfl, rfl⟩)

theorem view_run_sr' {s s' : σ} {h : Handle} {v : NodeE}
    (hrun : view h s = .ok (v, s')) : s' = s ∧ (IndCtx.store s).viewE? h = some v := by
  unfold view at hrun
  rw [getStore_bind_sr'] at hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => rw [hv] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

theorem viewApp_run_sr' {s s' : σ} {h : Handle} {r : Option (Handle × Handle)}
    (hrun : viewApp h s = .ok (r, s')) :
    s' = s ∧ ∀ f a, (IndCtx.store s).viewE? h = some (.app f a) → r = some (f, a) := by
  unfold viewApp at hrun
  rw [getStore_bind_sr'] at hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, fun _ _ hh => nomatch hh⟩
  | some v =>
    rw [hv] at hrun
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; refine ⟨rfl, ?_⟩; intro f a hh; simp_all)

theorem viewBind_run_sr' {s s' : σ} {h : Handle} {r : Option (Handle × Handle)}
    (hrun : viewBind h s = .ok (r, s')) :
    s' = s ∧ (∀ ty b, (IndCtx.store s).viewE? h = some (.forallE ty b) → r = some (ty, b)) ∧
      (∀ ty b, (IndCtx.store s).viewE? h = some (.lam ty b) → r = some (ty, b)) := by
  unfold viewBind at hrun
  rw [getStore_bind_sr'] at hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, (fun _ _ hh => nomatch hh), (fun _ _ hh => nomatch hh)⟩
  | some v =>
    rw [hv] at hrun
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; refine ⟨rfl, ?_, ?_⟩) <;>
      (intro ty b hh; simp_all)

theorem viewConst_run_sr' {s s' : σ} {h : Handle} {r : Option (Handle × Handle)}
    (hrun : viewConst h s = .ok (r, s')) :
    s' = s ∧ ∀ n us, (IndCtx.store s).viewE? h = some (.const n us) → r = some (n, us) := by
  unfold viewConst at hrun
  rw [getStore_bind_sr'] at hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, fun _ _ hh => nomatch hh⟩
  | some v =>
    rw [hv] at hrun
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; refine ⟨rfl, ?_⟩; intro n us hh; simp_all)

theorem viewFVarTy_run_sr' {s s' : σ} {h : Handle} {r : Option Handle}
    (hrun : viewFVarTy h s = .ok (r, s')) :
    s' = s ∧ ∀ i ty, (IndCtx.store s).viewE? h = some (.fvar i ty) → r = some ty := by
  unfold viewFVarTy at hrun
  rw [getStore_bind_sr'] at hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, fun _ _ hh => nomatch hh⟩
  | some v =>
    rw [hv] at hrun
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; refine ⟨rfl, ?_⟩; intro i ty hh; simp_all)

theorem viewLs_run_sr' {s s' : σ} {h : Handle} {r : List Handle}
    (hrun : viewLs h s = .ok (r, s')) : s' = s ∧ (IndCtx.store s).viewLs? h = some r := by
  unfold viewLs at hrun
  rw [getStore_bind_sr'] at hrun
  cases hv : (IndCtx.store s).viewLs? h with
  | none => rw [hv] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

theorem readLevelM_run_sr' {s s' : σ} {h : Handle} {u : Level}
    (hrun : readLevelM h s = .ok (u, s')) : s' = s ∧ (IndCtx.store s).decodeL h = some u := by
  unfold readLevelM at hrun
  rw [getStore_bind_sr'] at hrun
  cases hv : (IndCtx.store s).decodeL h with
  | none => rw [hv] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

theorem readLevelsM_run_sr' {s s' : σ} {h : Handle} {us : List Level}
    (hrun : readLevelsM h s = .ok (us, s')) : s' = s ∧ (IndCtx.store s).decodeLs h = some us := by
  unfold readLevelsM at hrun
  rw [getStore_bind_sr'] at hrun
  cases hv : (IndCtx.store s).decodeLs h with
  | none => rw [hv] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

theorem readNameM_run_sr' {s s' : σ} {h : Handle} {n : Name}
    (hrun : readNameM h s = .ok (n, s')) : s' = s ∧ (IndCtx.store s).decodeN h = some n := by
  unfold readNameM at hrun
  rw [getStore_bind_sr'] at hrun
  cases hv : (IndCtx.store s).decodeN h with
  | none => rw [hv] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

theorem readLevelM_pstep_sr' {s s' : σ} {h : Handle} {u : Level}
    (hok : StateOK s) (hrun : readLevelM h s = .ok (u, s')) : PStep s s' := by
  obtain ⟨rfl, -⟩ := readLevelM_run_sr' hrun
  exact PStep.refl hok

theorem find?_run_sr' {fe : EnvV} {s s' : σ} {n : Handle} {r : Option CInfoH}
    (hrun : (fe.find? n : AM σ (Option CInfoH)) s = .ok (r, s')) :
    s' = s ∧ r = EnvV.findV (IndCtx.store s) fe n := by
  have e : (fe.find? n : AM σ (Option CInfoH)) s = .ok (EnvV.findV (IndCtx.store s) fe n, s) := rfl
  rw [e] at hrun
  have he := Except.ok.inj hrun
  exact ⟨(congrArg Prod.snd he).symm, (congrArg Prod.fst he).symm⟩

theorem findTable?_run_sr' {fe : EnvV} {s s' : σ} {n : Handle} {r : Option ProjTableH}
    (hrun : (fe.findTable? n : AM σ (Option ProjTableH)) s = .ok (r, s')) :
    s' = s ∧ r = EnvV.findTableV (IndCtx.store s) fe n := by
  have e : (fe.findTable? n : AM σ (Option ProjTableH)) s =
      .ok (EnvV.findTableV (IndCtx.store s) fe n, s) := rfl
  rw [e] at hrun
  have he := Except.ok.inj hrun
  exact ⟨(congrArg Prod.snd he).symm, (congrArg Prod.fst he).symm⟩

theorem PStep.of_grows_sr' {s : σ} {st' : Store} (hok : StateOK s) (hwf' : st'.WF)
    (hg : Kept.Grows (IndCtx.store s) st') : PStep s (IndCtx.setStore s st') := by
  have e := (hI (σ := σ)).store_set s st'
  refine ⟨⟨?_, ?_⟩, ?_, fun P env V hk => (hI (σ := σ)).grow hk hg hwf'⟩
  · rw [e]; exact hwf'
  · rw [e]; exact hg.ext.ctx.trans hok.ctx
  · rw [e]; exact hg.ext

theorem runStoreW_run_sr' {α : Type} {f : Store → Option (α × Store)} {s s' : σ} {a : α}
    (hrun : (runStoreW f : AM σ α) s = .ok (a, s')) :
    ∃ st', f (IndCtx.store s) = some (a, st') ∧ s' = IndCtx.setStore s st' := by
  unfold runStoreW at hrun
  rw [getStore_bind_sr'] at hrun
  cases hf : f (IndCtx.store s) with
  | none => rw [hf] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨a', st'⟩ := p
    rw [hf] at hrun
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok hrun
    have e3 := AM.modify_ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨st', rfl, e3⟩

theorem intern_run_sr' {v : Node} {s s' : σ} {h : Handle}
    (hrun : (intern v : AM σ Handle) s = .ok (h, s')) :
    ∃ st', (IndCtx.store s).intern v = some (h, st') ∧ s' = IndCtx.setStore s st' := by
  unfold intern at hrun
  rw [getStore_bind_sr'] at hrun
  cases hf : (IndCtx.store s).intern v with
  | none => rw [hf] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨a', st'⟩ := p
    rw [hf] at hrun
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok hrun
    have e3 := AM.modify_ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨st', rfl, e3⟩

theorem intern_grow_sr' {v : Node} {s s' : σ} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v)
    (hrun : (intern v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Kept.Grows (IndCtx.store s) (IndCtx.store s') ∧
      (IndCtx.store s).intern v = some (h, IndCtx.store s') := by
  obtain ⟨st', hi, rfl⟩ := intern_run_sr' hrun
  have hwf' := (intern_spec hok.wf hk hi).1
  have hg := Kept.intern_grows hok.wf hk hi
  have e := (hI (σ := σ)).store_set s st'
  exact ⟨PStep.of_grows_sr' hok hwf' hg, by rw [e]; exact hg, by rw [e]; exact hi⟩

/-! ### Decodes: transport, inversion, comparison -/

theorem denote_ext_sr' {st st' : Store} {h : Handle} {e : Expr}
    (hd : st.decodeE h = some e) (hx : Store.Ext st st') : st'.decodeE h = some e :=
  decodeE_ext hx hd

theorem denoteEList_ext_sr' {st st' : Store} (hx : Store.Ext st st') :
    ∀ (bs : List Handle) (xs : List Expr), denoteEList st bs = some xs → denoteEList st' bs = some xs
  | [], _, h => h
  | b :: bs, xs, h => by
    simp only [denoteEList] at h ⊢
    cases hb : st.decodeE b with
    | none => rw [hb] at h; simp at h
    | some x =>
      cases hr : denoteEList st bs with
      | none => rw [hb, hr] at h; simp at h
      | some ys =>
        rw [hb, hr] at h
        rw [decodeE_ext hx hb, denoteEList_ext_sr' hx bs ys hr]
        exact h

theorem denoteNList_ext_sr' {st st' : Store} (hx : Store.Ext st st') :
    ∀ (bs : List Handle) (xs : List Name), denoteNList st bs = some xs → denoteNList st' bs = some xs
  | [], _, h => h
  | b :: bs, xs, h => by
    simp only [denoteNList] at h ⊢
    cases hb : st.decodeN b with
    | none => rw [hb] at h; simp at h
    | some x =>
      cases hr : denoteNList st bs with
      | none => rw [hb, hr] at h; simp at h
      | some ys =>
        rw [hb, hr] at h
        rw [decodeN_ext hx hb, denoteNList_ext_sr' hx bs ys hr]
        exact h

theorem denoteRules_ext_sr' {st st' : Store} (hx : Store.Ext st st') :
    ∀ (bs : List RecRuleH) (xs : List RecRule), denoteRules st bs = some xs →
      denoteRules st' bs = some xs
  | [], _, h => h
  | b :: bs, xs, h => by
    simp only [denoteRules] at h ⊢
    cases hb : st.decRule b with
    | none => rw [hb] at h; simp at h
    | some x =>
      cases hr : denoteRules st bs with
      | none => rw [hb, hr] at h; simp at h
      | some ys =>
        rw [hb, hr] at h
        rw [decRule_ext hx hb, denoteRules_ext_sr' hx bs ys hr]
        exact h

theorem denoteLList_eq_sr' (st : Store) : ∀ hs : List Handle, denoteLList st hs = st.decodeLList hs
  | [] => rfl
  | h :: hs => by
    simp only [denoteLList, Store.decodeLList, denoteLList_eq_sr' st hs]
    cases st.decodeL h <;> cases st.decodeLList hs <;> rfl

theorem denoteLList_inj_sr' {st : Store} (hwf : st.WF) {as bs : List Handle} {xs : List Level}
    (ha : denoteLList st as = some xs) (hb : denoteLList st bs = some xs) : as = bs := by
  rw [denoteLList_eq_sr'] at ha hb
  exact decodeLList_inj hwf ha hb

theorem denoteLs_of_view_sr' {st : Store} {u : Handle} {v : List Handle} {ls : List Level}
    (hv : st.viewLs? u = some v) (hd : st.decodeLs u = some ls) : denoteLList st v = some ls := by
  obtain ⟨hs, hv', -, hl⟩ := decodeLs_inv hd
  rw [hv] at hv'
  obtain rfl := Option.some.inj hv'
  rw [denoteLList_eq_sr']; exact hl

theorem denote_const_inv_sr' {st : Store} (hwf : st.WF) {h n us : Handle} {e : Expr}
    (hw : st.viewE? h = some (.const n us)) (he : st.decodeE h = some e) :
    ∃ nm ls, e = .const nm ls ∧ st.decodeN n = some nm ∧ st.decodeLs us = some ls := by
  rw [decodeE_of_view hwf hw] at he
  obtain ⟨nm, ls, hn, hl, rfl⟩ := opt2_eq_some.mp he
  exact ⟨nm, ls, rfl, hn, hl⟩

theorem denote_forallE_inv_sr' {st : Store} (hwf : st.WF) {h ty b : Handle} {hP : Expr}
    (hv : st.viewE? h = some (.forallE ty b)) (hd : st.decodeE h = some hP) :
    ∃ dP bP, hP = .forallE dP bP ∧ st.decodeE ty = some dP ∧ st.decodeE b = some bP := by
  rw [decodeE_of_view hwf hv] at hd
  obtain ⟨x, y, hx, hy, hxy⟩ := opt2_eq_some.mp hd
  exact ⟨x, y, hxy.symm, hx, hy⟩

theorem nodeTag_of_decode_sr' {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} {e : Expr}
    (hv : st.viewE? h = some v) (hd : st.decodeE h = some e) : nodeTag_sr' v = exprTag e := by
  have hb : ∀ w, v = .strLit w → nodeTag_sr' v = exprTag e := by
    rintro w rfl
    obtain ⟨l, -, rfl⟩ := decodeE_bytesLit hv hd
    rfl
  rw [decodeE_of_view hwf hv] at hd
  cases v
  case strLit w => exact hb w rfl
  all_goals simp only [opt2, opt3, Option.map_eq_some_iff] at hd
  all_goals first
    | (cases hd; rfl)
    | (obtain ⟨_, -, rfl⟩ := hd; rfl)
    | (split at hd <;> first | (cases hd; rfl) | cases hd)

theorem tagOf_decode_sr' {s s' : σ} {h : Handle} {t : ETag} {e : Expr} (hok : StateOK s)
    (hd : (IndCtx.store s).decodeE h = some e) (hrun : tagOf h s = .ok (t, s')) :
    s' = s ∧ t = exprTag e := by
  obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_sr' hrun
  exact ⟨rfl, nodeTag_of_decode_sr' hok.wf hv hd⟩

theorem denoteEList_append_sr' {st : Store} :
    ∀ {a : List Handle} {as : List Expr} {b : List Handle} {bs : List Expr},
      denoteEList st a = some as → denoteEList st b = some bs →
      denoteEList st (a ++ b) = some (as ++ bs)
  | [], as, b, bs, ha, hb => by
    simp only [denoteEList, Option.some.injEq] at ha; subst ha; simpa using hb
  | x :: a, as, b, bs, ha, hb => by
    simp only [denoteEList] at ha
    cases hx : st.decodeE x with
    | none => rw [hx] at ha; simp at ha
    | some y =>
      cases hr : denoteEList st a with
      | none => rw [hx, hr] at ha; simp at ha
      | some ys =>
        rw [hx, hr] at ha
        obtain rfl := (Option.some.inj ha).symm
        simp only [List.cons_append, denoteEList, hx, denoteEList_append_sr' hr hb]

theorem beq_of_denoteE_sr' {st : Store} (hwf : st.WF) {i j : Handle} {x y : Expr}
    (hi : st.decodeE i = some x) (hj : st.decodeE j = some y) : (i == j) = (x == y) :=
  (beq_decodeE hwf hi hj).symm

theorem beq_of_denoteEList_sr' {st : Store} (hwf : st.WF) :
    ∀ {as bs : List Handle} {xs ys : List Expr},
      denoteEList st as = some xs → denoteEList st bs = some ys → (as == bs) = (xs == ys) := by
  intro as bs xs ys ha hb
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl; rw [ha] at hb; exact Option.some.inj hb
  · rintro rfl
    rw [denoteEList_eq_mapM] at ha hb
    induction as generalizing bs xs with
    | nil =>
      cases bs with
      | nil => rfl
      | cons b bs =>
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at ha
        subst ha
        obtain ⟨_, _, hc, -, -⟩ := mapM_option_cons_inv_sr' hb
        exact absurd hc (List.cons_ne_nil _ _).symm
    | cons a as ih =>
      cases bs with
      | nil =>
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hb
        subst hb
        obtain ⟨_, _, hc, -, -⟩ := mapM_option_cons_inv_sr' ha
        exact absurd hc (List.cons_ne_nil _ _).symm
      | cons b bs =>
        obtain ⟨y, ys, rfl, hy, hys⟩ := mapM_option_cons_inv_sr' ha
        obtain ⟨y', ys', he, hy', hys'⟩ := mapM_option_cons_inv_sr' hb
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        rw [decodeE_inj hwf hy hy', ih hys hys']

theorem denoteEList_getElem?_sr' {st : Store} :
    ∀ {hs : List Handle} {xs : List Expr}, denoteEList st hs = some xs → ∀ (j : Nat),
      (hs[j]? = none ↔ xs[j]? = none) ∧
        ∀ h, hs[j]? = some h → ∃ x, xs[j]? = some x ∧ st.decodeE h = some x
  | [], xs, h, j => by
    simp only [denoteEList, Option.some.injEq] at h; subst h; simp
  | a :: as, xs, h, j => by
    simp only [denoteEList] at h
    cases ha : st.decodeE a with
    | none => rw [ha] at h; simp at h
    | some x =>
      cases has : denoteEList st as with
      | none => rw [ha, has] at h; simp at h
      | some ys =>
        rw [ha, has] at h
        obtain rfl := (Option.some.inj h).symm
        cases j with
        | zero => exact ⟨by simp, fun h hh => ⟨x, rfl, by simp at hh; subst hh; exact ha⟩⟩
        | succ j =>
          simpa using denoteEList_getElem?_sr' has j

theorem denoteOpen_some_sr' {st : Store} {fvs : List Handle} {e : Handle}
    {xs : List Expr} {x : Expr} (h1 : denoteEList st fvs = some xs)
    (h2 : st.decodeE e = some x) : denoteOpen st (some (fvs, e)) = some (some (xs, x)) := by
  simp [denoteOpen, h1, h2]

theorem denoteOpen_some_inv_sr' {st : Store} {fvs : List Handle} {e : Handle}
    {o : Option (List Expr × Expr)} (h : denoteOpen st (some (fvs, e)) = some o) :
    ∃ xs x, o = some (xs, x) ∧ denoteEList st fvs = some xs ∧ st.decodeE e = some x := by
  simp only [denoteOpen, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨xs, h1, x, h2, rfl⟩ := h
  exact ⟨xs, x, rfl, h1, h2⟩

theorem denoteRule_inv_sr' {st : Store} {rl : RecRuleH} {R : RecRule}
    (h : st.decRule rl = some R) :
    st.decodeN rl.ctor = some R.ctor ∧ st.decFire rl.fire = some R.fire ∧
      st.decodeE rl.rhs = some R.rhs ∧ rl.nfields = R.nfields := by
  unfold Store.decRule at h
  cases hc : st.decodeN rl.ctor <;> cases hf : st.decFire rl.fire <;>
    cases hr : st.decodeE rl.rhs <;> simp [hc, hf, hr, bind, pure] at h
  subst h
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem denoteCV_inv_sr' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : st.decCV cv = some c) :
    st.decodeN cv.name = some c.name ∧ denoteNList st cv.levelParams = some c.levelParams ∧
      st.decodeE cv.type = some c.type := by
  unfold Store.decCV Store.decNs at h
  cases hc : st.decodeN cv.name <;> cases hl : cv.lps.mapM st.decodeN <;>
    cases hr : st.decodeE cv.type <;> simp [hc, hl, hr, bind, pure] at h
  subst h
  refine ⟨rfl, ?_, rfl⟩
  rw [denoteNList_eq_mapM]; exact hl

theorem denoteCV_type_sr' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : st.decCV cv = some c) : st.decodeE cv.type = some c.type := (denoteCV_inv_sr' h).2.2

theorem denoteCV_name_sr' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : st.decCV cv = some c) : st.decodeN cv.name = some c.name := (denoteCV_inv_sr' h).1

theorem beq_handle_eq_sr' {st : Store} (hwf : st.WF) {c n : Handle} {nm y : Name}
    (hn : st.decodeN c = some nm) (hy : st.decodeN n = some y) : (c == n) = (nm == y) :=
  (beq_decodeN hwf hn hy).symm

/-! ### The spine and telescope readers, in run form -/

theorem getAppFn_run_sr' : ∀ (fuel : Nat) {s₀ s' : σ} {h r : Handle} {hP : Expr},
    StateOK s₀ → (IndCtx.store s₀).decodeE h = some hP →
    getAppFn fuel h s₀ = .ok (r, s') → s' = s₀ ∧ (IndCtx.store s₀).decodeE r = some hP.getAppFn
  | 0, _, _, _, _, _, _, _, hrun => by
    simp only [getAppFn] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | fuel + 1, s₀, s', h, r, hP, hok, hd, hrun => by
    simp only [getAppFn] at hrun
    obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_decode_sr' hok hd k1
    cases hP
    case app fP aP =>
      simp only [exprTag, beq_self_eq_true, ↓reduceIte] at z1
      obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨rfl, ho⟩ := viewApp_run_sr' k2
      obtain ⟨f, a, hv, -, -, hf, -⟩ := decodeE_app_inv hd
      rw [ho f a hv] at z2
      obtain ⟨rfl, hr⟩ := getAppFn_run_sr' fuel hok hf z2
      exact ⟨rfl, by simpa only [Expr.getAppFn] using hr⟩
    all_goals
      simp only [exprTag] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      exact ⟨rfl, by simpa only [Expr.getAppFn] using hd⟩

theorem getAppArgs_run_sr' : ∀ (fuel : Nat) {s₀ s' : σ} {h : Handle} {rs : List Handle}
    {hP : Expr}, StateOK s₀ → (IndCtx.store s₀).decodeE h = some hP →
    getAppArgs fuel h s₀ = .ok (rs, s') →
    s' = s₀ ∧ denoteEList (IndCtx.store s₀) rs = some hP.getAppArgs
  | 0, _, _, _, _, _, _, _, hrun => by
    simp only [getAppArgs] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | fuel + 1, s₀, s', h, rs, hP, hok, hd, hrun => by
    simp only [getAppArgs] at hrun
    obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_decode_sr' hok hd k1
    cases hP
    case app fP aP =>
      simp only [exprTag, beq_self_eq_true, ↓reduceIte] at z1
      obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨rfl, ho⟩ := viewApp_run_sr' k2
      obtain ⟨f, a, hv, -, -, hf, ha⟩ := decodeE_app_inv hd
      rw [ho f a hv] at z2
      obtain ⟨as, s3, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨rfl, has⟩ := getAppArgs_run_sr' fuel hok hf k3
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
      refine ⟨rfl, ?_⟩
      simp only [Expr.getAppArgs]
      exact denoteEList_append_sr' has (by simp [denoteEList, ha])
    all_goals
      simp only [exprTag] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      exact ⟨rfl, by simp only [Expr.getAppArgs]; rfl⟩

theorem stripPis_pstep_sr' : ∀ (k : Nat) {s₀ s' : σ} {c : Handle} {cP : Expr}
    {r : Option (List Handle × Handle)}, StateOK s₀ → (IndCtx.store s₀).decodeE c = some cP →
    stripPis k c s₀ = .ok (r, s') →
    s' = s₀ ∧ denoteOpen (IndCtx.store s₀) r = some (Expr.stripPis k cP)
  | 0, s₀, s', c, cP, r, hok, hd, hrun => by
    simp only [stripPis] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, by simp [denoteOpen, denoteEList, hd, Expr.stripPis]⟩
  | k + 1, s₀, s', c, cP, r, hok, hd, hrun => by
    simp only [stripPis] at hrun
    obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_decode_sr' hok hd k1
    cases cP
    case forallE dP bP =>
      simp only [exprTag, beq_self_eq_true, ↓reduceIte] at z1
      obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨rfl, ho, -⟩ := viewBind_run_sr' k2
      obtain ⟨ty, b, hv, -, -, hty, hb⟩ := decodeE_forallE_inv hd
      rw [ho ty b hv] at z2
      obtain ⟨o2, s3, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨rfl, ho2⟩ := stripPis_pstep_sr' k hok hb k3
      simp only [Expr.stripPis]
      cases o2 with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
        have : Expr.stripPis k bP = none := (Option.some.inj ho2).symm
        exact ⟨rfl, by simp [denoteOpen, this]⟩
      | some q =>
        obtain ⟨bs, e⟩ := q
        obtain ⟨xs, x, hx, h1, h2⟩ := denoteOpen_some_inv_sr' ho2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
        refine ⟨rfl, ?_⟩
        rw [hx]
        simp [denoteOpen, denoteEList, hty, h1, h2]
    all_goals
      simp only [exprTag] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      exact ⟨rfl, rfl⟩

theorem stripPis_none_sr' {st : Store} {k : Nat} {cP : Expr}
    (h : denoteOpen st none = some (Expr.stripPis k cP)) :
    Expr.stripPis k cP = none := (Option.some.inj h).symm

theorem stripLams_pstep_sr' : ∀ (k : Nat) {s₀ s' : σ} {c : Handle} {cP : Expr}
    {r : Option (List Handle × Handle)}, StateOK s₀ → (IndCtx.store s₀).decodeE c = some cP →
    stripLams k c s₀ = .ok (r, s') →
    s' = s₀ ∧ denoteOpen (IndCtx.store s₀) r = some (Expr.stripLams k cP)
  | 0, s₀, s', c, cP, r, hok, hd, hrun => by
    simp only [stripLams] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, by simp [denoteOpen, denoteEList, hd, Expr.stripLams]⟩
  | k + 1, s₀, s', c, cP, r, hok, hd, hrun => by
    simp only [stripLams] at hrun
    obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_decode_sr' hok hd k1
    cases cP
    case lam dP bP =>
      simp only [exprTag, beq_self_eq_true, ↓reduceIte] at z1
      obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨rfl, -, ho⟩ := viewBind_run_sr' k2
      obtain ⟨ty, b, hv, -, -, hty, hb⟩ := decodeE_lam_inv hd
      rw [ho ty b hv] at z2
      obtain ⟨o2, s3, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨rfl, ho2⟩ := stripLams_pstep_sr' k hok hb k3
      simp only [Expr.stripLams]
      cases o2 with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
        have : Expr.stripLams k bP = none := (Option.some.inj ho2).symm
        exact ⟨rfl, by simp [denoteOpen, this]⟩
      | some q =>
        obtain ⟨bs, e⟩ := q
        obtain ⟨xs, x, hx, h1, h2⟩ := denoteOpen_some_inv_sr' ho2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
        refine ⟨rfl, ?_⟩
        rw [hx]
        simp [denoteOpen, denoteEList, hty, h1, h2]
    all_goals
      simp only [exprTag] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      exact ⟨rfl, rfl⟩

theorem fvarTypeD_run_sr' {s₀ s' : σ} {h r : Handle} {hP : Expr}
    (hok : StateOK s₀) (hd : (IndCtx.store s₀).decodeE h = some hP)
    (hrun : fvarTypeD h s₀ = .ok (r, s')) :
    s' = s₀ ∧ (IndCtx.store s₀).decodeE r = some hP.fvarTypeD := by
  unfold fvarTypeD at hrun
  obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := tagOf_decode_sr' hok hd k1
  cases hP
  case fvar i tyP =>
    simp only [exprTag, beq_self_eq_true, ↓reduceIte] at z1
    obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨rfl, ho⟩ := viewFVarTy_run_sr' k2
    obtain ⟨_, ty, -, hv, -, hty⟩ := decodeE_fvar_inv hd
    rw [ho _ ty hv] at z2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    exact ⟨rfl, hty⟩
  all_goals
    simp only [exprTag] at z1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    exact ⟨rfl, hd⟩

/-! ### Interns and walks, in run form -/

theorem internBVarE_run_sr' {s s' : σ} {i : Nat} {h : Handle} (hok : StateOK s)
    (hrun : internBVarE i s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.bvar i) := by
  unfold internBVarE internE at hrun
  obtain ⟨q, hg, hi⟩ := intern_grow_sr' hok (by trivial) hrun
  exact ⟨q, (mkBVar_spec hok.wf hi).2.2⟩

theorem internFVarE_run_sr' {s s' : σ} {i : Nat} {ty h : Handle} {tyP : Expr} (hok : StateOK s)
    (hty : (IndCtx.store s).decodeE ty = some tyP)
    (hrun : (Ind.internFVarE i ty : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.fvar i tyP) := by
  obtain ⟨q, hg, hi⟩ := intern_grow_sr' hok (by simp [Store.KidsOK, hty]) (internFVarE_inv hrun).2
  exact ⟨q, (mkFVar_spec hok.ctx hok.wf hty ((mkFVar_eq (internFVarE_inv hrun).1).trans hi)).2.2⟩

theorem liftLooseBVarsFast_run_sr' {fuel n c : Nat} {s s' : σ} {e r : Handle} {E : Expr}
    (hok : StateOK s) (he : (IndCtx.store s).decodeE e = some E)
    (hrun : liftLooseBVarsFast fuel n c e s = .ok (r, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE r = some (Expr.liftLooseBVars n c E) := by
  unfold liftLooseBVarsFast at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run_sr' hrun
  obtain ⟨hwf', hg, hr⟩ := liftLBW_spec hok.wf he hf
  refine ⟨PStep.of_grows_sr' hok hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hr

theorem instantiate1Fast_run_sr' {fuel : Nat} {s s' : σ} {e v r : Handle} {E V : Expr} {d : Nat}
    (hok : StateOK s) (he : (IndCtx.store s).decodeE e = some E)
    (hv : (IndCtx.store s).decodeE v = some V)
    (hrun : instantiate1Fast fuel e v d s = .ok (r, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE r = some (E.instantiate1 V d) := by
  unfold instantiate1Fast at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run_sr' hrun
  obtain ⟨hwf', hg, hr⟩ := inst1W_spec hok.wf he hv hf
  refine ⟨PStep.of_grows_sr' hok hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hr

theorem openPisAtFvars_run_sr' : ∀ (n : Nat) {i : Nat} {h : Handle} {hP : Expr}
    {s₀ s' : σ} {r : Option (List Handle × Handle)},
    StateOK s₀ → (IndCtx.store s₀).decodeE h = some hP →
    Ind.openPisAtFvars n h i s₀ = .ok (r, s') →
    PStep s₀ s' ∧ denoteOpen (IndCtx.store s') r = some (ConLeche.openPisAtFvars n hP i)
  | 0, i, h, hP, s₀, s', r, hok, hh, hrun => by
    simp only [Ind.openPisAtFvars] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, by simp [denoteOpen, denoteEList, hh, ConLeche.openPisAtFvars]⟩
  | n + 1, i, h, hP, s₀, s', r, hok, hh, hrun => by
    simp only [Ind.openPisAtFvars] at hrun
    obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_decode_sr' hok hh k1
    cases hP
    case forallE domP bodyP =>
      simp only [exprTag, beq_self_eq_true, ↓reduceIte] at z1
      obtain ⟨v, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨rfl, hv⟩ := view_run_sr' k2
      obtain ⟨dom, body, hv', -, -, hd, hb⟩ := decodeE_forallE_inv hh
      rw [hv] at hv'
      obtain rfl := Option.some.inj hv'
      dsimp only at z2
      obtain ⟨fv, s3, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨p3, hfv⟩ := internFVarE_run_sr' hok hd k3
      obtain ⟨op, s4, k4, z4⟩ := AM.bind_ok z3
      obtain ⟨p4, hop⟩ := instantiate1Fast_run_sr' p3.ok (denote_ext_sr' hb p3.ext) hfv k4
      obtain ⟨o, s5, k5, z5⟩ := AM.bind_ok z4
      obtain ⟨p5, ho⟩ := openPisAtFvars_run_sr' n p4.ok hop k5
      have p35 := p3.trans (p4.trans p5)
      simp only [ConLeche.openPisAtFvars]
      cases o with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z5
        refine ⟨p35, ?_⟩
        have hn : ConLeche.openPisAtFvars n (bodyP.instantiate1 (.fvar i domP)) (i + 1)
            = none := (Option.some.inj ho).symm
        simp [denoteOpen, hn]
      | some q =>
        obtain ⟨fvs, e⟩ := q
        obtain ⟨xs, x, hx, h1, h2⟩ := denoteOpen_some_inv_sr' ho
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z5
        refine ⟨p35, ?_⟩
        rw [hx]
        exact denoteOpen_some_sr' (by
          simp only [denoteEList, denote_ext_sr' hfv (p4.ext.trans p5.ext), h1]) h2
    all_goals
      simp only [exprTag] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      exact ⟨PStep.refl hok, rfl⟩

/-! ### The knot's entry points, in run form -/

theorem infer_crun_sr' {env : Env} {fe : EnvV} (henv : EnvWF env)
    {s s' : σ} {d : Nat} {e r : Handle} {eP : Expr}
    (hok : CheckOK Pf env fe s) (he : (IndCtx.store s).decodeE e = some eP)
    (hw : Expr.WScoped d eP)
    (hrun : Ind.inferTypeCore .verified fe Ind.checkFuel d e s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ ∃ w, (IndCtx.store s').decodeE r = some w ∧ Expr.WScoped d w ∧
      FOk ((pureOps .verified).inferType env d eP) w := by
  obtain ⟨hk, hx, w, hw', hsw, hF⟩ := (hI (σ := σ)).infer henv hok.kok he hw hrun
  exact ⟨⟨⟨⟨(hI (σ := σ)).wf hk, (hI (σ := σ)).ctx hk⟩, hk, hok.ext⟩, hx⟩, w, hw', hsw, hF⟩

theorem ensureSort_crun_sr' {env : Env} {fe : EnvV} (henv : EnvWF env)
    {s s' : σ} {d : Nat} {e r : Handle} {eP : Expr}
    (hok : CheckOK Pf env fe s) (he : (IndCtx.store s).decodeE e = some eP)
    (hw : Expr.WScoped d eP)
    (hrun : Ind.ensureSortCore .verified fe Ind.checkFuel d e s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ ∃ u, (IndCtx.store s').decodeL r = some u ∧
      FOk ((pureOps .verified).ensureSort env d eP) u := by
  obtain ⟨hk, hx, u, hu, hF⟩ := (hI (σ := σ)).ensureSort henv hok.kok he hw hrun
  exact ⟨⟨⟨⟨(hI (σ := σ)).wf hk, (hI (σ := σ)).ctx hk⟩, hk, hok.ext⟩, hx⟩, u, hu, hF⟩

theorem defeq_crun_sr' {env : Env} {fe : EnvV} (henv : EnvWF env) {s₀ s' : σ} {d : Nat}
    {a b : Handle} {aP bP : Expr} {r : Bool} (hok : CheckOK Pf env fe s₀)
    (ha : (IndCtx.store s₀).decodeE a = some aP) (hb : (IndCtx.store s₀).decodeE b = some bP)
    (hwa : Expr.WScoped d aP) (hwb : Expr.WScoped d bP)
    (hrun : Ind.isDefEqCore .verified fe Ind.checkFuel d a b s₀ = .ok (r, s')) :
    CoreStep Pf env fe s₀ s' ∧ FOk ((pureOps .verified).isDefEq env d aP bP) r := by
  obtain ⟨hk, hx, hF⟩ := (hI (σ := σ)).defeq henv hok.kok ha hb hwa hwb hrun
  exact ⟨⟨⟨⟨(hI (σ := σ)).wf hk, (hI (σ := σ)).ctx hk⟩, hk, hok.ext⟩, hx⟩, hF⟩

/-! ### The environment lookups, both ways -/

theorem envOKV_decode_parts_sr' {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) :
    ∃ cs ts os, V.base.consts.toList.mapM st.decCI = some cs ∧
      V.base.tables.toList.mapM st.decPT = some ts ∧ V.ovl.mapM st.decCI = some os ∧
      env = ⟨os ++ cs.reverse, ts.reverse⟩ := by
  have hd := hV.decode
  unfold EnvV.decode EnvT.decode at hd
  cases h1 : V.base.consts.toList.mapM st.decCI <;> cases h2 : V.base.tables.toList.mapM st.decPT <;>
    cases h3 : V.ovl.mapM st.decCI <;> simp [h1, h2, h3, bind, pure] at hd
  exact ⟨_, _, _, rfl, rfl, rfl, hd.symm⟩

theorem findV_decCI_sr' {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) {h : Handle}
    {c : CInfoH} (hf : V.findV st h = some c) : ∃ C, st.decCI c = some C := by
  obtain ⟨cs, ts, os, hcs, -, hos, -⟩ := envOKV_decode_parts_sr' hV
  unfold EnvV.findV at hf
  split at hf
  · rename_i c' hc'
    simp only [Option.some.injEq] at hf
    subst hf
    exact Option.isSome_iff_exists.mp (EnvGrow.mapM_some_isSome hos (List.mem_of_find?_eq_some hc'))
  · unfold EnvT.findH at hf
    split at hf
    · exact Option.isSome_iff_exists.mp
        (EnvGrow.mapM_some_isSome hcs (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf)))
    · simp at hf

theorem findV_isSome_sr' {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) {n : Handle}
    {N : Name} (hn : st.decodeN n = some N) : (V.findV st n).isSome = (env.find? N).isSome := by
  have hf := hV.find n N hn
  cases hc : V.findV st n with
  | none => rw [hc] at hf; rw [← hf]; rfl
  | some c =>
    obtain ⟨C, hC⟩ := findV_decCI_sr' hV hc
    rw [hc, Option.bind_some, hC] at hf; rw [← hf]; rfl

theorem any_mapM_sr' {α β : Type} {f : α → Option β} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, f a = some b → p a = q b) :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l.any p = l'.any q
  | [], l', h => by simp at h; subst h; rfl
  | a :: l, l', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    simp only [List.any_cons, hpq a b hb, any_mapM_sr' hpq hbs]

theorem findTableV_isSome_sr' {st : Store} (hwf : st.WF) {V : EnvV} {env : Env}
    (hV : EnvOKV st V env) {T : Handle} {TN : Name} (hT : st.decodeN T = some TN) :
    (V.findTableV st T).isSome = (env.findTable? TN).isSome := by
  unfold EnvV.findTableV Env.findTable?
  rw [findV_isSome_sr' hV hT]
  by_cases hc : (env.find? TN).isSome = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    obtain ⟨cs, ts, os, -, hts, -, rfl⟩ := envOKV_decode_parts_sr' hV
    rw [List.isSome_find?, List.isSome_find?, List.any_reverse, List.any_reverse]
    refine any_mapM_sr' (fun a b hab => ?_) hts
    simp only [Store.decPT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hab
    obtain ⟨nm, h1, _, -, _, -, _, -, rfl⟩ := hab
    exact (beq_decodeN hwf h1 hT).symm
  · rw [ite_eq_right hc, ite_eq_right hc]; rfl

/-! ### Interning a name -/

theorem internName_run_sr' : ∀ (n : Name) {s s' : σ} {h : Handle}, StateOK s →
    (internName n : AM σ Handle) s = .ok (h, s') →
    PStep s s' ∧ Kept.Grows (IndCtx.store s) (IndCtx.store s') ∧
      (IndCtx.store s').decodeN h = some n
  | .anonymous, s, s', h, hok, hrun => by
    simp only [internName, internNNode] at hrun
    obtain ⟨q, g, hi⟩ := intern_grow_sr' hok (by trivial) hrun
    exact ⟨q, g, (mkNAnon_spec hok.wf hi).2.2⟩
  | .str pre x, s, s', h, hok, hrun => by
    simp only [internName, internNNode, internS] at hrun
    obtain ⟨p, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨q1, g1, hp⟩ := internName_run_sr' pre hok k1
    obtain ⟨sh, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨q2, g2, hi2⟩ := intern_grow_sr' q1.ok (by trivial) k2
    have hsh := (internS_spec q1.ok.wf hi2).2.2
    have hp2 := decodeN_ext g2.ext hp
    obtain ⟨q3, g3, hi3⟩ := intern_grow_sr' q2.ok (by simp [Store.KidsOK, hp2, hsh]) z2
    exact ⟨q1.trans (q2.trans q3), g1.trans (g2.trans g3), (mkNStr_spec q2.ok.wf hp2 hsh hi3).2.2⟩
  | .num pre k, s, s', h, hok, hrun => by
    simp only [internName, internNNode] at hrun
    obtain ⟨p, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨q1, g1, hp⟩ := internName_run_sr' pre hok k1
    obtain ⟨q2, g2, hi2⟩ := intern_grow_sr' q1.ok (by simp [Store.KidsOK, hp]) z1
    exact ⟨q1.trans q2, g1.trans g2, (mkNNum_spec q1.ok.wf hp hi2).2.2⟩

/-! ### `constsResolve`: the pure walk and the memoised walk -/

theorem constsResolveFFast_pstep_sr' {env : Env} {fe : EnvV}
    {s₀ s' : σ} {e : Handle} {eP : Expr} {r : Bool} (hok : ReadOK Pf env fe s₀)
    (he : Store.decodeE (IndCtx.store s₀) e = some eP)
    (hrun : Ind.constsResolveFFast fe e s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ r = resolves env eP := by
  obtain ⟨p, -, h⟩ := constsResolveFFast_run_si' hok.state hok.ienv he hrun
  exact ⟨p, h⟩

/-! ### `allLevelParamsDefined`: the memoised walk -/

def ALMemo_sr' (ks : List Name) (st : Store) (memo : Std.HashMap Handle Bool) : Prop :=
  ∀ (k : Handle) (b : Bool), memo[k]? = some b →
    ∃ x, st.decodeE k = some x ∧ b = x.allLevelParamsDefined ks

theorem ALMemo_sr'.empty {ks : List Name} {st : Store} : ALMemo_sr' ks st ∅ := by
  intro k b h; simp at h

theorem ALMemo_sr'.insert {ks : List Name} {st : Store} {memo : Std.HashMap Handle Bool} {h : Handle}
    {e : Expr} (hm : ALMemo_sr' ks st memo) (hd : st.decodeE h = some e) :
    ALMemo_sr' ks st (memo.insert h (e.allLevelParamsDefined ks)) := by
  intro k b hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hkh
    have : h = k := by simpa using hkh
    subst this
    exact ⟨e, hd, (Option.some.inj hk).symm⟩
  · exact hm k b hk

theorem allLevelParamsDefinedGo_run_sr' (ks : List Name) :
    ∀ (fuel : Nat) {memo : Std.HashMap Handle Bool} {h : Handle} {e : Expr} {b : Bool}
      {memo' : Std.HashMap Handle Bool} {s s' : σ},
      StateOK s → ALMemo_sr' ks (IndCtx.store s) memo → (IndCtx.store s).decodeE h = some e →
      allLevelParamsDefinedGoSh ks memo fuel h s = .ok ((b, memo'), s') →
      s' = s ∧ b = e.allLevelParamsDefined ks ∧ ALMemo_sr' ks (IndCtx.store s') memo'
  | 0, _, _, _, _, _, _, _, _, _, _, hrun => by
    simp only [allLevelParamsDefinedGoSh] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | fuel + 1, memo, h, e, b, memo', s, s', hok, hm, hd, hrun => by
    simp only [allLevelParamsDefinedGoSh] at hrun
    cases hr : memo[h]? with
    | some r =>
      rw [hr] at hrun
      obtain ⟨hq, rfl⟩ := AM.pure_ok hrun
      simp only [Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      obtain ⟨x, hx, hb⟩ := hm h b hr
      rw [hd] at hx; obtain rfl := Option.some.inj hx
      exact ⟨rfl, hb, hm⟩
    | none =>
    rw [hr] at hrun
    dsimp only at hrun
    obtain ⟨v, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨hs1, hv⟩ := view_run_sr' k1
    subst s1
    have hdv := decodeE_of_view hok.wf hv
    rw [hd] at hdv
    have close : ∀ {p : Bool × Std.HashMap Handle Bool} {s₂ : σ}, s₂ = s →
        p.1 = e.allLevelParamsDefined ks → ALMemo_sr' ks (IndCtx.store s) p.2 →
        ((pure (p.1, p.2.insert h p.1) : AM σ (Bool × Std.HashMap Handle Bool)) s₂ =
          .ok ((b, memo'), s')) →
        s' = s ∧ b = e.allLevelParamsDefined ks ∧ ALMemo_sr' ks (IndCtx.store s') memo' := by
      intro p s₂ hs₂ hp hm2 z
      subst hs₂
      obtain ⟨hq, rfl⟩ := AM.pure_ok z
      simp only [Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      refine ⟨rfl, hp, ?_⟩
      rw [hp]; exact hm2.insert hd
    have closeP : ∀ {p : Bool × Std.HashMap Handle Bool},
        p.1 = e.allLevelParamsDefined ks → ALMemo_sr' ks (IndCtx.store s) p.2 →
        ((pure p >>= fun p => (pure (p.1, p.2.insert h p.1) :
          AM σ (Bool × Std.HashMap Handle Bool))) s = .ok ((b, memo'), s')) →
        s' = s ∧ b = e.allLevelParamsDefined ks ∧ ALMemo_sr' ks (IndCtx.store s') memo' := by
      intro p hp hm2 z
      obtain ⟨p', s3, k3, z3⟩ := AM.bind_ok z
      obtain ⟨rfl, rfl⟩ := AM.pure_ok k3
      exact close rfl hp hm2 z3
    have closeR : ∀ {c : Handle} {x : Expr} {m : Std.HashMap Handle Bool},
        ALMemo_sr' ks (IndCtx.store s) m → (IndCtx.store s).decodeE c = some x →
        (∀ {p : Bool × Std.HashMap Handle Bool}, p.1 = x.allLevelParamsDefined ks →
          p.1 = e.allLevelParamsDefined ks) →
        ((allLevelParamsDefinedGoSh ks m fuel c >>= fun p => (pure (p.1, p.2.insert h p.1) :
          AM σ (Bool × Std.HashMap Handle Bool))) s = .ok ((b, memo'), s')) →
        s' = s ∧ b = e.allLevelParamsDefined ks ∧ ALMemo_sr' ks (IndCtx.store s') memo' := by
      intro c x m hm' hx hpx z
      obtain ⟨p', s3, k3, z3⟩ := AM.bind_ok z
      obtain ⟨b3, m3⟩ := p'
      obtain ⟨hs3, hb3, hm3⟩ := allLevelParamsDefinedGo_run_sr' ks fuel hok hm' hx k3
      subst hs3
      exact close rfl (hpx hb3) hm3 z3
    cases v with
    | bvar i =>
      dsimp only at z1 hdv
      cases hdv
      exact closeP rfl hm z1
    | natLit k =>
      dsimp only at z1 hdv
      cases hdv
      exact closeP rfl hm z1
    | strLit x =>
      dsimp only at z1
      obtain ⟨_, -, rfl⟩ := decodeE_bytesLit hv hd
      exact closeP rfl hm z1
    | sort u =>
      dsimp only at z1 hdv
      obtain ⟨l, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨hs2, hl⟩ := readLevelM_run_sr' k2
      subst s2
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hdv.symm
      rw [hl] at hx; obtain rfl := Option.some.inj hx
      exact closeP rfl hm z2
    | const n us =>
      dsimp only at z1 hdv
      obtain ⟨l, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨hs2, hl⟩ := readLevelsM_run_sr' k2
      subst s2
      obtain ⟨nm, ls, -, hls, rfl⟩ := opt2_eq_some.mp hdv.symm
      rw [hl] at hls; obtain rfl := Option.some.inj hls
      exact closeP rfl hm z2
    | fvar i ty =>
      dsimp only at z1 hdv
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hdv.symm
      exact closeR hm hx (fun hp => by simp only [Expr.allLevelParamsDefined]; exact hp) z1
    | proj sn i sub =>
      dsimp only at z1 hdv
      obtain ⟨nm, x, -, hx, rfl⟩ := opt2_eq_some.mp hdv.symm
      exact closeR hm hx (fun hp => by simp only [Expr.allLevelParamsDefined]; exact hp) z1
    | app f a =>
      dsimp only at z1 hdv
      obtain ⟨fP, aP, hf, ha, rfl⟩ := opt2_eq_some.mp hdv.symm
      obtain ⟨p1, s3, k3, z3⟩ := AM.bind_ok z1
      obtain ⟨b1, m1⟩ := p1
      obtain ⟨hs3, rfl, hm3⟩ := allLevelParamsDefinedGo_run_sr' ks fuel hok hm hf k3
      subst hs3
      dsimp only at z3
      cases hb1 : fP.allLevelParamsDefined ks
      · rw [hb1] at z3
        simp only [Bool.false_eq_true, ↓reduceIte] at z3
        exact closeP (by simp [Expr.allLevelParamsDefined, hb1]) hm3 z3
      · rw [hb1] at z3
        simp only [↓reduceIte] at z3
        exact closeR hm3 ha (fun hp => by simp [Expr.allLevelParamsDefined, hb1, hp]) z3
    | lam t bd =>
      dsimp only at z1 hdv
      obtain ⟨fP, aP, hf, ha, rfl⟩ := opt2_eq_some.mp hdv.symm
      obtain ⟨p1, s3, k3, z3⟩ := AM.bind_ok z1
      obtain ⟨b1, m1⟩ := p1
      obtain ⟨hs3, rfl, hm3⟩ := allLevelParamsDefinedGo_run_sr' ks fuel hok hm hf k3
      subst hs3
      dsimp only at z3
      cases hb1 : fP.allLevelParamsDefined ks
      · rw [hb1] at z3
        simp only [Bool.not_false, ↓reduceIte] at z3
        exact closeP (by simp [Expr.allLevelParamsDefined, hb1]) hm3 z3
      · rw [hb1] at z3
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at z3
        exact closeR hm3 ha (fun hp => by simp [Expr.allLevelParamsDefined, hb1, hp]) z3
    | forallE t bd =>
      dsimp only at z1 hdv
      obtain ⟨fP, aP, hf, ha, rfl⟩ := opt2_eq_some.mp hdv.symm
      obtain ⟨p1, s3, k3, z3⟩ := AM.bind_ok z1
      obtain ⟨b1, m1⟩ := p1
      obtain ⟨hs3, rfl, hm3⟩ := allLevelParamsDefinedGo_run_sr' ks fuel hok hm hf k3
      subst hs3
      dsimp only at z3
      cases hb1 : fP.allLevelParamsDefined ks
      · rw [hb1] at z3
        simp only [Bool.not_false, ↓reduceIte] at z3
        exact closeP (by simp [Expr.allLevelParamsDefined, hb1]) hm3 z3
      · rw [hb1] at z3
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at z3
        exact closeR hm3 ha (fun hp => by simp [Expr.allLevelParamsDefined, hb1, hp]) z3
    | letE t w bd =>
      dsimp only at z1 hdv
      obtain ⟨tP, wP, bP, ht, hw, hb, rfl⟩ := opt3_eq_some.mp hdv.symm
      obtain ⟨p1, s3, k3, z3⟩ := AM.bind_ok z1
      obtain ⟨b1, m1⟩ := p1
      obtain ⟨hs3, rfl, hm3⟩ := allLevelParamsDefinedGo_run_sr' ks fuel hok hm ht k3
      subst hs3
      dsimp only at z3
      cases hb1 : tP.allLevelParamsDefined ks
      · rw [hb1] at z3
        simp only [Bool.not_false, ↓reduceIte] at z3
        exact closeP (by simp [Expr.allLevelParamsDefined, hb1]) hm3 z3
      · rw [hb1] at z3
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at z3
        obtain ⟨p2, s4, k4, z4⟩ := AM.bind_ok z3
        obtain ⟨b2, m2⟩ := p2
        obtain ⟨hs4, rfl, hm4⟩ := allLevelParamsDefinedGo_run_sr' ks fuel hok hm3 hw k4
        subst hs4
        dsimp only at z4
        cases hb2 : wP.allLevelParamsDefined ks
        · rw [hb2] at z4
          simp only [Bool.not_false, ↓reduceIte] at z4
          exact closeP (by simp [Expr.allLevelParamsDefined, hb1, hb2]) hm4 z4
        · rw [hb2] at z4
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at z4
          exact closeR hm4 hb (fun hp => by simp [Expr.allLevelParamsDefined, hb1, hb2, hp]) z4

theorem mapM_readNameM_run_sr' : ∀ (lps : List Handle) {s s' : σ} {ks : List Name},
    (lps.mapM readNameM : AM σ (List Name)) s = .ok (ks, s') →
    s' = s ∧ denoteNList (IndCtx.store s) lps = some ks
  | [], s, s', ks, h => by
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    exact ⟨rfl, rfl⟩
  | l :: ls, s, s', ks, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨k, s1, k1, z1⟩ := AM.bind_ok h
    obtain ⟨hs1, hk⟩ := readNameM_run_sr' k1
    subst s1
    obtain ⟨ks', s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨hs2, hks⟩ := mapM_readNameM_run_sr' ls k2
    subst s2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    exact ⟨rfl, by simp [denoteNList, hk, hks]⟩

theorem allLevelParamsDefined_run_sr' {s s' : σ} {lps : List Handle} {ks : List Name}
    {e : Handle} {x : Expr} {r : Bool} (hok : StateOK s)
    (hlps : denoteNList (IndCtx.store s) lps = some ks)
    (hd : (IndCtx.store s).decodeE e = some x)
    (hrun : Ind.allLevelParamsDefined lps e s = .ok (r, s')) :
    s' = s ∧ r = x.allLevelParamsDefined ks := by
  simp only [Ind.allLevelParamsDefined] at hrun
  obtain ⟨ks', s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hks⟩ := mapM_readNameM_run_sr' lps k1
  subst s1
  rw [hlps] at hks; obtain rfl := Option.some.inj hks
  obtain ⟨p, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨bb, mm⟩ := p
  obtain ⟨hs2, rfl, -⟩ := allLevelParamsDefinedGo_run_sr' ks coreWalkFuel hok ALMemo_sr'.empty hd k2
  subst hs2
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
  exact ⟨rfl, rfl⟩

theorem exprTag_const_sr' {e : Expr} (h : (exprTag e == ETag.const) = true) :
    ∃ n us, e = .const n us := by
  cases e <;> first | exact ⟨_, _, rfl⟩ | (simp [exprTag] at h)

theorem exprTag_forallE_sr' {e : Expr} (h : (exprTag e == ETag.forallE) = true) :
    ∃ d b, e = .forallE d b := by
  cases e <;> first | exact ⟨_, _, rfl⟩ | (simp [exprTag] at h)

theorem largeElimFlagOk_state_sr' {p : Ind.BlockShape} {f0 : IndFlags} {s s' : σ} {b : Bool}
    (hrun : Ind.largeElimFlagOk p f0 s = .ok (b, s')) : s' = s := by
  unfold Ind.largeElimFlagOk at hrun
  split at hrun
  · split at hrun
    · exact (AM.pure_ok hrun).2
    · obtain ⟨l, s₁, h1, h2⟩ := AM.bind_ok hrun
      obtain ⟨hs₁, -⟩ := readLevelM_run_sr' h1
      subst s₁
      split at h2 <;> exact (AM.pure_ok h2).2
  · exact (AM.pure_ok hrun).2

end SRB

open SRB

namespace SR

/-! ## The list relations -/

theorem beq_of_denoteLList {st : Store} (hwf : Store.WF st) {as bs : List Handle}
    {xs ys : List Level} (ha : denoteLList st as = some xs)
    (hb : denoteLList st bs = some ys) : (as == bs) = (xs == ys) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl
    rw [ha] at hb
    exact Option.some.inj hb
  · rintro rfl
    exact denoteLList_inj_sr' hwf ha hb

theorem denoteRules_cons_inv {st : Store} {r : RecRuleH} {rs : List RecRuleH}
    {ys : List RecRule} (h : denoteRules st (r :: rs) = some ys) :
    ∃ y ys', ys = y :: ys' ∧ Store.decRule st r = some y ∧
      denoteRules st rs = some ys' := by
  simp only [denoteRules] at h
  cases h1 : Store.decRule st r with
  | none => rw [h1] at h; simp at h
  | some y =>
    cases h2 : denoteRules st rs with
    | none => rw [h1, h2] at h; simp at h
    | some ys' =>
      rw [h1, h2] at h
      exact ⟨y, ys', (Option.some.inj h).symm, rfl, rfl⟩

theorem denoteRules_nil_inv {st : Store} {ys : List RecRule}
    (h : denoteRules st [] = some ys) : ys = [] := by
  simp only [denoteRules, Option.some.injEq] at h; exact h.symm

theorem liftList_run (n : Nat) : ∀ (ps : List Handle) (psP : List Expr) (s₀ s' : σ)
    (r : List Handle), StateOK s₀ → denoteEList (IndCtx.store s₀) ps = some psP →
    ps.mapM (liftLooseBVarsFast coreWalkFuel n 0) s₀ = .ok (r, s') →
    PStep s₀ s' ∧ denoteEList (IndCtx.store s') r = some (psP.map (Expr.liftLooseBVars n 0)) := by
  intro ps
  induction ps with
  | nil =>
    intro psP s₀ s' r hok hd hrun
    simp only [denoteEList, Option.some.injEq] at hd
    subst hd
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons p ps ih =>
    intro psP s₀ s' r hok hd hrun
    simp only [denoteEList] at hd
    cases h1 : Store.decodeE (IndCtx.store s₀) p with
    | none => rw [h1] at hd; simp at hd
    | some x =>
    cases h2 : denoteEList (IndCtx.store s₀) ps with
    | none => rw [h1, h2] at hd; simp at hd
    | some xs =>
    rw [h1, h2] at hd
    obtain rfl := (Option.some.inj hd).symm
    simp only [List.mapM_cons] at hrun
    obtain ⟨y, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨q1, hy⟩ := liftLooseBVarsFast_run_sr' hok h1 k1
    obtain ⟨ys, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨q2, hys⟩ := ih xs s1 s2 ys q1.ok (denoteEList_ext_sr' q1.ext _ _ h2) k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨q1.trans q2, ?_⟩
    simp only [List.map_cons, denoteEList,
      denote_ext_sr' hy q2.ext, hys]

theorem bvarList_run (n : Nat) : ∀ (l : List Nat) (s₀ s' : σ) (r : List Handle),
    StateOK s₀ → l.mapM (fun i => internBVarE (n - 1 - i)) s₀ = .ok (r, s') →
    PStep s₀ s' ∧ denoteEList (IndCtx.store s') r = some (l.map fun i => Expr.bvar (n - 1 - i)) := by
  intro l
  induction l with
  | nil =>
    intro s₀ s' r hok hrun
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons i l ih =>
    intro s₀ s' r hok hrun
    simp only [List.mapM_cons] at hrun
    obtain ⟨y, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨q1, hy⟩ := internBVarE_run_sr' hok k1
    obtain ⟨ys, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨q2, hys⟩ := ih s1 s2 ys q1.ok k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨q1.trans q2, ?_⟩
    simp only [List.map_cons, denoteEList, denote_ext_sr' hy q2.ext, hys]

theorem denoteOpen_ext {st st' : Store} (hx : Store.Ext st st') (o : Option (List Handle × Handle))
    (v : Option (List Expr × Expr)) (h : denoteOpen st o = some v) :
    denoteOpen st' o = some v := by
  cases o with
  | none => exact h
  | some q =>
    obtain ⟨fvs, e⟩ := q
    obtain ⟨xs, x, rfl, h1, h2⟩ := denoteOpen_some_inv_sr' h
    exact denoteOpen_some_sr' (denoteEList_ext_sr' hx _ _ h1) (denote_ext_sr' h2 hx)

end SR

open SR

/-! ## The closedness test -/

theorem streamClosed_run {s₀ s' : σ} {a b : Handle} {x y : Expr} {r : Bool}
    (hok : StateOK s₀) (hx : Store.decodeE (IndCtx.store s₀) a = some x) (hy : Store.decodeE (IndCtx.store s₀) b = some y)
    (hrun : Ind.streamClosed a b s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ r = (x.looseBVarsBounded 0 && !x.hasFvar && !y.hasFvar) := by
  simp only [Ind.streamClosed] at hrun
  obtain ⟨b1, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, rfl⟩ := RC.looseBVarsBoundedFast_pstep hok hx k1
  split at z1
  · rename_i h1
    obtain ⟨b2, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, rfl⟩ := RC.hasFvarFast_pstep p1.ok (denote_ext_sr' hx p1.ext) k2
    split at z2
    · rename_i h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
      exact ⟨p1.trans p2, by simp [h1, h2]⟩
    · rename_i h2
      obtain ⟨b3, s3, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨p3, rfl⟩ := RC.hasFvarFast_pstep p2.ok (denote_ext_sr' hy (p1.ext.trans p2.ext)) k3
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
      refine ⟨(p1.trans p2).trans p3, ?_⟩
      simp only [Bool.not_eq_true] at h2
      simp [h1, h2]
  · rename_i h1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    simp only [Bool.not_eq_true] at h1
    exact ⟨p1, by simp [h1]⟩

section Knot

variable {env : Env}

/-! ## The stored type -/

theorem recDomsAt_spec (fe : EnvV) (henv : EnvWF env)
    (rec : ConLeche.Name) (sfvs gfvs : List Handle) (sfvsP gfvsP : List Expr)
    (hcs : ∀ (i : Nat) (x : Expr), sfvsP[i]? = some x → Expr.WScoped i x.fvarTypeD)
    (hcg : ∀ (i : Nat) (x : Expr), gfvsP[i]? = some x → Expr.WScoped i x.fvarTypeD) :
    ∀ (k j : Nat), CSpecF σ Pf env fe
      (fun st => denoteEList st sfvs = some sfvsP ∧
        denoteEList st gfvs = some gfvsP)
      (Ind.recDomsAt .verified fe sfvs gfvs j k) (fun _ _ _ => True)
      (ConLeche.recDomsAt (pureOps .verified) env rec sfvsP gfvsP j k) := by
  intro k
  induction k with
  | zero =>
    intro j s₀ s' r hok _ hrun
    simp only [Ind.recDomsAt] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨CoreStep.refl hok, (), trivial, ?_⟩
    simp only [ConLeche.recDomsAt]
    exact FOk.pure ()
  | succ k ih =>
    intro j s₀ s' r hok hpre hrun
    obtain ⟨hs, hg⟩ := hpre
    simp only [Ind.recDomsAt] at hrun
    cases h1 : sfvs[j]? with
    | none =>
      rw [h1] at hrun
      exact absurd hrun (fun hc => AM.fail_ok hc)
    | some sv =>
    cases h2 : gfvs[j]? with
    | none =>
      rw [h1, h2] at hrun
      exact absurd hrun (fun hc => AM.fail_ok hc)
    | some gv =>
    rw [h1, h2] at hrun
    dsimp only at hrun
    obtain ⟨a, ha, hda⟩ := (denoteEList_getElem?_sr' hs j).2 sv h1
    obtain ⟨b, hb, hdb⟩ := (denoteEList_getElem?_sr' hg j).2 gv h2
    obtain ⟨a', s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨hs1, ha'⟩ := fvarTypeD_run_sr' hok.state hda k1
    rw [hs1] at z1
    obtain ⟨b', s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨hs2, hb'⟩ := fvarTypeD_run_sr' hok.state hdb k2
    rw [hs2] at z2
    obtain ⟨v, s3, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨c3, hF3⟩ := defeq_crun_sr' henv hok ha' hb' (hcs j a ha)
      (hcg j b hb) k3
    obtain ⟨hv, z4⟩ := AM.dunless_ok AM.Never.fail_any z3
    obtain ⟨c4, _, -, hF4⟩ := ih (j + 1) s3 s' r c3.ok
      ⟨denoteEList_ext_sr' c3.ext _ _ hs, denoteEList_ext_sr' c3.ext _ _ hg⟩ z4
    refine ⟨c3.trans c4, (), trivial, ?_⟩
    simp only [ConLeche.recDomsAt, ha, hb]
    subst hv
    exact FOk.bind FOk.unwrapOr (FOk.bind FOk.unwrapOr (FOk.bind hF3
      (by simp only [↓reduceIte]; exact FOk.seq (FOk.pure ()) hF4)))

theorem recTyOpened_spec (fe : EnvV) (henv : EnvWF env)
    (rec : ConLeche.Name) (n : Nat) (sP gP : Expr) (hws : Expr.WScoped 0 sP)
    (hwg : Expr.WScoped 0 gP) (so go : Option (List Handle × Handle)) :
    CSpecF σ Pf env fe
      (fun st => denoteOpen st so = some (ConLeche.openPisAtFvars n sP 0) ∧
        denoteOpen st go = some (ConLeche.openPisAtFvars n gP 0))
      (Ind.recTyOpened .verified fe n so go) (fun _ _ _ => True)
      (ConLeche.recTyOpened (pureOps .verified) env rec n (ConLeche.openPisAtFvars n sP 0)
        (ConLeche.openPisAtFvars n gP 0)) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hso, hgo⟩ := hpre
  cases so with
  | none =>
    simp only [Ind.recTyOpened] at hrun
    exact absurd hrun (fun hc => AM.fail_ok hc)
  | some qs =>
  obtain ⟨sfvs, srest⟩ := qs
  cases go with
  | none =>
    simp only [Ind.recTyOpened] at hrun
    exact absurd hrun (fun hc => AM.fail_ok hc)
  | some qg =>
  obtain ⟨gfvs, grest⟩ := qg
  obtain ⟨sfvsP, srestP, hos, hsf, hsr⟩ := denoteOpen_some_inv_sr' hso
  obtain ⟨gfvsP, grestP, hog, hgf, hgr⟩ := denoteOpen_some_inv_sr' hgo
  have hcs : ∀ (i : Nat) (x : Expr), sfvsP[i]? = some x → Expr.WScoped i x.fvarTypeD :=
    fun i x hx => by simpa using ConLeche.Cached.openers_fvarTypeD_WScoped hos hws hx
  have hcg : ∀ (i : Nat) (x : Expr), gfvsP[i]? = some x → Expr.WScoped i x.fvarTypeD :=
    fun i x hx => by simpa using ConLeche.Cached.openers_fvarTypeD_WScoped hog hwg hx
  have hrs : Expr.WScoped n srestP := by
    simpa using (ConLeche.openPisAtFvars_WScoped n sP 0 hos hws).2
  have hrg : Expr.WScoped n grestP := by
    simpa using (ConLeche.openPisAtFvars_WScoped n gP 0 hog hwg).2
  simp only [Ind.recTyOpened] at hrun
  obtain ⟨_, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨c1, _, -, hF1⟩ := recDomsAt_spec fe henv rec sfvs gfvs sfvsP gfvsP hcs hcg n 0
    s₀ s1 _ hok ⟨hsf, hgf⟩ k1
  obtain ⟨v, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨c2, hF2⟩ := defeq_crun_sr' henv c1.ok (denote_ext_sr' hsr c1.ext)
    (denote_ext_sr' hgr c1.ext) hrs hrg k2
  obtain ⟨hv, z3⟩ := AM.dunless_ok (AM.Never.fail _) z2
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
  refine ⟨c1.trans c2, (), trivial, ?_⟩
  rw [hos, hog]
  simp only [ConLeche.recTyOpened]
  subst hv
  exact FOk.bind hF1 (FOk.bind hF2 (by simp only [↓reduceIte]; exact FOk.pure ()))

theorem recTyCheck_spec (fe : EnvV) (henv : EnvWF env)
    (rec : ConLeche.Name) (lps : List Handle) (lpsP : List ConLeche.Name) (n : Nat) (s g : Handle)
    (sP gP : Expr) :
    CSpecF σ Pf env fe
      (fun st => denoteNList st lps = some lpsP ∧ Store.decodeE st s = some sP ∧
        Store.decodeE st g = some gP)
      (Ind.recTyCheck .verified fe lps n s g) (fun _ _ _ => True)
      (ConLeche.recTyCheck (pureOps .verified) (mkFEnv env) rec lpsP n sP gP) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hlps, hs, hg⟩ := hpre
  simp only [Ind.recTyCheck] at hrun
  obtain ⟨b1, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, rfl⟩ := streamClosed_run hok.state hs hg k1
  obtain ⟨hcl, z2⟩ := AM.dunless_ok AM.Never.fail_any z1
  have hfs : sP.hasFvar = false := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcl; exact hcl.1.2
  have hfg : gP.hasFvar = false := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcl; exact hcl.2
  have hws : Expr.WScoped 0 sP := ConLeche.Expr.WScoped.of_not_hasFvar hfs
  have hwg : Expr.WScoped 0 gP := ConLeche.Expr.WScoped.of_not_hasFvar hfg
  obtain ⟨b2, s2, k2, z3⟩ := AM.bind_ok z2
  obtain ⟨h2st, rfl⟩ := allLevelParamsDefined_run_sr' p1.ok
    (denoteNList_ext_sr' p1.ext _ _ hlps) (denote_ext_sr' hs p1.ext) k2
  obtain ⟨hlp, z4⟩ := AM.dunless_ok AM.Never.fail_any z3
  have p2 : PStep s1 s2 := by rw [h2st]; exact PStep.refl p1.ok
  have c2 := (p1.trans p2).toCore hok
  obtain ⟨b3, s3, k3, z5⟩ := AM.bind_ok z4
  obtain ⟨p3, rfl⟩ := constsResolveFFast_pstep_sr' c2.ok.toR (denote_ext_sr' hs c2.ext) k3
  obtain ⟨hcr, z6⟩ := AM.dunless_ok (AM.Never.bind fun _ => AM.Never.fail_any) z5
  have hcr := constsResolve_of_resolves hcr
  have c3 := c2.trans (p3.toCore c2.ok)
  obtain ⟨st, s4, k4, z7⟩ := AM.bind_ok z6
  obtain ⟨c4, stP, hstP, hwst, hF4⟩ := infer_crun_sr' henv c3.ok (denote_ext_sr' hs c3.ext) hws k4
  obtain ⟨u, s5, k5, z8⟩ := AM.bind_ok z7
  obtain ⟨c5, uP, -, hF5⟩ := ensureSort_crun_sr' henv c4.ok hstP hwst k5
  have c15 := (c3.trans c4).trans c5
  obtain ⟨so, s6, k6, z9⟩ := AM.bind_ok z8
  obtain ⟨p6, hso⟩ := openPisAtFvarsF_run_pos' c5.ok.state (denote_ext_sr' hs c15.ext) k6
  obtain ⟨go, s7, k7, z10⟩ := AM.bind_ok z9
  obtain ⟨p7, hgo⟩ := openPisAtFvarsF_run_pos' p6.ok (denote_ext_sr' hg (c15.ext.trans p6.ext)) k7
  have c7 := (p6.trans p7).toCore c5.ok
  obtain ⟨c8, _, -, hF8⟩ := recTyOpened_spec fe henv rec n sP gP hws hwg so go s7 s' r c7.ok
    ⟨denoteOpen_ext p7.ext _ _ hso, hgo⟩ z10
  refine ⟨(c15.trans c7).trans c8, (), trivial, ?_⟩
  simp only [ConLeche.recTyCheck, hcl, hlp, constsResolveF_eq, hcr,
    mkFEnv_env, ↓reduceIte]
  exact FOk.seq (FOk.pure ()) (FOk.seq (FOk.pure ()) (FOk.seq (FOk.pure ())
    (FOk.bind hF4 (FOk.bind hF5 hF8))))

theorem ruleAgree_spec (fe : EnvV) (henv : EnvWF env)
    (rec ctor : ConLeche.Name) (lps : List Handle) (lpsP : List ConLeche.Name) (s g : Handle)
    (sP gP : Expr) :
    CSpecF σ Pf env fe
      (fun st => denoteNList st lps = some lpsP ∧ Store.decodeE st s = some sP ∧
        Store.decodeE st g = some gP)
      (Ind.ruleAgree .verified fe lps s g) (fun _ _ _ => resolves env sP = true)
      (ConLeche.ruleAgree (pureOps .verified) (mkFEnv env) rec ctor lpsP sP gP) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hlps, hs, hg⟩ := hpre
  simp only [Ind.ruleAgree] at hrun
  obtain ⟨b1, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, rfl⟩ := streamClosed_run hok.state hs hg k1
  obtain ⟨hcl, z2⟩ := AM.dunless_ok AM.Never.fail_any z1
  have hfs : sP.hasFvar = false := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcl; exact hcl.1.2
  have hfg : gP.hasFvar = false := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcl; exact hcl.2
  have hws : Expr.WScoped 0 sP := ConLeche.Expr.WScoped.of_not_hasFvar hfs
  have hwg : Expr.WScoped 0 gP := ConLeche.Expr.WScoped.of_not_hasFvar hfg
  obtain ⟨b2, s2, k2, z3⟩ := AM.bind_ok z2
  obtain ⟨h2st, rfl⟩ := allLevelParamsDefined_run_sr' p1.ok
    (denoteNList_ext_sr' p1.ext _ _ hlps) (denote_ext_sr' hs p1.ext) k2
  obtain ⟨hlp, z4⟩ := AM.dunless_ok AM.Never.fail_any z3
  have p2 : PStep s1 s2 := by rw [h2st]; exact PStep.refl p1.ok
  have c2 := (p1.trans p2).toCore hok
  obtain ⟨b3, s3, k3, z5⟩ := AM.bind_ok z4
  obtain ⟨p3, rfl⟩ := constsResolveFFast_pstep_sr' c2.ok.toR (denote_ext_sr' hs c2.ext) k3
  obtain ⟨hcr, z6⟩ := AM.dunless_ok (AM.Never.bind fun _ => AM.Never.fail_any) z5
  have hres := hcr
  have hcr := constsResolve_of_resolves hcr
  have c3 := c2.trans (p3.toCore c2.ok)
  obtain ⟨ts, s4, k4, z7⟩ := AM.bind_ok z6
  obtain ⟨c4, tsP, htsP, hwts, hF4⟩ := infer_crun_sr' henv c3.ok (denote_ext_sr' hs c3.ext) hws k4
  have c14 := c3.trans c4
  obtain ⟨tg, s5, k5, z8⟩ := AM.bind_ok z7
  obtain ⟨c5, tgP, htgP, hwtg, hF5⟩ := infer_crun_sr' henv c4.ok (denote_ext_sr' hg c14.ext) hwg k5
  have c15 := c14.trans c5
  obtain ⟨v1, s6, k6, z9⟩ := AM.bind_ok z8
  obtain ⟨c6, hF6⟩ := defeq_crun_sr' henv c5.ok (denote_ext_sr' htsP c5.ext) htgP
    hwts hwtg k6
  obtain ⟨hv1, z10⟩ := AM.dunless_ok AM.Never.fail_any z9
  have c16 := c15.trans c6
  obtain ⟨v2, s7, k7, z11⟩ := AM.bind_ok z10
  obtain ⟨c7, hF7⟩ := defeq_crun_sr' henv c6.ok (denote_ext_sr' hs c16.ext)
    (denote_ext_sr' hg c16.ext) hws hwg k7
  obtain ⟨hv2, z12⟩ := AM.dunless_ok (AM.Never.fail _) z11
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z12
  refine ⟨c16.trans c7, (), hres, ?_⟩
  simp only [ConLeche.ruleAgree, hcl, hlp, constsResolveF_eq, hcr,
    mkFEnv_env, ↓reduceIte]
  subst hv1 hv2
  exact FOk.seq (FOk.pure ()) (FOk.seq (FOk.pure ()) (FOk.seq (FOk.pure ())
    (FOk.bind hF4 (FOk.bind hF5 (FOk.bind hF6 (by
      simp only [↓reduceIte]
      exact FOk.seq (FOk.pure ()) (FOk.bind hF7 (by
        simp only [↓reduceIte]; exact FOk.pure ()))))))))

end Knot

/-! ## The stored major's container -/

theorem streamNestedDom_run {s₀ s' : σ} {dom : Handle} {domP : Expr} {n : Nat}
    {lvls : List Handle} {lvlsP : List Level} {pins : List Handle} {pinsP : List Expr} {r : Bool}
    (hok : StateOK s₀) (hd : Store.decodeE (IndCtx.store s₀) dom = some domP)
    (hl : denoteLList (IndCtx.store s₀) lvls = some lvlsP)
    (hp : denoteEList (IndCtx.store s₀) pins = some pinsP)
    (hrun : Ind.streamNestedDom dom n lvls pins s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ r = ((match domP.getAppFn with
        | .const _ us => us == lvlsP
        | _ => false) &&
      domP.getAppArgs == pinsP.map (Expr.liftLooseBVars n 0) ++
        (List.range n).map (fun i => Expr.bvar (n - 1 - i))) := by
  simp only [Ind.streamNestedDom] at hrun
  obtain ⟨hh, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hhd⟩ := getAppFn_run_sr' _ hok hd k1
  subst s1
  obtain ⟨t, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨hs2, rfl⟩ := tagOf_decode_sr' hok hhd k2
  subst s2
  by_cases htc : (exprTag domP.getAppFn == ETag.const) = true
  · rw [ite_eq_left htc] at z2
    obtain ⟨nm, ls, hgl⟩ := exprTag_const_sr' htc
    rw [hgl] at hhd
    obtain ⟨cn, us, hv, -, -, -, hls⟩ := decodeE_const_inv hhd
    obtain ⟨o, s3, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨hs3, ho⟩ := viewConst_run_sr' k3
    subst s3
    rw [ho cn us hv] at z3
    dsimp only at z3
    obtain ⟨usv, s4, k4, z4⟩ := AM.bind_ok z3
    obtain ⟨hs4, hvl⟩ := viewLs_run_sr' k4
    subst s4
    have hll := denoteLs_of_view_sr' hvl hls
    rw [hgl]
    dsimp only
    rw [beq_of_denoteLList hok.wf hll hl] at z4
    by_cases hq : (ls == lvlsP) = true
    · rw [ite_eq_left hq] at z4
      obtain ⟨args, s5, k5, z5⟩ := AM.bind_ok z4
      obtain ⟨hs5, hargs⟩ := getAppArgs_run_sr' _ hok hd k5
      subst s5
      obtain ⟨ps, s6, k6, z6⟩ := AM.bind_ok z5
      obtain ⟨p6, hps⟩ := liftList_run n pins pinsP _ s6 ps hok hp k6
      obtain ⟨bs, s7, k7, z7⟩ := AM.bind_ok z6
      obtain ⟨p7, hbs⟩ := bvarList_run n (List.range n) s6 s7 bs p6.ok k7
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z7
      refine ⟨p6.trans p7, ?_⟩
      have happ := denoteEList_append_sr' (denoteEList_ext_sr' p7.ext _ _ hps) hbs
      rw [beq_of_denoteEList_sr' p7.ok.wf (denoteEList_ext_sr' (p6.ext.trans p7.ext) _ _ hargs)
        happ, hq, Bool.true_and]
    · rw [ite_eq_right hq] at z4
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z4
      simp only [Bool.not_eq_true] at hq
      exact ⟨PStep.refl hok, by rw [hq, Bool.false_and]⟩
  · rw [ite_eq_right htc] at z2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨PStep.refl hok, ?_⟩
    cases hgl : domP.getAppFn with
    | const n us => rw [hgl] at htc; exact absurd rfl htc
    | _ => rfl

theorem streamNestedOk_run {s₀ s' : σ} {ty : Handle} {tyP : Expr} {mI rP : Nat}
    {fire : RecRuleFireH} {fireP : RecRuleFire} {r : Bool} (hok : StateOK s₀)
    (hty : Store.decodeE (IndCtx.store s₀) ty = some tyP) (hf : Store.decFire (IndCtx.store s₀) fire = some fireP)
    (hrun : Ind.streamNestedOk ty mI rP fire s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ r = ConLeche.streamNestedOk tyP mI rP fireP := by
  cases fire with
  | plain =>
    simp only [Store.decFire, Option.some.injEq] at hf
    subst hf
    simp only [Ind.streamNestedOk] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | levels lvls =>
    simp only [Store.decFire, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hf
    obtain ⟨ls, -, rfl⟩ := hf
    simp only [Ind.streamNestedOk] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | nested lvls pins =>
    simp only [Store.decFire, Store.decLs, Store.decEs, ← denoteLList_eq_mapM,
      ← denoteEList_eq_mapM, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hf
    obtain ⟨ls, hls, ps, hps, rfl⟩ := hf
    simp only [Ind.streamNestedOk] at hrun
    obtain ⟨o, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨hs1, ho⟩ := stripPis_pstep_sr' _ hok hty k1
    subst s1
    simp only [ConLeche.streamNestedOk]
    cases o with
    | none =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      refine ⟨PStep.refl hok, ?_⟩
      rw [stripPis_none_sr' ho]
    | some q =>
      obtain ⟨pre, rest⟩ := q
      obtain ⟨preP, restP, hsl, -, hrest⟩ := denoteOpen_some_inv_sr' ho
      rw [hsl]
      dsimp only at z1 ⊢
      obtain ⟨t, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨hs2, rfl⟩ := tagOf_decode_sr' hok hrest k2
      subst s2
      by_cases htg : (exprTag restP == ETag.forallE) = true
      · rw [ite_eq_left htg] at z2
        obtain ⟨d, b, rfl⟩ := exprTag_forallE_sr' htg
        obtain ⟨ty', b', hv, -, -, hdd, -⟩ := decodeE_forallE_inv hrest
        obtain ⟨o2, s3, k3, z3⟩ := AM.bind_ok z2
        obtain ⟨hs3, ho2, -⟩ := viewBind_run_sr' k3
        subst s3
        rw [ho2 _ _ hv] at z3
        dsimp only at z3 ⊢
        exact streamNestedDom_run hok hdd hls hps z3
      · rw [ite_eq_right htg] at z2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
        refine ⟨PStep.refl hok, ?_⟩
        cases restP with
        | forallE d b => exact absurd rfl htg
        | _ => rfl

theorem generatedFire_run {s₀ s' : σ} {M : Ind.TargetMajor} {MP : ConLeche.TargetMajor}
    {rP : Nat} {r : RecRuleFireH} (hok : StateOK s₀) (hM : dMajor (IndCtx.store s₀) M = some MP)
    (hrun : Ind.generatedFire M rP s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ Store.decFire (IndCtx.store s') r = some (ConLeche.generatedFire MP rP) := by
  obtain ⟨-, -, -, -, -, -, hmem, -, -⟩ := dMajor_inv hM
  simp only [Ind.generatedFire] at hrun
  simp only [ConLeche.generatedFire, ← hmem]
  cases hm : M.member with
  | none =>
    rw [hm] at hrun
    exact auxRuleFire_run M MP rP s₀ s' r hok hM hrun
  | some k =>
    rw [hm] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩

/-! ## The stored rules -/

theorem streamRulesShape_run (rec : ConLeche.Name) :
    ∀ (rs : List RecRuleH) (rsP : List RecRule) (cs : List (CValH × Nat))
      (csP : List (ConstantVal × Nat)) (s₀ s' : σ) (r : Unit), StateOK s₀ →
      denoteRules (IndCtx.store s₀) rs = some rsP → dCtors (IndCtx.store s₀) cs = some csP →
      Ind.streamRulesShape rs cs s₀ = .ok (r, s') →
      s' = s₀ ∧ FOk (ConLeche.streamRulesShape (m := CheckM) rec rsP csP) () := by
  intro rs
  induction rs with
  | nil =>
    intro rsP cs csP s₀ s' r hok hr hc hrun
    obtain rfl := denoteRules_nil_inv hr
    cases cs with
    | nil =>
      obtain rfl := mapM_option_nil_inv_sr' hc
      simp only [Ind.streamRulesShape] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      refine ⟨rfl, ?_⟩
      simp only [ConLeche.streamRulesShape]
      exact FOk.pure ()
    | cons _ _ =>
      simp only [Ind.streamRulesShape] at hrun
      exact absurd hrun (fun hc => AM.fail_ok hc)
  | cons x rs ih =>
    intro rsP cs csP s₀ s' r hok hr hc hrun
    cases cs with
    | nil =>
      simp only [Ind.streamRulesShape] at hrun
      exact absurd hrun (fun hc => AM.fail_ok hc)
    | cons c cs =>
      obtain ⟨y, ys, rfl, hy, hys⟩ := denoteRules_cons_inv hr
      obtain ⟨cP, csP', rfl, hcP, hcs⟩ := mapM_option_cons_inv_sr' hc
      simp only [Ind.streamRulesShape] at hrun
      obtain ⟨hyc, -, -, hnf⟩ := denoteRule_inv_sr' hy
      simp only [dCtor, Option.map_eq_some_iff] at hcP
      obtain ⟨cvP, hcv, rfl⟩ := hcP
      have hn := beq_handle_eq_sr' hok.wf hyc (denoteCV_name_sr' hcv)
      obtain ⟨hg, z1⟩ := AM.dunless_ok AM.Never.fail_any hrun
      obtain ⟨rfl, hF⟩ := ih ys cs csP' s₀ s' r hok hys hcs z1
      refine ⟨rfl, ?_⟩
      simp only [ConLeche.streamRulesShape]
      rw [hn, hnf] at hg
      rw [ite_eq_left hg]
      exact FOk.seq (FOk.pure ()) hF

theorem ruleBinds_run {rec : ConLeche.Name} {rP : Nat} {r : RecRuleH} {rl : RecRule}
    {s₀ s' : σ} {u : Unit} (hok : StateOK s₀)
    (hr : Store.decRule (IndCtx.store s₀) r = some rl)
    (hrun : Ind.ruleBinds rP r s₀ = .ok (u, s')) :
    s' = s₀ ∧ FOk (ConLeche.ruleBinds (m := CheckM) rec rP rl) () := by
  obtain ⟨-, -, hrhs, hnf⟩ := denoteRule_inv_sr' hr
  simp only [Ind.ruleBinds] at hrun
  obtain ⟨o, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hbp⟩ := stripLams_pstep_sr' _ hok hrhs k1
  cases o with
  | none => exact absurd z1 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨-, rfl⟩ := AM.pure_ok z1
    have hsome : (rl.rhs.stripLams (rP + rl.nfields)).isSome = true := by
      rw [← hnf]
      obtain ⟨bs, e⟩ := p
      obtain ⟨xs, x, hx, -, -⟩ := denoteOpen_some_inv_sr' hbp
      rw [hx]; rfl
    refine ⟨rfl, ?_⟩
    simp only [ConLeche.ruleBinds, hsome]
    exact FOk.pure ()

section Knot

variable {env : Env}

theorem streamRulesCheck_spec (fe : EnvV) (henv : EnvWF env)
    (rec : ConLeche.Name) (lps : List Handle) (lpsP : List ConLeche.Name) (rP : Nat) :
    ∀ (rs : List RecRuleH) (rsP : List RecRule) (gs : List Handle) (gsP : List Expr),
      (∀ x ∈ gsP, resolves env x = true) →
      CSpecF σ Pf env fe
        (fun st => denoteNList st lps = some lpsP ∧
          denoteRules st rs = some rsP ∧ denoteEList st gs = some gsP)
        (Ind.streamRulesCheck .verified fe lps rP rs gs)
        (fun _ _ _ => ∀ r ∈ rsP, resolves env r.rhs = true)
        (ConLeche.streamRulesCheck (pureOps .verified) (mkFEnv env) rec lpsP rP rsP gsP) := by
  intro rs
  induction rs with
  | nil =>
    intro rsP gs gsP hG s₀ s' r hok hpre hrun
    obtain ⟨-, hr, hg⟩ := hpre
    obtain rfl := denoteRules_nil_inv hr
    cases gs with
    | nil =>
      simp only [denoteEList, Option.some.injEq] at hg
      subst hg
      simp only [Ind.streamRulesCheck] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      refine ⟨CoreStep.refl hok, (), (fun _ h => nomatch h), ?_⟩
      simp only [ConLeche.streamRulesCheck]
      exact FOk.pure ()
    | cons _ _ =>
      simp only [Ind.streamRulesCheck] at hrun
      exact absurd hrun (fun hc => AM.fail_ok hc)
  | cons x rs ih =>
    intro rsP gs gsP hG s₀ s' r hok hpre hrun
    obtain ⟨hlps, hr, hg⟩ := hpre
    cases gs with
    | nil =>
      simp only [Ind.streamRulesCheck] at hrun
      exact absurd hrun (fun hc => AM.fail_ok hc)
    | cons g gs =>
      obtain ⟨y, ys, rfl, hy, hys⟩ := denoteRules_cons_inv hr
      simp only [denoteEList] at hg
      cases h1 : Store.decodeE (IndCtx.store s₀) g with
      | none => rw [h1] at hg; simp at hg
      | some gP =>
      cases h2 : denoteEList (IndCtx.store s₀) gs with
      | none => rw [h1, h2] at hg; simp at hg
      | some gsP' =>
      rw [h1, h2] at hg
      obtain rfl := (Option.some.inj hg).symm
      obtain ⟨hyc, -, hyr, -⟩ := denoteRule_inv_sr' hy
      simp only [Ind.streamRulesCheck] at hrun
      simp only [ConLeche.streamRulesCheck]
      obtain ⟨_, s0, k0, z0⟩ := AM.bind_ok hrun
      obtain ⟨hs0, hF0⟩ := ruleBinds_run (rec := rec) hok.state hy k0
      rw [hs0] at z0
      clear hrun
      have hrun := z0
      rw [beq_of_denoteE_sr' hok.state.wf hyr h1] at hrun
      by_cases hq : (y.rhs == gP) = true
      · rw [ite_eq_left hq] at hrun
        obtain ⟨c1, _, hrest, hF⟩ := ih ys gs gsP' (fun x hx => hG x (List.mem_cons_of_mem _ hx)) s₀ s' r hok ⟨hlps, hys, h2⟩ hrun
        refine ⟨c1, (), fun r hr => ?_, ?_⟩
        · rcases List.mem_cons.mp hr with rfl | hr
          · rw [eq_of_beq hq]; exact hG gP List.mem_cons_self
          · exact hrest r hr
        rw [ite_eq_left hq]
        exact FOk.seq hF0 (FOk.seq (FOk.pure ()) hF)
      · rw [ite_eq_right hq] at hrun
        obtain ⟨_, s1, k1, z1⟩ := AM.bind_ok hrun
        obtain ⟨c1, _, hres1, hF1⟩ := ruleAgree_spec fe henv rec y.ctor lps lpsP _ _ _ _ s₀ s1 _
          hok ⟨hlps, hyr, h1⟩ k1
        obtain ⟨c2, _, hrest, hF2⟩ := ih ys gs gsP' (fun x hx => hG x (List.mem_cons_of_mem _ hx)) s1 s' r c1.ok
          ⟨denoteNList_ext_sr' c1.ext _ _ hlps, denoteRules_ext_sr' c1.ext _ _ hys,
            denoteEList_ext_sr' c1.ext _ _ h2⟩ z1
        refine ⟨c1.trans c2, (), fun r hr => ?_, ?_⟩
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact hres1
          · exact hrest r hr
        rw [ite_eq_right hq]
        exact FOk.seq hF0 (FOk.seq hF1 hF2)

theorem streamRecCompare_spec (fe : EnvV) (henv : EnvWF env)
    (rc : Ind.RecShape) (rcP : ConLeche.RecShape)
    (g : CValH × Ind.TargetMajor × List Handle)
    (gP : ConstantVal × ConLeche.TargetMajor × List Expr) (hG : ∀ x ∈ gP.2.2, resolves env x = true) :
    CSpecF σ Pf env fe (fun st => dRec st rc = some rcP ∧ dRecOut st g = some gP)
      (Ind.streamRecCompare .verified fe rc g) (fun _ _ _ => ∀ r ∈ rcP.rules, resolves env r.rhs = true)
      (ConLeche.streamRecCompare (pureOps .verified) (mkFEnv env) rcP gP) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hrc, hg⟩ := hpre
  obtain ⟨hcv, hrP, hmI, -, hrules, -⟩ := dRec_inv hrc
  obtain ⟨hcvG, hM, hrh⟩ := RC.dRecOut_inv hg
  simp only [Ind.streamRecCompare] at hrun
  simp only [ConLeche.streamRecCompare, ← hrP]
  obtain ⟨hnmG, hlpsG, htyG⟩ := denoteCV_inv_sr' hcvG
  have hty := denoteCV_type_sr' hcv
  rw [beq_of_denoteE_sr' hok.state.wf hty htyG] at hrun
  by_cases hq : (rcP.cvR.type == gP.1.type) = true
  · rw [ite_eq_left hq] at hrun
    obtain ⟨c1, _, hrr, hF⟩ := streamRulesCheck_spec fe henv gP.1.name _ _ rc.rP _ _ _ _ hG s₀ s' r hok
      ⟨hlpsG, hrules, hrh⟩ hrun
    refine ⟨c1, (), hrr, ?_⟩
    rw [ite_eq_left hq]
    exact FOk.seq (FOk.pure ()) hF
  · rw [ite_eq_right hq] at hrun
    obtain ⟨_, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨c1, _, -, hF1⟩ := recTyCheck_spec fe henv gP.1.name _ _ (rc.mI + 1) _ _ _ _ s₀ s1 _
      hok ⟨hlpsG, hty, htyG⟩ k1
    obtain ⟨c2, _, hrr, hF2⟩ := streamRulesCheck_spec fe henv gP.1.name _ _ rc.rP _ _ _ _ hG s1 s' r c1.ok
      ⟨denoteNList_ext_sr' c1.ext _ _ hlpsG, denoteRules_ext_sr' c1.ext _ _ hrules,
        denoteEList_ext_sr' c1.ext _ _ hrh⟩ z1
    refine ⟨c1.trans c2, (), hrr, ?_⟩
    rw [ite_eq_right hq, ← hmI]
    exact FOk.seq hF1 hF2

theorem streamRecCheck_spec (fe : EnvV) (henv : EnvWF env)
    (rc : Ind.RecShape) (rcP : ConLeche.RecShape)
    (g : CValH × Ind.TargetMajor × List Handle)
    (gP : ConstantVal × ConLeche.TargetMajor × List Expr) (hG : ∀ x ∈ gP.2.2, resolves env x = true) :
    CSpecF σ Pf env fe (fun st => dRec st rc = some rcP ∧ dRecOut st g = some gP)
      (Ind.streamRecCheck .verified fe rc g) (fun _ _ _ => ∀ r ∈ rcP.rules, resolves env r.rhs = true)
      (ConLeche.streamRecCheck (pureOps .verified) (mkFEnv env) rcP gP) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hrc, hg⟩ := hpre
  obtain ⟨hcv, hrP, hmI, -, hrules, -⟩ := dRec_inv hrc
  obtain ⟨hcvG, hM, hrh⟩ := RC.dRecOut_inv hg
  obtain ⟨-, -, -, -, -, hcs, -⟩ := dMajor_inv hM
  simp only [Ind.streamRecCheck] at hrun
  obtain ⟨_, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hF1⟩ := streamRulesShape_run rcP.cvR.name rc.rules rcP.rules g.2.1.ctors
    gP.2.1.ctors s₀ s1 _ hok.state hrules hcs k1
  rw [hs1] at z1
  obtain ⟨fire, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨p2, hfire⟩ := generatedFire_run hok.state hM k2
  obtain ⟨b3, s3, k3, z3⟩ := AM.bind_ok z2
  obtain ⟨p3, rfl⟩ := streamNestedOk_run p2.ok (denote_ext_sr' (denoteCV_type_sr' hcv) p2.ext) hfire k3
  obtain ⟨hn, z4⟩ := AM.dunless_ok AM.Never.fail_any z3
  have c3 := (p2.trans p3).toCore hok
  obtain ⟨c4, _, hrr, hF4⟩ := streamRecCompare_spec fe henv rc rcP g gP hG s3 s' r c3.ok
    ⟨dRec_ext c3.ext _ _ hrc, dRecOut_ext c3.ext _ _ hg⟩ z4
  refine ⟨c3.trans c4, (), hrr, ?_⟩
  simp only [ConLeche.streamRecCheck]
  rw [← hmI, ← hrP]
  rw [ite_eq_left hn]
  exact FOk.seq hF1 (FOk.seq (FOk.pure ()) hF4)

theorem streamRecsCheck_spec (fe : EnvV) (henv : EnvWF env) :
    ∀ (recs : List Ind.RecShape) (recsP : List ConLeche.RecShape)
      (out : List (CValH × Ind.TargetMajor × List Handle))
      (outP : List (ConstantVal × ConLeche.TargetMajor × List Expr)),
      (∀ t ∈ outP, ∀ x ∈ t.2.2, resolves env x = true) →
      CSpecF σ Pf env fe
        (fun st => recs.mapM (dRec st) = some recsP ∧ out.mapM (dRecOut st) = some outP)
        (Ind.streamRecsCheck .verified fe recs out)
        (fun _ _ _ => ∀ rc ∈ recsP, ∀ r ∈ rc.rules, resolves env r.rhs = true)
        (ConLeche.streamRecsCheck (pureOps .verified) (mkFEnv env) recsP outP) := by
  intro recs
  induction recs with
  | nil =>
    intro recsP out outP hG s₀ s' r hok hpre hrun
    obtain ⟨hr, ho⟩ := hpre
    obtain rfl := mapM_option_nil_inv_sr' hr
    cases out with
    | nil =>
      obtain rfl := mapM_option_nil_inv_sr' ho
      simp only [Ind.streamRecsCheck] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      refine ⟨CoreStep.refl hok, (), (fun _ h => nomatch h), ?_⟩
      simp only [ConLeche.streamRecsCheck]
      exact FOk.pure ()
    | cons _ _ =>
      simp only [Ind.streamRecsCheck] at hrun
      exact absurd hrun (fun hc => AM.fail_ok hc)
  | cons rc rcs ih =>
    intro recsP out outP hG s₀ s' r hok hpre hrun
    obtain ⟨hr, ho⟩ := hpre
    cases out with
    | nil =>
      simp only [Ind.streamRecsCheck] at hrun
      exact absurd hrun (fun hc => AM.fail_ok hc)
    | cons g gs =>
      obtain ⟨rcP, rcsP, rfl, hrc, hrcs⟩ := mapM_option_cons_inv_sr' hr
      obtain ⟨gP, gsP, rfl, hgP, hgs⟩ := mapM_option_cons_inv_sr' ho
      simp only [Ind.streamRecsCheck] at hrun
      obtain ⟨_, s1, k1, z1⟩ := AM.bind_ok hrun
      obtain ⟨c1, _, hr1, hF1⟩ := streamRecCheck_spec fe henv rc rcP g gP (hG gP List.mem_cons_self) s₀ s1 _ hok ⟨hrc, hgP⟩ k1
      obtain ⟨c2, _, hr2, hF2⟩ := ih rcsP gs gsP (fun t ht => hG t (List.mem_cons_of_mem _ ht)) s1 s' r c1.ok
        ⟨(DExt.list dRec_ext) c1.ext _ _ hrcs, (DExt.list dRecOut_ext) c1.ext _ _ hgs⟩ z1
      refine ⟨c1.trans c2, (), fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hr1
        · exact hr2 x hx
      simp only [ConLeche.streamRecsCheck]
      exact FOk.seq hF1 hF2

end Knot

/-! ## The K flags -/

theorem streamKCheck_run {p : Ind.BlockShape} {pP : ConLeche.BlockShape} :
    ∀ (recs : List Ind.RecShape) (recsP : List ConLeche.RecShape)
      (out : List (CValH × Ind.TargetMajor × List Handle))
      (outP : List (ConstantVal × ConLeche.TargetMajor × List Expr)) (s₀ s' : σ) (r : Unit),
      dShape (IndCtx.store s₀) p = some pP → recs.mapM (dRec (IndCtx.store s₀)) = some recsP →
      out.mapM (dRecOut (IndCtx.store s₀)) = some outP →
      Ind.streamKCheck p recs out s₀ = .ok (r, s') →
      s' = s₀ ∧ FOk (ConLeche.streamKCheck (m := CheckM) pP recsP outP) () := by
  intro recs
  induction recs with
  | nil =>
    intro recsP out outP s₀ s' r _ hr _ hrun
    obtain rfl := mapM_option_nil_inv_sr' hr
    simp only [Ind.streamKCheck] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, by simp only [ConLeche.streamKCheck]; exact FOk.pure ()⟩
  | cons rc rcs ih =>
    intro recsP out outP s₀ s' r hp hr ho hrun
    obtain ⟨rcP, rcsP, rfl, hrc, hrcs⟩ := mapM_option_cons_inv_sr' hr
    cases out with
    | nil =>
      obtain rfl := mapM_option_nil_inv_sr' ho
      simp only [Ind.streamKCheck] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨rfl, by simp only [ConLeche.streamKCheck]; exact FOk.pure ()⟩
    | cons g gs =>
      obtain ⟨gP, gsP, rfl, hg, hgs⟩ := mapM_option_cons_inv_sr' ho
      have hK := (dRec_inv hrc).2.2.2.2.2
      have hE := recKExpected_eq hp (RC.dRecOut_inv hg).2.1
      have hR := (dRec_inv hrc).2.2.2.2.1
      have hrE : rc.rules.isEmpty = rcP.rules.isEmpty := by
        cases h1 : rc.rules with
        | nil =>
          rw [h1] at hR
          simp only [denoteRules, Option.some.injEq] at hR
          rw [← hR]; rfl
        | cons x xs =>
          rw [h1] at hR
          simp only [denoteRules] at hR
          split at hR
          · rw [← Option.some.inj hR]; rfl
          · exact nomatch hR
      simp only [Ind.streamKCheck] at hrun
      split at hrun
      · exact absurd hrun (fun h => AM.fail_ok h)
      rename_i hnr
      obtain ⟨hc, z1⟩ := AM.dunless_ok AM.Never.fail_any hrun
      obtain ⟨rfl, hF⟩ := ih rcsP gs gsP s₀ s' r hp hrcs hgs z1
      refine ⟨rfl, ?_⟩
      simp only [ConLeche.streamKCheck]
      rw [BlockShape.noRules_spec hp, hrE] at hnr
      rw [ite_eq_right hnr]
      rw [hK, hE] at hc
      rw [ite_eq_left hc]
      exact FOk.seq (FOk.pure ()) (FOk.seq (FOk.pure ()) hF)

/-! ## The declared feature flags -/

theorem dCtors_shape {st : Store} {cs : List (CValH × Nat)}
    {csP : List (ConstantVal × Nat)} (h : dCtors st cs = some csP) :
    (cs = [] ∧ csP = []) ∨ (∃ c cP, cs = [c] ∧ csP = [cP] ∧ cP.2 = c.2) ∨
      (∃ c d r cP dP rP, cs = c :: d :: r ∧ csP = cP :: dP :: rP) := by
  cases cs with
  | nil =>
    simp only [dCtors, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    exact Or.inl ⟨rfl, h.symm⟩
  | cons c rest =>
    obtain ⟨cP, restP, rfl, hcP, hrestP⟩ := mapM_option_cons_inv_sr' h
    have hc2 : cP.2 = c.2 := by
      simp only [dCtor, Option.map_eq_some_iff] at hcP
      obtain ⟨_, -, rfl⟩ := hcP; rfl
    cases rest with
    | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hrestP
      subst hrestP
      exact Or.inr (Or.inl ⟨c, cP, rfl, rfl, hc2⟩)
    | cons d r =>
      obtain ⟨dP, rP, rfl, -, -⟩ := mapM_option_cons_inv_sr' hrestP
      exact Or.inr (Or.inr ⟨c, d, r, cP, dP, rP, rfl, rfl⟩)

theorem AM.ite_fail_ok {α : Type} {c : Bool} {e : Ind.CheckError} {k : AM σ α} {s s' : σ}
    {a : α} (h : (if c = true then fail e else k) s = .ok (a, s')) :
    c = false ∧ k s = .ok (a, s') := by
  cases c
  · exact ⟨rfl, by simpa using h⟩
  · exact absurd (by simpa using h) (fun h' => AM.fail_ok (α := α) h')

theorem memberFlagsCheck_run {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    {m : Ind.MemberShape} {mP : ConLeche.MemberShape} {isRec : Bool} {i : Nat}
    {f : IndFlags} {s s' : σ} {r : Unit}
    (hp : dShape st p = some pP) (hm : dMember st m = some mP)
    (hrun : Ind.memberFlagsCheck p isRec i m f s = .ok (r, s')) :
    s' = s ∧ ConLeche.memberFlagsCheck pP isRec i mP f = .ok () := by
  have hk := BlockShape.k_spec hp
  have hip := (dShape_inv hp).2.2.2.2.2.2
  obtain ⟨-, hnI, hcs, -⟩ := dMember_inv hm
  unfold Ind.memberFlagsCheck at hrun
  obtain ⟨h1, hrun⟩ := AM.ite_fail_ok hrun
  obtain ⟨h2, hrun⟩ := AM.ite_fail_ok hrun
  obtain ⟨h3, hrun⟩ := AM.ite_fail_ok hrun
  obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
  refine ⟨rfl, ?_⟩
  unfold ConLeche.memberFlagsCheck
  rw [← hk, ← hip, ← hnI]
  rcases dCtors_shape hcs with ⟨hc, hcP⟩ | ⟨c, cP, hc, hcP, hc2⟩ | ⟨c, d, r, cP, dP, rP, hc, hcP⟩
  all_goals
    (rw [hc] at h1 h2; rw [hcP]
     clear hrun hcs hm hp
     revert h1 h2 h3
     cases f with
     | mk a b c d e =>
       cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases isRec <;>
         simp (config := { contextual := true }) [pure, Except.pure, bind, Except.bind, *])

theorem membersFlagsCheck_run {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    {isRec : Bool} (hp : dShape st p = some pP) :
    ∀ (i : Nat) (ms : List Ind.MemberShape) (msP : List ConLeche.MemberShape)
      (fl : List IndFlags) (s s' : σ) (r : Unit), ms.mapM (dMember st) = some msP →
      Ind.membersFlagsCheck p isRec i ms fl s = .ok (r, s') →
      s' = s ∧ ConLeche.membersFlagsCheck pP isRec i msP fl = .ok ()
  | i, [], msP, fl, s, s', r, hms, hrun => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hms
    subst hms
    simp only [Ind.membersFlagsCheck] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, by simp only [ConLeche.membersFlagsCheck]; rfl⟩
  | i, m :: ms, msP, [], s, s', r, hms, hrun => by
    obtain ⟨mP, msP', rfl, -, -⟩ := mapM_option_cons_inv_sr' hms
    simp only [Ind.membersFlagsCheck] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, by simp only [ConLeche.membersFlagsCheck]; rfl⟩
  | i, m :: ms, msP, f :: fs, s, s', r, hms, hrun => by
    obtain ⟨mP, msP', rfl, hm, hms'⟩ := mapM_option_cons_inv_sr' hms
    simp only [Ind.membersFlagsCheck] at hrun
    obtain ⟨u, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨e1, h1⟩ := memberFlagsCheck_run hp hm k1
    rw [e1] at z1
    obtain ⟨rfl, h2⟩ := membersFlagsCheck_run hp (i + 1) ms msP' fs s s' r hms' z1
    refine ⟨rfl, ?_⟩
    simp only [ConLeche.membersFlagsCheck, h1, h2, bind, Except.bind]

theorem largeElimFlagOk_run {s₀ s s' : σ} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    {f0 : IndFlags} {b : Bool} (hok : StateOK s)
    (q0 : PStep s₀ s)
    (hp : dShape (IndCtx.store s) p = some pP) (hrun : Ind.largeElimFlagOk p f0 s = .ok (b, s')) :
    PStep s s' ∧
      b = (!f0.hasLargeElim || (!f0.isImpredicative && (pP.resSort.isNeverZero ||
        (pP.k == 1 && (pP.numCtors == 0 || (pP.numCtors == 1 && (f0.hasEta || f0.isK))))))) := by
  have hk := BlockShape.k_spec hp
  have hn := BlockShape.numCtors_spec hp
  unfold Ind.largeElimFlagOk at hrun
  cases hl : f0.hasLargeElim with
  | false =>
    rw [hl] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | true =>
    rw [hl] at hrun
    cases hi : f0.isImpredicative with
    | true =>
      rw [hi] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨PStep.refl hok, rfl⟩
    | false =>
      rw [hi] at hrun
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨l, s₁, h1, h2⟩ := AM.bind_ok hrun
      have p1 := readLevelM_pstep_sr' hok h1
      have hlv := (readLevelM_run_sr' h1).2
      obtain ⟨-, -, -, -, hs, -, -⟩ := dShape_inv hp
      have hres : pP.resSort = l := by
        rw [hlv] at hs; exact (Option.some.inj hs).symm
      rw [hres, ← hk, ← hn]
      by_cases hz : Level.isNeverZero l = true
      · rw [ite_eq_left hz] at h2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
        exact ⟨p1, by simp [hz]⟩
      · rw [ite_eq_right hz] at h2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
        simp only [Bool.not_eq_true] at hz
        exact ⟨p1, by simp [hz]⟩

theorem majorsFlagsCheck_run {env : Env} {fe : EnvV} {s : σ} {p : Ind.BlockShape}
    {pP : ConLeche.BlockShape} {f0 : IndFlags} (hok : StateOK s) (hfe : IFEnvOK env fe s)
    (hp : dShape (IndCtx.store s) p = some pP) :
    ∀ (Ms : List Ind.TargetMajor) (MsP : List ConLeche.TargetMajor) (s' : σ) (r : Unit),
      Ms.mapM (dMajor (IndCtx.store s)) = some MsP →
      Ind.majorsFlagsCheck p f0 fe Ms s = .ok (r, s') →
      s' = s ∧ ∀ M ∈ MsP, M.member.isNone = true →
        (pP.isProp && (match M.ctors with | [c] => c.2 == 0 | _ => false)) = false ∧
        (f0.isImpredicative && (env.findTable? M.ind).isSome) = false
  | [], MsP, s', r, hMs, hrun => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hMs
    subst hMs
    simp only [Ind.majorsFlagsCheck] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, (fun _ h => nomatch h)⟩
  | M :: Ms, MsP, s', r, hMs, hrun => by
    obtain ⟨MP, MsP', rfl, hM, hMs'⟩ := mapM_option_cons_inv_sr' hMs
    obtain ⟨hind, -, -, -, -, hctors, hmem, -, -⟩ := dMajor_inv hM
    have hip := (dShape_inv hp).2.2.2.2.2.2
    simp only [Ind.majorsFlagsCheck] at hrun
    cases hmM : M.member with
    | some t =>
      rw [hmM] at hrun
      obtain ⟨rfl, ih⟩ := majorsFlagsCheck_run hok hfe hp Ms MsP' s' r hMs' hrun
      refine ⟨rfl, fun N hN hn => ?_⟩
      rcases List.mem_cons.mp hN with rfl | hN
      · rw [← hmem, hmM] at hn; exact nomatch hn
      · exact ih N hN hn
    | none =>
      rw [hmM] at hrun
      dsimp only at hrun
      obtain ⟨h1, hrun⟩ := AM.ite_fail_ok hrun
      have hT := findTableV_isSome_sr' hok.wf hfe.view hind
      have e1 : (pP.isProp && (match MP.ctors with | [c] => c.2 == 0 | _ => false)) = false := by
        rw [← hip]
        rcases dCtors_shape hctors with ⟨hc, hcP⟩ | ⟨c, cP, hc, hcP, hc2⟩ |
            ⟨c, d, r', cP, dP, rP, hc, hcP⟩
        · rw [hcP]; simp
        · rw [hc] at h1; simp only [hcP, hc2]; exact h1
        · rw [hcP]; simp
      cases hi : f0.isImpredicative with
      | false =>
        rw [hi] at hrun
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨rfl, ih⟩ := majorsFlagsCheck_run hok hfe hp Ms MsP' s' r hMs' hrun
        refine ⟨rfl, fun N hN hn => ?_⟩
        rcases List.mem_cons.mp hN with rfl | hN
        · exact ⟨e1, by simp⟩
        · simpa [hi] using ih N hN hn
      | true =>
        rw [hi] at hrun
        simp only [↓reduceIte] at hrun
        obtain ⟨o, s1, k1, z1⟩ := AM.bind_ok hrun
        obtain ⟨hs1, rfl⟩ := findTable?_run_sr' k1
        subst s1
        cases hft : EnvV.findTableV (IndCtx.store s) fe M.ind with
        | some _ =>
          rw [hft] at z1
          exact absurd z1 (fun h => AM.fail_ok h)
        | none =>
          rw [hft] at z1
          dsimp only at z1
          obtain ⟨rfl, ih⟩ := majorsFlagsCheck_run hok hfe hp Ms MsP' s' r hMs' z1
          refine ⟨rfl, fun N hN hn => ?_⟩
          rcases List.mem_cons.mp hN with rfl | hN
          · refine ⟨e1, ?_⟩
            rw [hft] at hT
            simp only [Bool.true_and]
            exact hT.symm
          · simpa [hi] using ih N hN hn

theorem blockFlagsCheck_run {env : Env} {fe : EnvV} {s s' : σ} {p : Ind.BlockShape}
    {pP : ConLeche.BlockShape} {isRec : Bool} {Ms : List Ind.TargetMajor}
    {MsP : List ConLeche.TargetMajor} {r : Unit} {s₀ : σ} (hok : StateOK s)
    (q0 : PStep s₀ s) (hfe : IFEnvOK env fe s)
    (hp : dShape (IndCtx.store s) p = some pP) (hMs : Ms.mapM (dMajor (IndCtx.store s)) = some MsP)
    (hrun : Ind.blockFlagsCheck p isRec Ms fe s = .ok (r, s')) :
    PStep s s' ∧
      ConLeche.blockFlagsCheck pP isRec MsP (fun n => (env.findTable? n).isSome) = .ok () := by
  have hfl := dShape_flags hp
  have hk := BlockShape.k_spec hp
  obtain ⟨hms, -, -, -, -, hlg, hip⟩ := dShape_inv hp
  unfold Ind.blockFlagsCheck at hrun
  unfold ConLeche.blockFlagsCheck
  rw [← hfl]
  cases hf : p.flags with
  | none =>
    rw [hf] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | some fl =>
    rw [hf] at hrun
    dsimp only at hrun
    obtain ⟨c1, hrun⟩ := AM.ite_fail_ok hrun
    obtain ⟨c2, hrun⟩ := AM.ite_fail_ok hrun
    obtain ⟨c3, hrun⟩ := AM.ite_fail_ok hrun
    obtain ⟨c4, hrun⟩ := AM.ite_fail_ok hrun
    obtain ⟨b, s₁, k1, z1⟩ := AM.bind_ok hrun
    have hs₁ := largeElimFlagOk_state_sr' k1
    obtain ⟨p1, hb⟩ := largeElimFlagOk_run hok q0 hp k1
    subst s₁
    obtain ⟨c5, z1⟩ := AM.ite_fail_ok z1
    obtain ⟨u, s₂, k2, z2⟩ := AM.bind_ok z1
    have hp1 := dShape_ext p1.ext _ _ hp
    obtain ⟨e2, hM⟩ := membersFlagsCheck_run hp1 0 p.members pP.members fl _ s₂ u
      ((DExt.list dMember_ext) p1.ext _ _ hms) k2
    rw [e2] at z2
    obtain ⟨e3, hMj⟩ := majorsFlagsCheck_run p1.ok hfe hp1 Ms MsP s' r
      ((DExt.list dMajor_ext) p1.ext _ _ hMs) z2
    subst e3
    refine ⟨p1, ?_⟩
    rw [← hk, ← hlg, ← hip]
    have hb' : b = true := by simpa using c5
    rw [hb'] at hb
    simp only [bne, Bool.not_eq_false', beq_iff_eq] at c1
    simp only [Bool.not_eq_false'] at c2
    have hc4 : ((fl.headD default).hasLargeElim == p.large) = true := by
      simpa [bne] using c4
    have hc5 : ((fl.headD default).hasLargeElim &&
        !(!(fl.headD default).isImpredicative && (pP.resSort.isNeverZero ||
          (p.k == 1 && (pP.numCtors == 0 ||
            (pP.numCtors == 1 && ((fl.headD default).hasEta || (fl.headD default).isK))))))) = false := by
      rw [hk]
      cases hL : (fl.headD default).hasLargeElim
      · rfl
      · rw [hL] at hb
        simp only [Bool.not_true, Bool.false_or] at hb
        rw [← hb]; rfl
    simp only [c1, c2, c3, hc4, hc5, hM, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
      bind, Except.bind, pure, Except.pure]
    clear hrun k1 z1 z2 hMs
    rw [← hip] at hMj
    induction MsP with
    | nil => rfl
    | cons M Ms' ih =>
      have hM := hMj M List.mem_cons_self
      have ih' := ih (fun N hN hn => hMj N (List.mem_cons_of_mem _ hN) hn)
      simp only [List.forIn_cons]
      cases hn : M.member.isNone with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
        exact ih'
      | true =>
        obtain ⟨a, b⟩ := hM hn
        rcases hc : M.ctors with _ | ⟨c, _ | ⟨d, r⟩⟩ <;> rw [hc] at a <;>
          simp only [Bool.and_false] at a <;>
          simp only [a, b, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            bind, Except.bind] <;>
          exact ih'

end ConLecheX86.Link.Ind
