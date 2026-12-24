-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M4b.Proof.BlockShape
public import ConLecheX86.M4b.Proof.StructParts
public import ConLecheX86.M4b.Proof.PosWalks
public import ConLecheX86.M4b.Proof.Rel
import all Init.Data.List.Control
public import ConLeche.Verify.Inductives.DirectGen
public import ConLeche.Verify.Inductives.NestScope
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Compat
public import ConLecheX86.M3a.Inst1Link

@[expose] public section

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}
open scoped Lean.Order

section BaseIn

theorem getStore_ok_in' {s s' : σ} {st : Store}
    (h : (Ind.getStore : AM σ Store) s = .ok (st, s')) : st = IndCtx.store s ∧ s' = s := by
  have he : ((IndCtx.store s, s) : Store × σ) = (st, s') := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem setStore_ok_in' {s s' : σ} {st : Store} {u : Unit}
    (h : (Ind.setStore st : AM σ Unit) s = .ok (u, s')) : s' = IndCtx.setStore s st :=
  AM.modify_ok h

/-- the pure-grade frame of a store replacement that only GREW the store. -/
theorem PStep.ofGrows_in' {s : σ} {st' : Store} (hok : StateOK s) (hg : Kept.Grows (IndCtx.store s) st')
    (hwf : st'.WF) : PStep s (IndCtx.setStore s st') := by
  have hst : IndCtx.store (IndCtx.setStore s st') = st' := (hI (σ := σ)).store_set s st'
  refine ⟨⟨by rw [hst]; exact hwf, by rw [hst]; exact hg.ext.ctx.trans hok.ctx⟩, by rw [hst]; exact hg.ext, fun P env V hk => ?_⟩
  exact (hI (σ := σ)).grow hk hg hwf

/-- con-ron `intern_run` (model form). -/
theorem intern_run_in' {s s' : σ} {v : Node} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : Ind.intern v s = .ok (h, s')) :
    (IndCtx.store s).intern v = some (h, IndCtx.store s') ∧ PStep s s' := by
  unfold Ind.intern at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := getStore_ok_in' h1
  rw [hst1, hs1] at h2
  revert h2
  cases hi : (IndCtx.store s).intern v with
  | none => intro h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨h₀, st'⟩ := p
    intro h2
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
    have e2 := setStore_ok_in' h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    subst e2
    have hst : IndCtx.store (IndCtx.setStore s st') = st' := (hI (σ := σ)).store_set s st'
    obtain ⟨hwf', -, -, -⟩ := intern_spec hok.wf hk hi
    exact ⟨by rw [hst], PStep.ofGrows_in' hok (Kept.intern_grows hok.wf hk hi) hwf'⟩

/-- con-ron `zeroLevel_run`: the model's `zeroLevel` interns the level `0`. -/
theorem zeroLevel_run_in' {s s' : σ} {h : Handle} (hok : StateOK s)
    (hrun : (Ind.zeroLevel : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeL h = some .zero := by
  obtain ⟨hi, hp⟩ := intern_run_in' (v := .l .zero) hok trivial hrun
  exact ⟨hp, (mkLZero_spec hok.wf hi).2.2⟩

/-- con-ron `internSortE_run`. -/
theorem internSortE_run_in' {s s' : σ} {u : Handle} {uP : Level} {h : Handle}
    (hok : StateOK s) (hu : (IndCtx.store s).decodeL u = some uP)
    (hrun : (Ind.internSortE u : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.sort uP) := by
  obtain ⟨hi, hp⟩ := intern_run_in' (v := .e (.sort u)) hok
    (by simp only [Store.KidsOK, hu, Option.isSome_some]) hrun
  exact ⟨hp, (mkSort_spec hok.wf hu hi).2.2⟩

/-- `runStoreW` (a store function that may give up, run on the state's store), as a run. -/
theorem runStoreW_run_in' {α : Type} {f : Store → Option (α × Store)} {s s' : σ} {a : α}
    (hrun : (runStoreW f : AM σ α) s = .ok (a, s')) :
    ∃ st', f (IndCtx.store s) = some (a, st') ∧ s' = IndCtx.setStore s st' := by
  unfold runStoreW at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_ok_in' h1
  cases hf : f (IndCtx.store s₁) with
  | none => rw [hf] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨a', st'⟩ := p
    rw [hf] at h2
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
    have e3 := AM.modify_ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨st', rfl, e3⟩

theorem instantiate1Fast_run_in' {fuel : Nat} {s s' : σ} {e v r : Handle} {E V : Expr} {d : Nat}
    (hok : StateOK s) (he : Store.decodeE (IndCtx.store s) e = some E)
    (hv : Store.decodeE (IndCtx.store s) v = some V)
    (hrun : instantiate1Fast fuel e v d s = .ok (r, s')) :
    PStep s s' ∧ Store.decodeE (IndCtx.store s') r = some (E.instantiate1 V d) := by
  unfold instantiate1Fast at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run_in' hrun
  obtain ⟨hwf', hg, hr⟩ := inst1W_spec hok.wf he hv hf
  refine ⟨PStep.ofGrows_in' hok hg hwf', ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hr

/-! ### The list denotations -/

theorem mapM_some_mono_in' {α β : Type} {f g : α → Option β}
    (hfg : ∀ a b, f a = some b → g a = some b) :
    ∀ {l : List α} {L : List β}, l.mapM f = some L → l.mapM g = some L
  | [], _, h => h
  | a :: l, L, h => by
    rw [List.mapM_cons] at h ⊢
    cases hfa : f a with
    | none => rw [hfa] at h; exact nomatch h
    | some b =>
      cases hl : l.mapM f with
      | none => rw [hfa, hl] at h; exact nomatch h
      | some bs =>
        rw [hfa, hl] at h
        rw [hfg a b hfa, mapM_some_mono_in' hfg hl]
        exact h

theorem denoteNList_ext_in' {st st' : Store} (hx : st.Ext st') {hs : List Handle}
    {ns : List ConLeche.Name} (hd : denoteNList st hs = some ns) : denoteNList st' hs = some ns := by
  rw [denoteNList_eq_mapM] at hd ⊢
  exact mapM_some_mono_in' (fun _ _ h => decodeN_ext hx h) hd

theorem denoteEList_ext_in' {st st' : Store} (hx : st.Ext st') {hs : List Handle}
    {es : List Expr} (hd : denoteEList st hs = some es) : denoteEList st' hs = some es := by
  rw [denoteEList_eq_mapM] at hd ⊢
  exact mapM_some_mono_in' (fun _ _ h => decodeE_ext hx h) hd

theorem denoteRules_ext_in' {st st' : Store} (hx : st.Ext st') {rs : List RecRuleH}
    {ys : List RecRule} (hd : denoteRules st rs = some ys) : denoteRules st' rs = some ys := by
  rw [denoteRules_eq_mapM] at hd ⊢
  exact mapM_some_mono_in' (fun _ _ h => decRule_ext hx h) hd

theorem denoteCIList_ext_in' {st st' : Store} (hx : st.Ext st') {cs : List CInfoH}
    {ys : List ConstantInfo} (hd : denoteCIList st cs = some ys) : denoteCIList st' cs = some ys := by
  rw [denoteCIList_eq_mapM] at hd ⊢
  exact mapM_some_mono_in' (fun _ _ h => decCI_ext hx h) hd

theorem denoteEList_cons_in' {st : Store} {h : Handle} {hs : List Handle} {x : Expr}
    {xs : List Expr} (h1 : st.decodeE h = some x) (h2 : denoteEList st hs = some xs) :
    denoteEList st (h :: hs) = some (x :: xs) := by
  simp only [denoteEList, h1, h2]

theorem denoteEList_cons_inv_in' {st : Store} {h : Handle} {hs : List Handle} {L : List Expr}
    (hd : denoteEList st (h :: hs) = some L) :
    ∃ x xs, st.decodeE h = some x ∧ denoteEList st hs = some xs ∧ L = x :: xs := by
  simp only [denoteEList] at hd
  revert hd
  cases h1 : st.decodeE h with
  | none => intro hd; exact nomatch hd
  | some x =>
    cases h2 : denoteEList st hs with
    | none => intro hd; exact nomatch hd
    | some xs => intro hd; exact ⟨x, xs, rfl, rfl, (Option.some.inj hd).symm⟩

theorem denoteEList_nil_inv_in' {st : Store} {L : List Expr} (hd : denoteEList st [] = some L) :
    L = [] := (Option.some.inj hd).symm

theorem denoteEList_len_in' {st : Store} :
    ∀ {hs : List Handle} {L : List Expr}, denoteEList st hs = some L → hs.length = L.length
  | [], L, hd => by rw [denoteEList_nil_inv_in' hd]; simp only [List.length_nil]
  | h :: hs, L, hd => by
    obtain ⟨x, xs, -, h2, rfl⟩ := denoteEList_cons_inv_in' hd
    simp only [List.length_cons, denoteEList_len_in' h2]

theorem denoteEList_append_in' {st : Store} :
    ∀ {l₁ l₂ : List Handle} {L₁ L₂ : List Expr}, denoteEList st l₁ = some L₁ →
      denoteEList st l₂ = some L₂ → denoteEList st (l₁ ++ l₂) = some (L₁ ++ L₂)
  | [], _, L₁, _, h1, h2 => by rw [denoteEList_nil_inv_in' h1]; exact h2
  | h :: hs, _, L₁, _, h1, h2 => by
    obtain ⟨x, xs, hx, hxs, rfl⟩ := denoteEList_cons_inv_in' h1
    exact denoteEList_cons_in' hx (denoteEList_append_in' hxs h2)

theorem denoteEList_snoc_in' {st : Store} {l : List Handle} {L : List Expr} {a : Handle} {x : Expr}
    (hl : denoteEList st l = some L) (ha : st.decodeE a = some x) :
    denoteEList st (l ++ [a]) = some (L ++ [x]) :=
  denoteEList_append_in' hl (denoteEList_cons_in' ha (by simp only [denoteEList]))

theorem denoteEList_take_in' {st : Store} :
    ∀ {hs : List Handle} {L : List Expr}, denoteEList st hs = some L →
      ∀ n, denoteEList st (hs.take n) = some (L.take n)
  | [], L, hd, n => by
    rw [denoteEList_nil_inv_in' hd]; simp only [List.take_nil, denoteEList]
  | h :: hs, L, hd, n => by
    obtain ⟨x, xs, hx, hxs, rfl⟩ := denoteEList_cons_inv_in' hd
    cases n with
    | zero => simp only [List.take_zero, denoteEList]
    | succ n => exact denoteEList_cons_in' hx (denoteEList_take_in' hxs n)

/-! ### The records -/

/-- con-ron `denoteCV_name`. -/
theorem denoteCV_name_in' {st : Store} {c : CValH} {cP : ConstantVal}
    (h : Store.decCV st c = some cP) : st.decodeN c.name = some cP.name := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
  exact ha

/-- con-ron `denoteCV_type`. -/
theorem denoteCV_type_in' {st : Store} {c : CValH} {cP : ConstantVal}
    (h : Store.decCV st c = some cP) : st.decodeE c.type = some cP.type := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
  exact hc

theorem decNs_eq_in' (st : Store) (hs : List Handle) : st.decNs hs = denoteNList st hs := by
  rw [denoteNList_eq_mapM]; rfl

theorem decEs_eq_in' (st : Store) (hs : List Handle) : st.decEs hs = denoteEList st hs := by
  rw [denoteEList_eq_mapM]; rfl

theorem dCtors_names_in' {st : Store} :
    ∀ {cs : List (CValH × Nat)} {csP : List (ConstantVal × Nat)}, dCtors st cs = some csP →
      st.decNs (cs.map (·.1.name)) = some (csP.map (·.1.name))
  | [], csP, h => by
    simp only [dCtors, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp only [List.map_nil, Store.decNs, List.mapM_nil, Option.pure_def]
  | c :: cs, csP, h => by
    obtain ⟨cP, csP', rfl, hc, hcs⟩ := mapM_option_cons_inv h
    simp only [dCtor, Option.map_eq_some_iff] at hc
    obtain ⟨cv, hcv, rfl⟩ := hc
    have ih := dCtors_names_in' hcs
    simp only [Store.decNs] at ih ⊢
    simp only [List.map_cons, List.mapM_cons, denoteCV_name_in' hcv, ih, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]

/-! ### The views and the tag -/

/-- the kind tag of an expression node (`Ind.tagOf`'s answer). -/
def tagN_in' : NodeE → ETag
  | .bvar _ => .bvar
  | .fvar _ _ => .fvar
  | .sort _ => .sort
  | .const _ _ => .const
  | .app _ _ => .app
  | .lam _ _ => .lam
  | .forallE _ _ => .forallE
  | .letE _ _ _ => .letE
  | .natLit _ => .lit
  | .strLit _ => .lit
  | .proj _ _ _ => .proj

theorem view_run_in' {s s' : σ} {h : Handle} {v : NodeE}
    (hrun : (Ind.view h : AM σ NodeE) s = .ok (v, s')) :
    s' = s ∧ (IndCtx.store s).viewE? h = some v := by
  unfold Ind.view at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := getStore_ok_in' h1
  rw [hst1, hs1] at h2
  revert h2
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some w => intro h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, rfl⟩

theorem tagOf_run_in' {s s' : σ} {h : Handle} {t : ETag}
    (hrun : (Ind.tagOf h : AM σ ETag) s = .ok (t, s')) :
    s' = s ∧ ∃ w, (IndCtx.store s).viewE? h = some w ∧ t = tagN_in' w := by
  unfold Ind.tagOf at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := getStore_ok_in' h1
  rw [hst1, hs1] at h2
  revert h2
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some w =>
    intro h2
    cases w <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, _, rfl, rfl⟩)

theorem viewApp_run_in' {s s' : σ} {h : Handle} {o : Option (Handle × Handle)}
    (hrun : (Ind.viewApp h : AM σ (Option (Handle × Handle))) s = .ok (o, s')) :
    s' = s ∧ o = (match (IndCtx.store s).viewE? h with
      | some (.app f a) => some (f, a) | _ => none) := by
  unfold Ind.viewApp at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := getStore_ok_in' h1
  rw [hst1, hs1] at h2
  revert h2
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, rfl⟩
  | some w =>
    cases w <;> (intro h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, rfl⟩)

theorem viewBind_run_in' {s s' : σ} {h : Handle} {o : Option (Handle × Handle)}
    (hrun : (Ind.viewBind h : AM σ (Option (Handle × Handle))) s = .ok (o, s')) :
    s' = s ∧ o = (match (IndCtx.store s).viewE? h with
      | some (.lam t b) => some (t, b) | some (.forallE t b) => some (t, b) | _ => none) := by
  unfold Ind.viewBind at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := getStore_ok_in' h1
  rw [hst1, hs1] at h2
  revert h2
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, rfl⟩
  | some w =>
    cases w <;> (intro h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, rfl⟩)

theorem viewConst_run_in' {s s' : σ} {h : Handle} {o : Option (Handle × Handle)}
    (hrun : (Ind.viewConst h : AM σ (Option (Handle × Handle))) s = .ok (o, s')) :
    s' = s ∧ o = (match (IndCtx.store s).viewE? h with
      | some (.const n us) => some (n, us) | _ => none) := by
  unfold Ind.viewConst at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := getStore_ok_in' h1
  rw [hst1, hs1] at h2
  revert h2
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, rfl⟩
  | some w =>
    cases w <;> (intro h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, rfl⟩)

theorem viewLs_run_in' {s s' : σ} {h : Handle} {r : List Handle}
    (hrun : (Ind.viewLs h : AM σ (List Handle)) s = .ok (r, s')) :
    s' = s ∧ (IndCtx.store s).viewLs? h = some r := by
  unfold Ind.viewLs at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_ok_in' hg
  subst s₁
  cases hw : (IndCtx.store s).viewLs? h with
  | none => rw [hw] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hw] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

/-- `readLevelM` reads the store back and moves nothing. -/
theorem readLevelM_run_in' {s s' : σ} {h : Handle} {l : Level}
    (hrun : (Ind.readLevelM h : AM σ Level) s = .ok (l, s')) :
    s' = s ∧ (IndCtx.store s).decodeL h = some l := by
  unfold Ind.readLevelM at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_ok_in' hg
  subst s₁
  cases hw : (IndCtx.store s).decodeL h with
  | none => rw [hw] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hw] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

/-! ### A decode under a view (M1's `decodeE_of_view`, by shape) -/

theorem decV_app_in' {st : Store} (hwf : st.WF) {h f a : Handle} {e : Expr}
    (hv : st.viewE? h = some (.app f a)) (hd : st.decodeE h = some e) :
    ∃ ef ea, e = .app ef ea ∧ st.decodeE f = some ef ∧ st.decodeE a = some ea := by
  have h0 := decodeE_of_view hwf hv
  rw [hd] at h0
  obtain ⟨x, y, hx, hy, hxy⟩ := opt2_eq_some.1 h0.symm
  exact ⟨x, y, hxy.symm, hx, hy⟩

theorem decV_forallE_in' {st : Store} (hwf : st.WF) {h ty b : Handle} {e : Expr}
    (hv : st.viewE? h = some (.forallE ty b)) (hd : st.decodeE h = some e) :
    ∃ et eb, e = .forallE et eb ∧ st.decodeE ty = some et ∧ st.decodeE b = some eb := by
  have h0 := decodeE_of_view hwf hv
  rw [hd] at h0
  obtain ⟨x, y, hx, hy, hxy⟩ := opt2_eq_some.1 h0.symm
  exact ⟨x, y, hxy.symm, hx, hy⟩

theorem decV_const_in' {st : Store} (hwf : st.WF) {h n us : Handle} {e : Expr}
    (hv : st.viewE? h = some (.const n us)) (hd : st.decodeE h = some e) :
    ∃ nm ls, e = .const nm ls ∧ st.decodeN n = some nm ∧ st.decodeLs us = some ls := by
  have h0 := decodeE_of_view hwf hv
  rw [hd] at h0
  obtain ⟨x, y, hx, hy, hxy⟩ := opt2_eq_some.1 h0.symm
  exact ⟨x, y, hxy.symm, hx, hy⟩

theorem decV_sort_in' {st : Store} (hwf : st.WF) {h u : Handle} {e : Expr}
    (hv : st.viewE? h = some (.sort u)) (hd : st.decodeE h = some e) :
    ∃ l, e = .sort l ∧ st.decodeL u = some l := by
  have h0 := decodeE_of_view hwf hv
  rw [hd] at h0
  obtain ⟨l, hl, hle⟩ := Option.map_eq_some_iff.1 h0.symm
  exact ⟨l, hle.symm, hl⟩

theorem decLs_of_decodeLs_in' {st : Store} {us : Handle} {lvls : List Handle} {ls : List Level}
    (hv : st.viewLs? us = some lvls) (hd : st.decodeLs us = some ls) : st.decLs lvls = some ls := by
  obtain ⟨hs, hv', -, hl⟩ := decodeLs_inv hd
  rw [hv] at hv'
  obtain rfl := Option.some.inj hv'
  have e1 : ∀ xs : List Handle, st.decodeLList xs = xs.mapM st.decodeL := by
    intro xs
    induction xs with
    | nil => simp only [Store.decodeLList, List.mapM_nil, Option.pure_def]
    | cons x xs ih =>
      simp only [Store.decodeLList, List.mapM_cons, ih]
      cases st.decodeL x <;> cases xs.mapM st.decodeL <;> rfl
  simp only [Store.decLs]
  rw [← e1]; exact hl

/-! ### The spine walks -/

theorem getAppFn_run_in' : ∀ (fuel : Nat) {s s' : σ} {h r : Handle} {e : Expr}, StateOK s →
    (IndCtx.store s).decodeE h = some e → Ind.getAppFn fuel h s = .ok (r, s') →
    s' = s ∧ (IndCtx.store s).decodeE r = some e.getAppFn := by
  intro fuel
  induction fuel with
  | zero => intro s s' h r e _ _ hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro s s' h r e hok hd hrun
    rw [Ind.getAppFn] at hrun
    obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, w, hw, rfl⟩ := tagOf_run_in' h1
    split at h2
    · rename_i htag
      obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, ho⟩ := viewApp_run_in' h3
      cases w <;> simp only [tagN_in', beq_self_eq_true] at htag
      all_goals first
        | (exact absurd htag (by decide))
        | skip
      rename_i f a
      rw [hw] at ho
      subst ho
      obtain ⟨ef, ea, rfl, hf, -⟩ := decV_app_in' hok.wf hw hd
      simp only [Expr.getAppFn]
      exact ih hok hf h4
    · rename_i htag
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      refine ⟨rfl, ?_⟩
      rw [hd]
      cases e with
      | app ef ea =>
        obtain ⟨f, a, hv, -⟩ := decodeE_app_inv hd
        rw [hv] at hw
        cases Option.some.inj hw
        exact absurd rfl htag
      | _ => simp only [Expr.getAppFn]

theorem getAppArgs_run_in' : ∀ (fuel : Nat) {s s' : σ} {h : Handle} {r : List Handle} {e : Expr},
    StateOK s → (IndCtx.store s).decodeE h = some e → Ind.getAppArgs fuel h s = .ok (r, s') →
    s' = s ∧ denoteEList (IndCtx.store s) r = some e.getAppArgs := by
  intro fuel
  induction fuel with
  | zero => intro s s' h r e _ _ hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro s s' h r e hok hd hrun
    rw [Ind.getAppArgs] at hrun
    obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, w, hw, rfl⟩ := tagOf_run_in' h1
    split at h2
    · rename_i htag
      obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, ho⟩ := viewApp_run_in' h3
      cases w <;> simp only [tagN_in', beq_self_eq_true] at htag
      all_goals first
        | (exact absurd htag (by decide))
        | skip
      rename_i f a
      rw [hw] at ho
      subst ho
      obtain ⟨ef, ea, rfl, hf, ha⟩ := decV_app_in' hok.wf hw hd
      obtain ⟨as, s₃, h5, h6⟩ := AM.bind_ok h4
      obtain ⟨rfl, has⟩ := ih hok hf h5
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
      refine ⟨rfl, ?_⟩
      rw [Expr.getAppArgs]
      exact denoteEList_snoc_in' has ha
    · rename_i htag
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      refine ⟨rfl, ?_⟩
      cases e with
      | app ef ea =>
        obtain ⟨f, a, hv, -⟩ := decodeE_app_inv hd
        rw [hv] at hw
        cases Option.some.inj hw
        exact absurd rfl htag
      | _ => simp only [Expr.getAppArgs, denoteEList]

theorem stripPis_run_in' : ∀ (k : Nat) {s s' : σ} {h : Handle} {e : Expr}
    {o : Option (List Handle × Handle)}, StateOK s → (IndCtx.store s).decodeE h = some e →
    Ind.stripPis k h s = .ok (o, s') →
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
    exact ⟨[], e, by rw [Expr.stripPis], hd⟩
  | succ k ih =>
    intro s s' h e o hok hd hrun
    rw [Ind.stripPis] at hrun
    obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, w, hw, rfl⟩ := tagOf_run_in' h1
    split at h2
    · rename_i htag
      obtain ⟨ob, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, ho⟩ := viewBind_run_in' h3
      cases w <;> simp only [tagN_in', beq_self_eq_true] at htag
      all_goals first
        | (exact absurd htag (by decide))
        | skip
      rename_i ty b
      rw [hw] at ho
      subst ho
      obtain ⟨et, eb, rfl, -, hb⟩ := decV_forallE_in' hok.wf hw hd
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
    · rename_i htag
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      refine ⟨rfl, fun _ => ?_, fun bs rest hc => (nomatch hc)⟩
      cases e with
      | forallE et eb =>
        obtain ⟨f, a, hv, -⟩ := decodeE_forallE_inv hd
        rw [hv] at hw
        cases Option.some.inj hw
        exact absurd rfl htag
      | _ => simp only [Expr.stripPis]

theorem piResult_run_in' : ∀ (fuel : Nat) {s s' : σ} {h r : Handle} {e : Expr}, StateOK s →
    (IndCtx.store s).decodeE h = some e → (Ind.piResult fuel h : AM σ Handle) s = .ok (r, s') →
    s' = s ∧ (IndCtx.store s).decodeE r = some e.piResult := by
  intro fuel
  induction fuel with
  | zero => intro s s' h r e _ _ hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro s s' h r e hok hd hrun
    rw [Ind.piResult] at hrun
    obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, w, hw, rfl⟩ := tagOf_run_in' h1
    split at h2
    · rename_i htag
      obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, ho⟩ := viewBind_run_in' h3
      cases w <;> simp only [tagN_in', beq_self_eq_true] at htag
      all_goals first
        | (exact absurd htag (by decide))
        | skip
      rename_i ty b
      rw [hw] at ho
      subst ho
      obtain ⟨et, eb, rfl, -, hb⟩ := decV_forallE_in' hok.wf hw hd
      simp only [Expr.piResult]
      exact ih hok hb h4
    · rename_i htag
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      refine ⟨rfl, ?_⟩
      rw [hd]
      cases e with
      | forallE et eb =>
        obtain ⟨f, a, hv, -⟩ := decodeE_forallE_inv hd
        rw [hv] at hw
        cases Option.some.inj hw
        exact absurd rfl htag
      | _ => simp only [Expr.piResult]

/-- con-ron `Core.formerResSort_specS`: the twin's result-sort read moves nothing and answers con-leche's. -/
theorem formerResSortSh_run_in' {s s' : σ} {h : Handle} {e : Expr}
    {r : Option Handle} (hok : StateOK s) (hd : (IndCtx.store s).decodeE h = some e)
    (hrun : (Ind.formerResSortSh h : AM σ (Option Handle)) s = .ok (r, s')) :
    s' = s ∧ (r = none → ConLeche.formerResSort e = none) ∧
      ∀ u, r = some u → ∃ l, ConLeche.formerResSort e = some l ∧
        (IndCtx.store s).decodeL u = some l := by
  unfold Ind.formerResSortSh at hrun
  obtain ⟨pr, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hpr⟩ := piResult_run_in' _ hok hd h1
  subst s₁
  obtain ⟨t, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨hs2, w, hw, rfl⟩ := tagOf_run_in' h3
  subst s₂
  unfold ConLeche.formerResSort
  split at h4
  · rename_i htag
    cases w <;> simp only [tagN_in', beq_self_eq_true] at htag
    all_goals first
      | (exact absurd htag (by decide))
      | skip
    rename_i uh
    obtain ⟨l, hl, hdl⟩ := decV_sort_in' hok.wf hw hpr
    obtain ⟨o, s₃, h5, h6⟩ := AM.bind_ok h4
    have hvs : (Ind.viewSort pr : AM σ (Option Handle)) s = .ok (some uh, s) := by
      unfold Ind.viewSort
      show (match (IndCtx.store s).viewE? pr with
        | some (.sort u) => pure (some u) | _ => pure none : AM σ (Option Handle)) s = _
      rw [hw]; rfl
    rw [hvs] at h5
    have he5 := Except.ok.inj h5
    obtain ⟨rfl, rfl⟩ : some uh = o ∧ s = s₃ :=
      ⟨congrArg Prod.fst he5, congrArg Prod.snd he5⟩
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
    rw [hl]
    exact ⟨rfl, (fun hc => nomatch hc), fun u hu => ⟨l, rfl, by cases hu; exact hdl⟩⟩
  · rename_i htag
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    refine ⟨rfl, fun _ => ?_, fun u hu => nomatch hu⟩
    split
    · rename_i l hl
      rw [hl] at hpr
      obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hpr
      rw [hv] at hw
      cases Option.some.inj hw
      exact absurd rfl htag
    · rfl

end BaseIn

/-! ## The capability record -/

@[expose] def blockCapsAtP (p : Ind.BlockShape) (mi : Nat) (isRec nz : Bool) : IndCapsH :=
  match p.members[mi]? with
  | some ms =>
    match ms.ctors with
    | [c] =>
      { eta := if ms.nIdx != 0 then false else if isRec then false else (p.flagsAt mi).hasEta
        all := p.memberNames, nparams := p.nP, nIdx := ms.nIdx, ctors := [c.1.name],
        neverZero := nz }
    | cs => { all := p.memberNames, nparams := p.nP, nIdx := ms.nIdx,
              ctors := cs.map (·.1.name), neverZero := nz }
  | none => { all := p.memberNames, nparams := p.nP, nIdx := 0, ctors := [], neverZero := nz }

theorem blockCapsAt_split (p : Ind.BlockShape) (mi : Nat) (isRec : Bool) :
    Ind.blockCapsAt (σ := σ) p mi isRec =
      (Ind.memberNeverZero p mi >>= fun nz => pure (blockCapsAtP p mi isRec nz)) := by
  unfold Ind.blockCapsAt blockCapsAtP
  congr 1; funext nz
  cases h : p.members[mi]? with
  | none => rfl
  | some ms =>
    dsimp only
    cases hc : ms.ctors with
    | nil => rfl
    | cons c cs => cases cs <;> rfl

theorem formerZ_runP {s s' : σ} {cv : CValH} {cvP : ConstantVal}
    {z : PropWhen} (hok : StateOK s)
    (hcv : Store.decCV (IndCtx.store s) cv = some cvP) (hrun : Ind.formerZ cv s = .ok (z, s')) :
    PStep s s' ∧ (IndCtx.store s') = (IndCtx.store s) ∧ z = ConLeche.formerZ cvP := by
  have hty := denoteCV_type_in' hcv
  unfold Ind.formerZ at hrun
  obtain ⟨o, s₁, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hnone, hsome⟩ := formerResSortSh_run_in' hok hty k1
  unfold ConLeche.formerZ
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    rw [hnone rfl]
    exact ⟨PStep.refl hok, rfl, rfl⟩
  | some u =>
    obtain ⟨l, hl, hdl⟩ := hsome u rfl
    obtain ⟨lv, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨rfl, hlv⟩ := readLevelM_run_in' k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    rw [hdl] at hlv
    obtain rfl := Option.some.inj hlv
    rw [hl]
    exact ⟨PStep.refl hok, rfl, rfl⟩

theorem memberNeverZero_run {s s' : σ} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    {mi : Nat} {b : Bool} (hok : StateOK s)
    (hp : dShape (IndCtx.store s) p = some pP) (hrun : Ind.memberNeverZero p mi s = .ok (b, s')) :
    PStep s s' ∧ (IndCtx.store s') = (IndCtx.store s) ∧
      b = (ConLeche.formerZ (pP.members.getD mi default).declared).isNever := by
  obtain ⟨hms, -, -, -, -, -, -⟩ := dShape_inv hp
  have hg := mapM_option_getElem?_bind hms mi
  simp only [Ind.memberNeverZero] at hrun
  rw [List.getD_eq_getElem?_getD]
  cases hmi : p.members[mi]? with
  | none =>
    rw [hmi] at hrun hg
    simp only [Option.bind_none] at hg
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    rw [hg]
    refine ⟨PStep.refl hok, rfl, ?_⟩
    have hdt : (default : ConLeche.MemberShape).declared.type = .bvar 0 := rfl
    simp only [Option.getD_none, ConLeche.formerZ, ConLeche.formerResSort, hdt, Expr.piResult,
      PropWhen.isNever]
  | some m =>
    rw [hmi] at hrun hg
    simp only [Option.bind_some] at hg
    obtain ⟨mP, hmP⟩ : ∃ mP, dMember (IndCtx.store s) m = some mP := by
      cases h : dMember (IndCtx.store s) m with
      | none =>
        exfalso
        rw [h] at hg
        have h1 := List.getElem?_eq_none_iff.mp hg
        obtain ⟨h2, -⟩ := List.getElem?_eq_some_iff.mp hmi
        have hl := ConLeche.option_mapM_length hms
        omega
      | some mP => exact ⟨mP, rfl⟩
    rw [hmP] at hg
    rw [hg]
    simp only [Option.getD_some]
    obtain ⟨-, -, -, hdecl⟩ := dMember_inv hmP
    obtain ⟨z, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    obtain ⟨hps, hst, rfl⟩ := formerZ_runP hok hdecl k1
    exact ⟨hps, hst, rfl⟩

theorem blockCapsAtP_denote {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    (hp : dShape st p = some pP) (mi : Nat) (isRec : Bool) :
    Store.decCaps st (blockCapsAtP p mi isRec
        (ConLeche.formerZ (pP.members.getD mi default).declared).isNever)
      = some (ConLeche.blockCapsAt pP mi isRec) := by
  have hnames : st.decNs p.memberNames = some pP.memberNames := by
    rw [decNs_eq_in']; exact BlockShape.memberNames_spec hp
  have hnil : st.decNs ([] : List Handle) = some [] := by
    simp only [Store.decNs, List.mapM_nil, Option.pure_def]
  obtain ⟨hms, -, hnP, -, -, -, -⟩ := dShape_inv hp
  have hg := mapM_option_getElem?_bind hms mi
  simp only [blockCapsAtP]
  simp only [ConLeche.blockCapsAt, List.getD_eq_getElem?_getD]
  cases hmi : p.members[mi]? with
  | none =>
    rw [hmi] at hg
    simp only [Option.bind_none] at hg
    rw [hg]
    simp only [Option.getD_none]
    have hdc : (default : ConLeche.MemberShape).ctors = [] := rfl
    have hdn : (default : ConLeche.MemberShape).nIdx = 0 := rfl
    simp only [Store.decCaps, hnames, hnil, hnP, hdc, hdn, List.map_nil, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]
  | some m =>
    rw [hmi] at hg
    simp only [Option.bind_some] at hg
    obtain ⟨mP, hmP⟩ : ∃ mP, dMember st m = some mP := by
      cases h : dMember st m with
      | none =>
        exfalso
        rw [h] at hg
        have h1 := List.getElem?_eq_none_iff.mp hg
        obtain ⟨h2, -⟩ := List.getElem?_eq_some_iff.mp hmi
        have hl := ConLeche.option_mapM_length hms
        omega
      | some mP => exact ⟨mP, rfl⟩
    rw [hmP] at hg
    rw [hg]
    simp only [Option.getD_some]
    obtain ⟨cv, dv, nI, cs⟩ := mP
    obtain ⟨-, rfl, hcs, -⟩ := dMember_inv hmP
    dsimp only at hcs ⊢
    cases hc : m.ctors with
    | nil =>
      rw [hc] at hcs
      simp only [dCtors, List.mapM_nil, Option.pure_def, Option.some.injEq] at hcs
      subst hcs
      simp only [Store.decCaps, hnames, hnil, hnP, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, List.map_nil]
    | cons c rest =>
      rw [hc] at hcs
      obtain ⟨cP, restP, rfl, hcP, hrestP⟩ := mapM_option_cons_inv hcs
      obtain ⟨cvP, hcvP, rfl⟩ : ∃ cvP, Store.decCV st c.1 = some cvP ∧
          cP = (cvP, c.2) := by
        simp only [dCtor, Option.map_eq_some_iff] at hcP
        obtain ⟨x, hx, rfl⟩ := hcP
        exact ⟨x, hx, rfl⟩
      cases rest with
      | cons c' rest' =>
        obtain ⟨cP', restP', rfl, hcP', hrestP'⟩ := mapM_option_cons_inv hrestP
        have hall := dCtors_names_in' hcs
        simp only [List.map_cons] at hall
        simp only [Store.decCaps, hnames, hnP, hall, List.map_cons, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def]
      | nil =>
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hrestP
        subst hrestP
        have hone : st.decNs [c.1.name] = some [cvP.name] := by
          simp only [Store.decNs, List.mapM_cons, List.mapM_nil, denoteCV_name_in' hcvP,
            Option.pure_def, Option.bind_eq_bind, Option.bind_some]
        simp only [Store.decCaps, hnames, hone, hnP, BlockShape.flagsAt_spec hp,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        generalize (pP.flagsAt mi).hasEta = e
        generalize m.nIdx = a
        cases a <;> cases isRec <;> cases e <;> simp

theorem blockCapsAt_run {s s' : σ} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    {mi : Nat} {isRec : Bool} {caps : IndCapsH} (hok : StateOK s)
    (hp : dShape (IndCtx.store s) p = some pP)
    (hrun : Ind.blockCapsAt p mi isRec s = .ok (caps, s')) :
    PStep s s' ∧ (IndCtx.store s') = (IndCtx.store s) ∧
      Store.decCaps (IndCtx.store s') caps = some (ConLeche.blockCapsAt pP mi isRec) := by
  rw [blockCapsAt_split] at hrun
  obtain ⟨nz, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
  obtain ⟨hps, hst, rfl⟩ := memberNeverZero_run hok hp k1
  exact ⟨hps, hst, decCaps_ext hps.ext (blockCapsAtP_denote hp mi isRec)⟩

theorem piDomsMentionAny_spec (names : List Handle) (namesP : List ConLeche.Name) :
    ∀ (fuel : Nat) (e : Handle) (eP : Expr),
    PSpec σ (fun st => denoteNList st names = some namesP ∧ Store.decodeE st e = some eP)
      (Ind.piDomsMentionAny names fuel e) (RV (Expr.piDomsMentionAny namesP eP)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro e eP s₀ s' r hok _ hrun
    simp only [Ind.piDomsMentionAny] at hrun
    exact absurd hrun (fun h => AM.fail_ok h)
  | succ n ih =>
    intro e eP s₀ s' r hok hp hrun
    obtain ⟨hT, hd⟩ := hp
    simp only [Ind.piDomsMentionAny] at hrun
    obtain ⟨t, s₁, h0, h1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, w, hw, rfl⟩ := tagOf_run_in' h0
    split at h1
    · rename_i htag
      obtain ⟨o, s₂, h2, h3⟩ := AM.bind_ok h1
      obtain ⟨rfl, ho⟩ := viewBind_run_in' h2
      cases w <;> simp only [tagN_in', beq_self_eq_true] at htag
      all_goals first
        | (exact absurd htag (by decide))
        | skip
      rename_i ty b
      rw [hw] at ho
      subst ho
      obtain ⟨dP, bP, rfl, hdd, hbd⟩ := decV_forallE_in' hok.wf hw hd
      dsimp only at h3
      obtain ⟨c, s₃, h4, h5⟩ := AM.bind_ok h3
      obtain ⟨p3, hc⟩ := mentionsAnyConst_spec names namesP ty dP _ _ c hok ⟨hT, hdd⟩ h4
      simp only [RV] at hc
      subst hc
      by_cases hb : Expr.mentionsAnyConst namesP dP = true
      · rw [ite_eq_left hb] at h5
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h5
        exact ⟨p3, by simp [Expr.piDomsMentionAny, hb]⟩
      · rw [ite_eq_right hb] at h5
        obtain ⟨p4, h6⟩ := ih b bP s₃ s' r p3.ok
          ⟨denoteNList_ext_in' p3.ext hT, decodeE_ext p3.ext hbd⟩ h5
        refine ⟨p3.trans p4, ?_⟩
        simp only [RV] at h6
        simp [Expr.piDomsMentionAny, hb, h6]
    · rename_i htag
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h1
      refine ⟨PStep.refl hok, ?_⟩
      show false = Expr.piDomsMentionAny namesP eP
      cases eP with
      | forallE d b =>
        obtain ⟨f, a, hv, -⟩ := decodeE_forallE_inv hd
        rw [hv] at hw
        cases Option.some.inj hw
        exact absurd rfl htag
      | _ => simp only [Expr.piDomsMentionAny]

theorem anyM_dpstep {α β : Type} (d : Store → α → Option β) (hd : DExt d)
    (Q : Store → Prop) (hQ : ∀ {st st' : Store}, Store.Ext st st' → Q st → Q st')
    (f : α → AM σ Bool) (g : β → Bool)
    (hf : ∀ x y, PSpec σ (fun st => Q st ∧ d st x = some y) (f x) (RV (g y))) :
    ∀ (xs : List α) (ys : List β),
      PSpec σ (fun st => Q st ∧ xs.mapM (d st) = some ys) (xs.anyM f) (RV (ys.any g)) := by
  intro xs
  induction xs with
  | nil =>
    intro ys s₀ s' r hok hp hrun
    obtain ⟨-, hys⟩ := hp
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hys
    subst hys
    simp only [List.anyM] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, by simp only [RV, List.any_nil]⟩
  | cons x xs ih =>
    intro ys s₀ s' r hok hp hrun
    obtain ⟨hq, hys⟩ := hp
    obtain ⟨y, ys', rfl, hy, hys'⟩ := mapM_option_cons_inv hys
    simp only [List.anyM] at hrun
    obtain ⟨b, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, hb⟩ := hf x y s₀ s₁ b hok ⟨hq, hy⟩ h1
    simp only [RV] at hb
    subst hb
    cases hg : g y with
    | true =>
      rw [hg] at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨p1, by simp [hg]⟩
    | false =>
      rw [hg] at h2
      obtain ⟨p2, h3⟩ := ih ys' s₁ s' r p1.ok
        ⟨hQ p1.ext hq, hd.list p1.ext _ _ hys'⟩ h2
      exact ⟨p1.trans p2, by simp only [RV] at h3 ⊢; simp [hg, h3]⟩

@[expose] def SFree {α : Type} (c : AM σ α) : Prop :=
  ∀ (s s' : σ) (r : α), c s = .ok (r, s') → s' = s

theorem SFree.pure {α : Type} (a : α) : SFree (Pure.pure a : AM σ α) := by
  intro s s' r h; exact (AM.pure_ok h).2

theorem SFree.fail {α : Type} (e : Ind.CheckError) : SFree (Ind.fail e : AM σ α) := by
  intro s s' r h; exact absurd h (fun h => AM.fail_ok h)

theorem SFree.bind {α β : Type} {x : AM σ α} {f : α → AM σ β} (hx : SFree x)
    (hf : ∀ a, SFree (f a)) : SFree (x >>= f) := by
  intro s s' r h
  obtain ⟨a, s₁, h1, h2⟩ := AM.bind_ok h
  rw [hf a _ _ _ h2, hx _ _ _ h1]

theorem SFree.view (h : Handle) : SFree (Ind.view (σ := σ) h) := by
  intro s s' r hr; exact (view_run_in' hr).1

theorem mentionsAnyGo_sfree (names : List Handle) : ∀ (fuel : Nat)
    (memo : Std.HashMap Handle Bool) (h : Handle), SFree (Ind.mentionsAnyGo (σ := σ) names memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; rw [Ind.mentionsAnyGo]; exact SFree.fail _
  | succ fuel ih =>
    intro memo h
    rw [Ind.mentionsAnyGo]
    refine SFree.bind (SFree.view h) (fun v => ?_)
    repeat (first
      | exact SFree.pure _
      | exact ih _ _
      | (refine SFree.bind (ih _ _) (fun _ => ?_))
      | (refine SFree.bind ?_ (fun _ => ?_))
      | split)

theorem mentionsAnyGo_state (names : List Handle) (fuel : Nat)
    (memo : Std.HashMap Handle Bool) (h : Handle) {s s' : σ}
    {r : Bool × Std.HashMap Handle Bool}
    (hrun : Ind.mentionsAnyGo names memo fuel h s = .ok (r, s')) : s' = s :=
  mentionsAnyGo_sfree names fuel memo h s s' r hrun

theorem piDomsMentionAny_state (names : List Handle) : ∀ (fuel : Nat) (e : Handle)
    {s s' : σ} {r : Bool}, Ind.piDomsMentionAny names fuel e s = .ok (r, s') → s' = s := by
  intro fuel
  induction fuel with
  | zero =>
    intro e s s' r hrun
    simp only [Ind.piDomsMentionAny] at hrun
    exact absurd hrun (fun h => AM.fail_ok h)
  | succ n ih =>
    intro e s s' r hrun
    simp only [Ind.piDomsMentionAny] at hrun
    obtain ⟨t, s₀, h0, h1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, -⟩ := tagOf_run_in' h0
    split at h1
    · obtain ⟨o, s₁, h2, h3⟩ := AM.bind_ok h1
      obtain ⟨rfl, -⟩ := viewBind_run_in' h2
      cases o with
      | none => exact absurd h3 (fun hc => AM.fail_ok hc)
      | some q =>
        obtain ⟨d, b⟩ := q
        dsimp only at h3
        obtain ⟨c, s₂, h4, h5⟩ := AM.bind_ok h3
        simp only [Ind.mentionsAnyConst] at h4
        obtain ⟨q, s₃, h6, h7⟩ := AM.bind_ok h4
        obtain rfl := mentionsAnyGo_state names _ _ _ h6
        obtain ⟨-, rfl⟩ := AM.pure_ok h7
        cases c with
        | true => simp only [↓reduceIte] at h5; obtain ⟨rfl, rfl⟩ := AM.pure_ok h5; rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h5
          exact ih b h5
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok h1
      rfl

theorem anyM_state {α : Type} {f : α → AM σ Bool}
    (hf : ∀ a {s s' : σ} {b : Bool}, f a s = .ok (b, s') → s' = s) :
    ∀ (xs : List α) {s s' : σ} {b : Bool}, xs.anyM f s = .ok (b, s') → s' = s
  | [], s, s', b, h => by
    simp only [List.anyM] at h
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h; rfl
  | x :: xs, s, s', b, h => by
    simp only [List.anyM] at h
    obtain ⟨c, s₁, h1, h2⟩ := AM.bind_ok h
    obtain rfl := hf x h1
    cases c with
    | true => obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; rfl
    | false => exact anyM_state hf xs h2

theorem blockIsRec_state {p : Ind.BlockShape} {s s' : σ} {b : Bool}
    (h : Ind.blockIsRec p s = .ok (b, s')) : s' = s := by
  simp only [Ind.blockIsRec] at h
  exact anyM_state (fun m _ _ _ hm =>
    anyM_state (fun c _ _ _ hc => piDomsMentionAny_state _ _ _ hc) _ hm) _ h

theorem blockIsRec_spec (p : Ind.BlockShape) (pP : ConLeche.BlockShape) :
    PSpec σ (fun st => dShape st p = some pP) (Ind.blockIsRec p)
      (RV (ConLeche.blockIsRec pP)) := by
  intro s₀ s' r hok hp hrun
  have hnames := BlockShape.memberNames_spec hp
  obtain ⟨hms, -, -, -, -, -, -⟩ := dShape_inv hp
  simp only [Ind.blockIsRec] at hrun
  have hQ : ∀ {st st' : Store}, Store.Ext st st' →
      denoteNList st p.memberNames = some pP.memberNames →
      denoteNList st' p.memberNames = some pP.memberNames :=
    fun hx h => denoteNList_ext_in' hx h
  have hin : ∀ (c : CValH × Nat) (cP : ConstantVal × Nat),
      PSpec σ (fun st => denoteNList st p.memberNames = some pP.memberNames ∧
          dCtor st c = some cP)
        (Ind.piDomsMentionAny p.memberNames coreWalkFuel c.1.type)
        (RV (cP.1.type.piDomsMentionAny pP.memberNames)) := by
    intro c cP s₀ s' r hok hp hrun
    obtain ⟨hT, hc⟩ := hp
    simp only [dCtor, Option.map_eq_some_iff] at hc
    obtain ⟨cv, hcv, rfl⟩ := hc
    exact piDomsMentionAny_spec _ _ coreWalkFuel c.1.type cv.type s₀ s' r hok
      ⟨hT, denoteCV_type_in' hcv⟩ hrun
  have hout : ∀ (m : Ind.MemberShape) (mP : ConLeche.MemberShape),
      PSpec σ (fun st => denoteNList st p.memberNames = some pP.memberNames ∧
          dMember st m = some mP)
        (m.ctors.anyM fun c => Ind.piDomsMentionAny p.memberNames coreWalkFuel c.1.type)
        (RV (mP.ctors.any fun c => c.1.type.piDomsMentionAny pP.memberNames)) := by
    intro m mP s₀ s' r hok hp hrun
    obtain ⟨hT, hm⟩ := hp
    obtain ⟨-, -, hcs, -⟩ := dMember_inv hm
    exact anyM_dpstep dCtor dCtor_ext _ hQ _ _ hin m.ctors mP.ctors s₀ s' r hok ⟨hT, hcs⟩ hrun
  exact anyM_dpstep dMember dMember_ext _ hQ _ _ hout p.members pP.members s₀ s' r hok
    ⟨hnames, hms⟩ hrun

/-! ## The formers and the constructors -/

theorem blockFormers_go_run {p : Ind.BlockShape} {pP : ConLeche.BlockShape} {isRec : Bool} :
    ∀ (ds : List CValH) (dsP : List ConstantVal) (k : Nat) {s s' : σ}
      {L : List CInfoH},
      StateOK s → dShape (IndCtx.store s) p = some pP →
      ds.mapM (Store.decCV (IndCtx.store s)) = some dsP →
      ((ds.zipIdx k).mapM (fun (cv, i) => do
          pure (CInfoH.indInfo cv (← Ind.blockCapsAt p i isRec))) : AM σ (List CInfoH))
        s = .ok (L, s') →
      PStep s s' ∧ (IndCtx.store s') = (IndCtx.store s) ∧ denoteCIList (IndCtx.store s') L =
        some ((dsP.zipIdx k).map fun (cv, i) => ConstantInfo.indInfo cv (ConLeche.blockCapsAt pP i isRec))
  | [], dsP, k, s, s', L, hok, _, hds, hrun => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hds
    subst hds
    simp only [List.zipIdx_nil, List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl, by simp only [List.zipIdx_nil, List.map_nil, denoteCIList]⟩
  | d :: ds, dsP, k, s, s', L, hok, hp, hds, hrun => by
    obtain ⟨dP, dsP', rfl, hd, hds'⟩ := mapM_option_cons_inv hds
    simp only [List.zipIdx_cons, List.mapM_cons] at hrun
    obtain ⟨ci, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨caps, s2, k2, z2⟩ := AM.bind_ok k1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    obtain ⟨q1, e1, hcaps⟩ := blockCapsAt_run hok hp k2
    obtain ⟨cis, s3, k3, z3⟩ := AM.bind_ok z1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
    obtain ⟨q2, e2, hL⟩ := blockFormers_go_run ds dsP' (k + 1) q1.ok
      (dShape_ext q1.ext _ _ hp) (dExt_denoteCV.list q1.ext _ _ hds') k3
    refine ⟨q1.trans q2, by rw [e2, e1], ?_⟩
    simp only [List.zipIdx_cons, List.map_cons, denoteCIList, Store.decCI,
      decCV_ext (q1.ext.trans q2.ext) hd, decCaps_ext q2.ext hcaps, hL, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]

theorem declared_denote {st : Store} :
    ∀ {ms : List Ind.MemberShape} {msP : List ConLeche.MemberShape},
      ms.mapM (dMember st) = some msP →
      (ms.map (·.declared)).mapM (Store.decCV st) = some (msP.map (·.declared))
  | [], msP, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp only [List.map_nil, List.mapM_nil, Option.pure_def]
  | m :: ms, msP, h => by
    obtain ⟨mP, msP', rfl, hm, hms⟩ := mapM_option_cons_inv h
    exact mapM_option_cons (dMember_inv hm).2.2.2 (declared_denote hms)

theorem blockFormers_run {s s' : σ} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    {isRec : Bool} {L : List CInfoH} (hok : StateOK s)
    (hp : dShape (IndCtx.store s) p = some pP)
    (hrun : Ind.blockFormers p isRec s = .ok (L, s')) :
    PStep s s' ∧ (IndCtx.store s') = (IndCtx.store s) ∧
      denoteCIList (IndCtx.store s') L = some (ConLeche.blockFormers pP isRec) := by
  obtain ⟨hms, -, -, -, -, -, -⟩ := dShape_inv hp
  simp only [Ind.blockFormers] at hrun
  exact blockFormers_go_run _ _ 0 hok hp (declared_denote hms) hrun

theorem denoteCIList_append {st : Store} :
    ∀ {a : List CInfoH} {as : List ConstantInfo} {b : List CInfoH}
      {bs : List ConstantInfo},
      denoteCIList st a = some as → denoteCIList st b = some bs →
      denoteCIList st (a ++ b) = some (as ++ bs)
  | [], as, b, bs, ha, hb => by
    simp only [denoteCIList, Option.some.injEq] at ha
    subst ha; simpa using hb
  | x :: xs, as, b, bs, ha, hb => by
    simp only [denoteCIList] at ha
    split at ha
    · rename_i y ys hy hys
      obtain rfl := (Option.some.inj ha).symm
      simp only [List.cons_append, denoteCIList, hy, denoteCIList_append hys hb]
    · exact nomatch ha

theorem ctorInfos_denote {st : Store} (nP : Nat) {T : Handle} {TP : ConLeche.Name}
    (hT : Store.decodeN st T = some TP) :
    ∀ (cs : List (CValH × Nat)) (csP : List (ConstantVal × Nat)),
      dCtors st cs = some csP →
      denoteCIList st (cs.map fun c => CInfoH.ctorInfo c.1 nP c.2 T)
        = some (csP.map fun c => ConstantInfo.ctorInfo c.1 nP c.2 TP)
  | [], csP, h => by
    simp only [dCtors, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp only [List.map_nil, denoteCIList]
  | c :: cs, csP, h => by
    obtain ⟨cP, csP', rfl, hc, hcs⟩ := mapM_option_cons_inv h
    simp only [dCtor, Option.map_eq_some_iff] at hc
    obtain ⟨cv, hcv, rfl⟩ := hc
    simp only [List.map_cons, denoteCIList, Store.decCI, hcv, hT,
      ctorInfos_denote nP hT cs csP' hcs, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

@[expose] def dGroup (st : Store) (g : Handle × List (CValH × Nat)) :
    Option (ConLeche.Name × List (ConstantVal × Nat)) :=
  match Store.decodeN st g.1, dCtors st g.2 with
  | some n, some cs => some (n, cs)
  | _, _ => none

theorem ctorGroups_denote {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    (hp : dShape st p = some pP) : p.ctorGroups.mapM (dGroup st) = some pP.ctorGroups := by
  obtain ⟨hms, -⟩ := dShape_inv hp
  simp only [Ind.BlockShape.ctorGroups, ConLeche.BlockShape.ctorGroups]
  generalize pP.members = ys at hms ⊢
  generalize p.members = xs at hms
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hms
    subst hms
    simp only [List.map_nil, List.mapM_nil, Option.pure_def]
  | cons x xs ih =>
    obtain ⟨y, ys', rfl, hy, hys⟩ := mapM_option_cons_inv hms
    obtain ⟨hcv, -, hcs, -⟩ := dMember_inv hy
    simp only [List.map_cons]
    refine mapM_option_cons ?_ (ih ys' hys)
    simp only [dGroup, denoteCV_name_in' hcv, hcs]

theorem groupInfos_denote {st : Store} (nP : Nat) :
    ∀ (gs : List (Handle × List (CValH × Nat)))
      (gsP : List (ConLeche.Name × List (ConstantVal × Nat))),
      gs.mapM (dGroup st) = some gsP →
      denoteCIList st
          (gs.flatMap fun g => g.2.map fun c => CInfoH.ctorInfo c.1 nP c.2 g.1)
        = some (gsP.flatMap fun g => g.2.map fun c => ConstantInfo.ctorInfo c.1 nP c.2 g.1)
  | [], gsP, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp only [List.flatMap_nil, denoteCIList]
  | g :: gs, gsP, h => by
    obtain ⟨gP, gsP', rfl, hg, hgs⟩ := mapM_option_cons_inv h
    obtain ⟨T, cs⟩ := g
    simp only [dGroup] at hg
    cases hT : Store.decodeN st T with
    | none => rw [hT] at hg; simp at hg
    | some TP =>
    cases hcs : dCtors st cs with
    | none => rw [hT, hcs] at hg; simp at hg
    | some csP =>
    rw [hT, hcs] at hg
    obtain rfl := (Option.some.inj hg).symm
    simp only [List.flatMap_cons]
    exact denoteCIList_append (ctorInfos_denote nP hT cs csP hcs) (groupInfos_denote nP gs gsP' hgs)

theorem blockCtors_denote {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    (hp : dShape st p = some pP) :
    denoteCIList st (Ind.blockCtors p) = some (ConLeche.blockCtors pP) := by
  obtain ⟨-, -, hnP, -, -, -, -⟩ := dShape_inv hp
  simp only [Ind.blockCtors, ConLeche.blockCtors, hnP]
  exact groupInfos_denote _ _ _ (ctorGroups_denote hp)

/-! ## The recursors -/

theorem exprDropVars_run : ∀ (n : Nat) {s s' : σ} {e r : Handle} {eP : Expr},
    StateOK s → Store.decodeE (IndCtx.store s) e = some eP →
    Ind.exprDropVars n e s = .ok (r, s') →
    PStep s s' ∧
      Store.decodeE (IndCtx.store s') r = some (ConLeche.Expr.dropVars n eP)
  | 0, s, s', e, r, eP, hok, he, hrun => by
    simp only [Ind.exprDropVars] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, by rw [ConLeche.Expr.dropVars]; exact he⟩
  | n + 1, s, s', e, r, eP, hok, he, hrun => by
    simp only [Ind.exprDropVars] at hrun
    obtain ⟨z, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hz⟩ := zeroLevel_run_in' hok k1
    obtain ⟨s0, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hs0⟩ := internSortE_run_in' p1.ok hz k2
    obtain ⟨e', s₃, k3, z3⟩ := AM.bind_ok z2
    have p12 := p1.trans p2
    obtain ⟨p3, he3⟩ := instantiate1Fast_run_in' p2.ok (decodeE_ext p12.ext he) hs0 k3
    obtain ⟨p4, hr⟩ := exprDropVars_run n p3.ok he3 z3
    exact ⟨(p12.trans p3).trans p4, by rw [ConLeche.Expr.dropVars]; exact hr⟩

theorem dropVarsList_run (n : Nat) : ∀ (as : List Handle) (asP : List Expr) {s s' : σ}
    {rs : List Handle}, StateOK s → denoteEList (IndCtx.store s) as = some asP →
    as.mapM (Ind.exprDropVars n) s = .ok (rs, s') →
    PStep s s' ∧
      denoteEList (IndCtx.store s') rs = some (asP.map (ConLeche.Expr.dropVars n))
  | [], asP, s, s', rs, hok, ha, hrun => by
    simp only [denoteEList, Option.some.injEq] at ha
    subst ha
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, by simp only [List.map_nil, denoteEList]⟩
  | a :: as, asP, s, s', rs, hok, ha, hrun => by
    obtain ⟨x, xs, h1, h2, rfl⟩ := denoteEList_cons_inv_in' ha
    simp only [List.mapM_cons] at hrun
    obtain ⟨b, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hb⟩ := exprDropVars_run n hok h1 k1
    obtain ⟨bs, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hbs⟩ := dropVarsList_run n as xs p1.ok (denoteEList_ext_in' p1.ext h2) k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1.trans p2, ?_⟩
    simp only [List.map_cons]
    exact denoteEList_cons_in' (decodeE_ext p2.ext hb) hbs

theorem recFire_run {s s' : σ} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    {rc : Ind.RecShape} {rcP : ConLeche.RecShape} {f : RecRuleFireH}
    (hok : StateOK s) (hp : dShape (IndCtx.store s) p = some pP)
    (hrc : dRec (IndCtx.store s) rc = some rcP) (hrun : Ind.recFire p rc s = .ok (f, s')) :
    PStep s s' ∧
      Store.decFire (IndCtx.store s') f = some (ConLeche.recFire pP rcP) := by
  have hk := BlockShape.k_spec hp
  obtain ⟨hcv, hrP, hmI, htgt, -, -⟩ := dRec_inv hrc
  unfold Ind.recFire at hrun
  by_cases ht : rc.tgt < p.k
  · rw [ite_eq_left ht] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨PStep.refl hok, ?_⟩
    have ht' : rcP.tgt < pP.k := by rw [← htgt, ← hk]; exact ht
    rw [ConLeche.recFire, ite_eq_left ht']
    simp only [Store.decFire]
  have ht' : ¬ rcP.tgt < pP.k := by rw [← htgt, ← hk]; exact ht
  rw [ite_eq_right ht] at hrun
  obtain ⟨o, s₁, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hn, hs⟩ := stripPis_run_in' rc.mI hok (denoteCV_type_in' hcv) k1
  rw [hmI] at hn hs
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    refine ⟨PStep.refl hok, ?_⟩
    rw [ConLeche.recFire, ite_eq_right ht', hn rfl]
    simp only [Store.decFire]
  | some q =>
  obtain ⟨bs, b⟩ := q
  obtain ⟨bsP, bP, hsp, hb⟩ := hs bs b rfl
  dsimp only at z1
  obtain ⟨t, s₂, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨rfl, w, hw, rfl⟩ := tagOf_run_in' k2
  split at z2
  · rename_i htag
    obtain ⟨o2, s₃, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨rfl, ho2⟩ := viewBind_run_in' k3
    cases w <;> simp only [tagN_in', beq_self_eq_true] at htag
    all_goals first
      | (exact absurd htag (by decide))
      | skip
    rename_i dom body
    rw [hw] at ho2
    subst ho2
    obtain ⟨domP, bodyP, rfl, hdom, -⟩ := decV_forallE_in' hok.wf hw hb
    dsimp only at z3
    obtain ⟨hd, s₄, k4, z4⟩ := AM.bind_ok z3
    obtain ⟨rfl, hhd⟩ := getAppFn_run_in' _ hok hdom k4
    obtain ⟨t2, s₅, k5, z5⟩ := AM.bind_ok z4
    obtain ⟨rfl, w2, hw2, rfl⟩ := tagOf_run_in' k5
    split at z5
    · rename_i htag2
      obtain ⟨o4, s₆, k6, z6⟩ := AM.bind_ok z5
      obtain ⟨rfl, ho4⟩ := viewConst_run_in' k6
      cases w2 <;> simp only [tagN_in', beq_self_eq_true] at htag2
      all_goals first
        | (exact absurd htag2 (by decide))
        | skip
      rename_i cn us
      rw [hw2] at ho4
      subst ho4
      obtain ⟨nm, ls, hgf, -, hus⟩ := decV_const_in' hok.wf hw2 hhd
      dsimp only at z6
      obtain ⟨lvls, s₇, k7, z7⟩ := AM.bind_ok z6
      obtain ⟨rfl, hlv⟩ := viewLs_run_in' k7
      have hls := decLs_of_decodeLs_in' hlv hus
      obtain ⟨args, s₈, k8, z8⟩ := AM.bind_ok z7
      obtain ⟨rfl, hargs⟩ := getAppArgs_run_in' _ hok hdom k8
      have hlen : args.length = domP.getAppArgs.length := denoteEList_len_in' hargs
      obtain ⟨ps, s₉, k9, z9⟩ := AM.bind_ok z8
      obtain ⟨p9, hps⟩ := dropVarsList_run (rc.mI - rc.rP) _ _ hok
        (denoteEList_take_in' hargs (args.length - (rc.mI - rc.rP))) k9
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z9
      refine ⟨p9, ?_⟩
      rw [ConLeche.recFire, ite_eq_right ht', hsp]
      dsimp only
      rw [hgf]
      dsimp only
      rw [← hlen, ← hmI, ← hrP]
      simp only [Store.decFire, decLs_ext p9.ext hls, decEs_eq_in', hps, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
    · rename_i htag2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z5
      refine ⟨PStep.refl hok, ?_⟩
      rw [ConLeche.recFire, ite_eq_right ht', hsp]
      dsimp only
      split
      · rename_i a b hc
        rw [hc] at hhd
        obtain ⟨nh, ush, hv, -⟩ := decodeE_const_inv hhd
        rw [hv] at hw2
        cases Option.some.inj hw2
        exact absurd rfl htag2
      · simp only [Store.decFire]
  · rename_i htag
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨PStep.refl hok, ?_⟩
    rw [ConLeche.recFire, ite_eq_right ht', hsp]
    dsimp only
    split
    · rename_i x dom body hc
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
      obtain ⟨f', a', hv, -⟩ := decodeE_forallE_inv hb
      rw [hv] at hw
      cases Option.some.inj hw
      exact absurd rfl htag
    · simp only [Store.decFire]

theorem rulesFire_denote {st : Store} {f : RecRuleFireH} {fP : RecRuleFire}
    (hf : Store.decFire st f = some fP) :
    ∀ (rs : List RecRuleH) (rsP : List RecRule), denoteRules st rs = some rsP →
      denoteRules st (rs.map ({ · with fire := f }))
        = some (rsP.map ({ · with fire := fP }))
  | [], rsP, h => by
    simp only [denoteRules, Option.some.injEq] at h
    subst h
    simp only [List.map_nil, denoteRules]
  | r :: rs, rsP, h => by
    simp only [denoteRules] at h
    cases hx : Store.decRule st r with
    | none => rw [hx] at h; exact nomatch h
    | some x =>
    cases hxs : denoteRules st rs with
    | none => rw [hx, hxs] at h; exact nomatch h
    | some xs =>
    rw [hx, hxs] at h
    obtain rfl := (Option.some.inj h).symm
    simp only [Store.decRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨c, hc, f', hf', rhs, hr, rfl⟩ := hx
    simp only [List.map_cons, denoteRules, Store.decRule, hc, hf, hr,
      rulesFire_denote hf rs xs hxs, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem blockRecs_run {p : Ind.BlockShape} {pP : ConLeche.BlockShape} :
    ∀ (rs : List Ind.RecShape) (rsP : List ConLeche.RecShape) {s s' : σ}
      {L : List CInfoH}, StateOK s → dShape (IndCtx.store s) p = some pP →
      rs.mapM (dRec (IndCtx.store s)) = some rsP → Ind.blockRecs p rs s = .ok (L, s') →
      PStep s s' ∧
        denoteCIList (IndCtx.store s') L = some (ConLeche.blockRecs pP rsP)
  | [], rsP, s, s', L, hok, _, hrs, hrun => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hrs
    subst hrs
    simp only [Ind.blockRecs] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, by simp only [ConLeche.blockRecs, denoteCIList]⟩
  | rc :: rs, rsP, s, s', L, hok, hp, hrs, hrun => by
    obtain ⟨rcP, rsP', rfl, hrc, hrs'⟩ := mapM_option_cons_inv hrs
    simp only [Ind.blockRecs] at hrun
    obtain ⟨f, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hf⟩ := recFire_run hok hp hrc k1
    obtain ⟨L', s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hL'⟩ := blockRecs_run rs rsP' p1.ok
      (dShape_ext p1.ext _ _ hp) (dRec_ext.list p1.ext _ _ hrs') k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1.trans p2, ?_⟩
    obtain ⟨hcv, hrP, hmI, -, hrules, hk⟩ := dRec_inv hrc
    have x := p1.ext.trans p2.ext
    have hru := rulesFire_denote (decFire_ext p2.ext hf) _ _ (denoteRules_ext_in' x hrules)
    rw [denoteRules_eq_mapM] at hru
    simp only [ConLeche.blockRecs, denoteCIList, Store.decCI,
      decCV_ext x hcv, hru, hL', hrP, hmI, hk, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]

/-! ## The projection tables -/

theorem structCtor?_denote {st : Store} {m : Ind.MemberShape} {mP : ConLeche.MemberShape}
    (hm : dMember st m = some mP) :
    ROp (fun cP st c => dCtor st c = some cP) mP.structCtor? st m.structCtor? := by
  obtain ⟨-, hnI, hcs, -⟩ := dMember_inv hm
  simp only [Ind.MemberShape.structCtor?, ConLeche.MemberShape.structCtor?, hnI]
  cases hc : m.ctors with
  | nil =>
    rw [hc] at hcs
    simp only [dCtors, List.mapM_nil, Option.pure_def, Option.some.injEq] at hcs
    rw [← hcs]
    simp only [ROp]
  | cons c rest =>
    rw [hc] at hcs
    obtain ⟨cP, restP, hcsP, hcP, hrestP⟩ := mapM_option_cons_inv hcs
    rw [hcsP]
    cases rest with
    | cons c' rest' =>
      obtain ⟨cP', restP', rfl, -, -⟩ := mapM_option_cons_inv hrestP
      simp only [ROp]
    | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hrestP
      subst hrestP
      dsimp only
      by_cases h0 : (mP.nIdx == 0) = true
      · simp only [h0, ite_true]; exact ⟨cP, rfl, hcP⟩
      · simp only [h0, Bool.false_eq_true, ite_false, ROp]

@[expose] def RTables (q : List ProjTable) (st : Store) (Q : List ProjTableH) : Prop :=
  denoteProjTableList st Q = some q ∧ ∀ t ∈ Q, IProjTableOK t

theorem blockTables_run {p : Ind.BlockShape} {pP : ConLeche.BlockShape} :
    ∀ (ms : List Ind.MemberShape) (msP : List ConLeche.MemberShape) {s s' : σ}
      {Q : Option (List ProjTableH)}, StateOK s → dShape (IndCtx.store s) p = some pP →
      ms.mapM (dMember (IndCtx.store s)) = some msP → Ind.blockTables p ms s = .ok (Q, s') →
      PStep s s' ∧
        ROp RTables (ConLeche.blockTables pP msP) (IndCtx.store s') Q
  | [], msP, s, s', Q, hok, _, hms, hrun => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hms
    subst hms
    simp only [Ind.blockTables] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, [], by simp only [ConLeche.blockTables],
      by simp only [denoteProjTableList], fun _ h => nomatch h⟩
  | m :: ms, msP, s, s', Q, hok, hp, hms, hrun => by
    obtain ⟨mP, msP', rfl, hm, hms'⟩ := mapM_option_cons_inv hms
    have hsc := structCtor?_denote hm
    obtain ⟨-, -, hnP, -, -, -, -⟩ := dShape_inv hp
    have hdecl := (dMember_inv hm).2.2.2
    simp only [Ind.blockTables] at hrun
    simp only [ConLeche.blockTables]
    cases hc : m.structCtor? with
    | none =>
      rw [hc] at hrun hsc
      simp only [ROp] at hsc
      rw [hsc]
      exact blockTables_run ms msP' hok hp hms' hrun
    | some c =>
      rw [hc] at hrun hsc
      obtain ⟨cP, hcP, hdc⟩ := hsc
      rw [hcP]
      simp only [dCtor, Option.map_eq_some_iff] at hdc
      obtain ⟨cv, hcv, rfl⟩ := hdc
      dsimp only at hrun ⊢
      obtain ⟨o, s₁, k1, z1⟩ := AM.bind_ok hrun
      obtain ⟨p1, ho⟩ := structProjBodies_spec m.declared.name mP.declared.name p.nP c.2
        c.1.type cv.type s s₁ o hok ⟨denoteCV_name_in' hdecl, denoteCV_type_in' hcv⟩ k1
      rw [hnP] at ho
      cases o with
      | none =>
        simp only [ROp] at ho
        rw [ho]
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
        exact ⟨p1, by simp only [Option.bind_none, ROp]⟩
      | some bodies =>
        obtain ⟨bodiesP, hbP, hbodies⟩ := ho
        rw [hbP]
        simp only [Option.bind_some]
        dsimp only at z1
        obtain ⟨Q', s₂, k2, z2⟩ := AM.bind_ok z1
        obtain ⟨p2, hQ'⟩ := blockTables_run ms msP' p1.ok (dShape_ext p1.ext _ _ hp)
          (dMember_ext.list p1.ext _ _ hms') k2
        have hsz : bodies.size = c.2 := by
          have hsz := (ConLeche.structProjBodies_spec hbP).1
          have hl := ConLeche.option_mapM_length hbodies
          simp only [Array.length_toList] at hl
          omega
        cases Q' with
        | none =>
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
          simp only [ROp] at hQ'
          refine ⟨p1.trans p2, ?_⟩
          simp only [Option.map_none, ROp, hQ']
        | some q =>
          obtain ⟨qP, hqP, hq, hokq⟩ := hQ'
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
          refine ⟨p1.trans p2, _, by rw [hqP]; rfl, ?_, ?_⟩
          · have x := p1.ext.trans p2.ext
            have hb2 : bodies.toList.mapM (IndCtx.store s').decodeE = some bodiesP.toList :=
              mapM_some_mono_in' (fun _ _ h => decodeE_ext p2.ext h) hbodies
            have hlps : (IndCtx.store s').decNs p.lps = some pP.lps := by
              rw [decNs_eq_in']; exact denoteNList_ext_in' x (BlockShape.lps_spec hp)
            simp only [denoteProjTableList, Store.decPT,
              decodeN_ext x (denoteCV_name_in' hdecl), hlps,
              decodeN_ext x (denoteCV_name_in' hcv), hb2, hq, hnP, Option.bind_eq_bind,
              Option.bind_some, Option.pure_def, Array.toArray_toList]
          · intro t ht
            rcases List.mem_cons.1 ht with rfl | ht
            · exact ⟨hsz⟩
            · exact hokq t ht

/-! ## The block's constants -/

theorem blockConstants_run {s s' : σ} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    {L : List CInfoH} (hok : StateOK s)
    (hp : dShape (IndCtx.store s) p = some pP) (hrun : Ind.blockConstants p s = .ok (L, s')) :
    PStep s s' ∧
      denoteCIList (IndCtx.store s') L = some (ConLeche.blockConstants pP) := by
  simp only [Ind.blockConstants] at hrun
  obtain ⟨isRec, s₁, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hr⟩ := blockIsRec_spec p pP s s₁ isRec hok hp k1
  simp only [RV] at hr
  subst hr
  have hp1 := dShape_ext p1.ext _ _ hp
  obtain ⟨F, sF, kF, zF⟩ := AM.bind_ok z1
  obtain ⟨pF, eF, hF⟩ := blockFormers_run p1.ok hp1 kF
  obtain ⟨R, s₂, k2, z2⟩ := AM.bind_ok zF
  have hpF := dShape_ext pF.ext _ _ hp1
  obtain ⟨-, hrs, -, -, -, -, -⟩ := dShape_inv hpF
  obtain ⟨p2, hR⟩ := blockRecs_run p.recs pP.recs pF.ok hpF hrs k2
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
  refine ⟨(p1.trans pF).trans p2, ?_⟩
  have hp2 := dShape_ext p2.ext _ _ hpF
  rw [denoteCIList_append (denoteCIList_append (denoteCIList_ext_in' p2.ext hF)
    (blockCtors_denote hp2)) hR]
  rw [ConLeche.blockConstants]

theorem readBlock_installS {env : Env} {fe : EnvV} {nP : Nat}
    {block : List CInfoH} {b : List ConstantInfo} {s s' : σ}
    {r : Except Ind.CheckError Ind.BlockShape} (hc : CheckOK Pf env fe s)
    (hb : denoteCIList (IndCtx.store s) block = some b)
    (hrun : Ind.readBlock nP block s = .ok (r, s')) :
    PStep s s' ∧
      ROp (fun q st p => dShape st p = some q) (ConLeche.readBlock nP b).toOption (IndCtx.store s')
        r.toOption :=
  readBlock_run nP block b s s' r hc hb hrun

end ConLecheX86.Link.Ind
