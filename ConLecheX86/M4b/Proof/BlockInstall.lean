-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M4b.Proof.SumInstall
public import ConLecheX86.M4b.Proof.Install
public import ConLecheX86.M4b.Proof.RecFree
public import ConLecheX86.M4b.Proof.BlockShape
public import ConLecheX86.M4b.Proof.Positivity
public import ConLeche.Verify.Cached.BlockRunC
public import ConLeche.Verify.BridgeWfImp
public import ConLeche.Verify.IndFrame
import all Init.Data.List.Control
public import ConLecheX86.M4b.Proof.PosWalks
public import ConLecheX86.M4b.Proof.StructParts
public import ConLeche.Verify.Cached.NestPosC
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Compat
public import ConLecheX86.M3a.InstListLink
public import ConLeche.Verify.Extend.Inversions

@[expose] public section

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}

section HelpersBI

private theorem denote_ext_bi' {st st' : Store} {h : Handle} {e : Expr}
    (hd : st.decodeE h = some e) (hx : Store.Ext st st') : st'.decodeE h = some e :=
  decodeE_ext hx hd

private theorem denoteL_ext_bi' {st st' : Store} {c : Handle} {u : Level}
    (hd : st.decodeL c = some u) (hx : Store.Ext st st') : st'.decodeL c = some u :=
  decodeL_ext hx hd

private theorem denoteCV_ext_bi' {st st' : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) (hx : Store.Ext st st') : Store.decCV st' cv = some c :=
  decCV_ext hx h

private theorem denoteEList_ext_bi' {st st' : Store} (hx : Store.Ext st st') :
    ∀ (rs : List Handle) (xs : List Expr),
      denoteEList st rs = some xs → denoteEList st' rs = some xs := by
  intro rs
  induction rs with
  | nil => intro xs h; exact h
  | cons b bs ih =>
    intro xs h
    simp only [denoteEList] at h ⊢
    cases hb : st.decodeE b with
    | none => rw [hb] at h; simp at h
    | some x =>
      cases hr : denoteEList st bs with
      | none => rw [hb, hr] at h; simp at h
      | some ys =>
        rw [hb, hr] at h
        rw [decodeE_ext hx hb, ih ys hr]
        exact h

private theorem denoteNListE_ext_bi' {st st' : Store} (hx : Store.Ext st st')
    (hs : List Handle) (xs : List ConLeche.Name)
    (h : denoteNList st hs = some xs) : denoteNList st' hs = some xs := by
  induction hs generalizing xs with
  | nil => exact h
  | cons b bs ih =>
    simp only [denoteNList] at h ⊢
    cases hb : st.decodeN b with
    | none => rw [hb] at h; simp at h
    | some x =>
      cases hr : denoteNList st bs with
      | none => rw [hb, hr] at h; simp at h
      | some ys =>
        rw [hb, hr] at h
        rw [decodeN_ext hx hb, ih ys hr]
        exact h

/-- a program that first reads the store. -/
private theorem getStore_bind_bi' {α : Type} (f : Store → AM σ α) (s : σ) :
    ((getStore : AM σ Store) >>= f) s = f (IndCtx.store s) s := rfl

/-- the kind of an expression node (`tagOf`'s answer). -/
private def tagN_bi' : NodeE → ETag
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

private theorem tagOf_run_bi' {h : Handle} {s s' : σ} {t : ETag}
    (hrun : (tagOf h : AM σ ETag) s = .ok (t, s')) :
    s' = s ∧ ∃ v, (IndCtx.store s).viewE? h = some v ∧ t = tagN_bi' v := by
  unfold tagOf at hrun
  rw [getStore_bind_bi'] at hrun
  revert hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some v =>
    cases v <;> intro hrun <;> obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun <;> exact ⟨rfl, _, rfl, rfl⟩

private theorem viewFVarTy_run_bi' {h : Handle} {s s' : σ} {o : Option Handle}
    (hrun : (viewFVarTy h : AM σ (Option Handle)) s = .ok (o, s')) :
    s' = s ∧ ∀ t, o = some t → ∃ i, (IndCtx.store s).viewE? h = some (.fvar i t) := by
  unfold viewFVarTy at hrun
  rw [getStore_bind_bi'] at hrun
  revert hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hrun; obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, fun _ h => nomatch h⟩
  | some v =>
    cases v <;> intro hrun <;> obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun <;>
      exact ⟨rfl, fun _ h => by cases h <;> exact ⟨_, rfl⟩⟩

private theorem viewBind_run_bi' {h : Handle} {s s' : σ} {o : Option (Handle × Handle)}
    (hrun : (viewBind h : AM σ (Option (Handle × Handle))) s = .ok (o, s')) :
    s' = s ∧ ∀ t b, o = some (t, b) → ((IndCtx.store s).viewE? h = some (.lam t b) ∨
      (IndCtx.store s).viewE? h = some (.forallE t b)) := by
  unfold viewBind at hrun
  rw [getStore_bind_bi'] at hrun
  revert hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hrun; obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, fun _ _ h => nomatch h⟩
  | some v =>
    cases v <;> intro hrun <;> obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun <;>
      exact ⟨rfl, fun _ _ h => by cases h <;> simp⟩

private theorem failDanglingE_ok_bi' {α : Type} {r : α} {s s' : σ}
    (h : (failDanglingE : AM σ α) s = .ok (r, s')) : False := AM.fail_ok h

private theorem decE_fvar_bi' {st : Store} (hwf : st.WF) {h t : Handle} {i : Nat} {e : Expr}
    (hv : st.viewE? h = some (.fvar i t)) (hd : st.decodeE h = some e) :
    ∃ et, e = .fvar (Store.numIn st.ctx h i) et ∧ st.decodeE t = some et := by
  rw [decodeE_of_view hwf hv] at hd
  dsimp only at hd
  cases ht : st.decodeE t with
  | none => rw [ht] at hd; simp at hd
  | some et => rw [ht] at hd; simp only [Option.map_some, Option.some.injEq] at hd; exact ⟨et, hd.symm, rfl⟩

private theorem decE_forallE_bi' {st : Store} (hwf : st.WF) {h t b : Handle} {e : Expr}
    (hv : st.viewE? h = some (.forallE t b)) (hd : st.decodeE h = some e) :
    ∃ et eb, e = .forallE et eb ∧ st.decodeE t = some et ∧ st.decodeE b = some eb := by
  rw [decodeE_of_view hwf hv] at hd
  dsimp only at hd
  obtain ⟨et, eb, h1, h2, h3⟩ := opt2_eq_some.mp hd
  exact ⟨et, eb, h3.symm, h1, h2⟩

private theorem tagN_fvar_bi' {v : NodeE} (h : tagN_bi' v = ETag.fvar) : ∃ i t, v = .fvar i t := by
  cases v <;> simp [tagN_bi'] at h ⊢

private theorem tagN_forallE_bi' {v : NodeE} (h : tagN_bi' v = ETag.forallE) : ∃ t b, v = .forallE t b := by
  cases v <;> simp [tagN_bi'] at h ⊢

private theorem fvarTypeD_run_bi' {s₀ s' : σ} {h r : Handle} {hP : Expr}
    (hok : StateOK s₀) (hd : (IndCtx.store s₀).decodeE h = some hP)
    (hrun : (fvarTypeD h : AM σ Handle) s₀ = .ok (r, s')) :
    s' = s₀ ∧ (IndCtx.store s₀).decodeE r = some hP.fvarTypeD := by
  unfold fvarTypeD at hrun
  obtain ⟨t, s₁, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_bi' k1
  rcases AM.ite_ok z1 with ⟨htg, z2⟩ | ⟨htg, z2⟩
  · obtain ⟨i, ty, rfl⟩ := tagN_fvar_bi' (by simpa using htg)
    obtain ⟨o, s₂, k2, z3⟩ := AM.bind_ok z2
    obtain ⟨rfl, ho⟩ := viewFVarTy_run_bi' k2
    cases o with
    | none => exact absurd z3 (fun h => failDanglingE_ok_bi' h)
    | some ty' =>
      obtain ⟨i', hv'⟩ := ho ty' rfl
      rw [hv] at hv'
      cases hv'
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
      obtain ⟨et, rfl, het⟩ := decE_fvar_bi' hok.wf hv hd
      exact ⟨rfl, het⟩
  · obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨rfl, ?_⟩
    cases hP with
    | fvar i et =>
      obtain ⟨_, _, -, hv', -⟩ := decodeE_fvar_inv hd
      rw [hv] at hv'; cases hv'; simp [tagN_bi'] at htg
    | _ => exact hd

private theorem denoteEList_snoc_bi' {st : Store} {as : List Handle} {a : Handle} {xs : List Expr} {x : Expr}
    (h1 : denoteEList st as = some xs) (h2 : st.decodeE a = some x) :
    denoteEList st (as ++ [a]) = some (xs ++ [x]) := by
  induction as generalizing xs with
  | nil =>
    simp only [denoteEList, Option.some.injEq] at h1
    subst h1
    simp [denoteEList, h2]
  | cons b bs ih =>
    simp only [denoteEList] at h1
    cases hb : st.decodeE b with
    | none => rw [hb] at h1; simp at h1
    | some y =>
      cases hr : denoteEList st bs with
      | none => rw [hb, hr] at h1; simp at h1
      | some ys =>
        rw [hb, hr] at h1
        obtain rfl := (Option.some.inj h1).symm
        simp only [List.cons_append, denoteEList, hb, ih hr, List.cons_append]

private theorem stripPis_some_bi' : ∀ {k : Nat} {s₀ s' : σ} {c : Handle} {cP : Expr}
    {bs : List Handle} {b : Handle}, StateOK s₀ →
    (IndCtx.store s₀).decodeE c = some cP →
    (stripPis k c : AM σ (Option (List Handle × Handle))) s₀ = .ok (some (bs, b), s') →
    s' = s₀ ∧ ∃ xs x, cP.stripPis k = some (xs, x) ∧ denoteEList (IndCtx.store s₀) bs = some xs ∧
      (IndCtx.store s₀).decodeE b = some x
  | 0, s₀, s', c, cP, bs, b, _, hd, hrun => by
    unfold stripPis at hrun
    obtain ⟨he, rfl⟩ := AM.pure_ok hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, [], cP, rfl, rfl, hd⟩
  | k + 1, s₀, s', c, cP, bs, b, hok, hd, hrun => by
    unfold stripPis at hrun
    obtain ⟨t, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_bi' k1
    rcases AM.ite_ok z1 with ⟨htg, z2⟩ | ⟨htg, z2⟩
    · obtain ⟨ty, bd, rfl⟩ := tagN_forallE_bi' (by simpa using htg)
      obtain ⟨o, s₂, k2, z3⟩ := AM.bind_ok z2
      obtain ⟨rfl, ho⟩ := viewBind_run_bi' k2
      cases o with
      | none => exact absurd z3 (fun h => failDanglingE_ok_bi' h)
      | some p =>
        obtain ⟨ty', bd'⟩ := p
        have hv' := ho ty' bd' rfl
        rw [hv] at hv'
        rcases hv' with hv' | hv' <;> cases hv'
        obtain ⟨et, eb, rfl, het, heb⟩ := decE_forallE_bi' hok.wf hv hd
        obtain ⟨q, s₃, k3, z4⟩ := AM.bind_ok z3
        cases q with
        | none => obtain ⟨he, -⟩ := AM.pure_ok z4; exact nomatch he
        | some q =>
          obtain ⟨he, rfl⟩ := AM.pure_ok z4
          simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨rfl, xs, x, h1, h2, h3⟩ := stripPis_some_bi' hok heb k3
          refine ⟨rfl, et :: xs, x, ?_, ?_, h3⟩
          · simp [Expr.stripPis, h1]
          · simp [denoteEList, het, h2]
    · obtain ⟨he, -⟩ := AM.pure_ok z2; exact nomatch he

/-- **An intern, as a run**: a pure-grade step (the store grows, M2's `intern_grows`, and the core's
invariant is kept at every view, `ISpec.grow`), and the store's own intern answered. -/
private theorem intern_run_bi' {v : Node} {s s' : σ} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : (intern v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern v = some (h, IndCtx.store s') := by
  unfold intern at hrun
  rw [getStore_bind_bi'] at hrun
  revert hrun
  cases hi : (IndCtx.store s).intern v with
  | none => intro hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some p =>
    obtain ⟨h', st'⟩ := p
    intro hrun
    obtain ⟨u, s₁, k1, z1⟩ := AM.bind_ok hrun
    have e1 : s₁ = IndCtx.setStore s st' := AM.modify_ok k1
    subst e1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    have hst : IndCtx.store (IndCtx.setStore s st') = st' := (hI (σ := σ)).store_set s st'
    obtain ⟨hwf', hx, -⟩ := intern_spec hok.wf hk hi
    have hg := Link.Kept.intern_grows hok.wf hk hi
    refine ⟨⟨⟨by rw [hst]; exact hwf', by rw [hst]; exact hx.ctx.trans hok.ctx⟩, by rw [hst]; exact hx, fun P env V hk' => ?_⟩, by rw [hst]⟩
    exact (hI (σ := σ)).grow hk' hg hwf'

private theorem zeroLevel_run_bi' {s s' : σ} {z : Handle} (hok : StateOK s)
    (hrun : (zeroLevel : AM σ Handle) s = .ok (z, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeL z = some .zero := by
  obtain ⟨p, hi⟩ := intern_run_bi' (v := .l .zero) hok trivial hrun
  exact ⟨p, (mkLZero_spec hok.wf hi).2.2⟩

private theorem denoteCV_type_bi' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) : st.decodeE cv.type = some c.type := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨n, -, ls, -, t, ht, rfl⟩ := h
  exact ht

/-- con-ron `ExprOps.denoteEList_getElem?`: a denoted list at an index. -/
private theorem denoteEList_getElem?_bi' {st : Store} : ∀ {xs : List Handle} {xsP : List Expr},
    denoteEList st xs = some xsP → ∀ {j : Nat} {x : Handle}, xs[j]? = some x →
    ∃ xP, xsP[j]? = some xP ∧ st.decodeE x = some xP
  | [], _, _, j, x, hx => by simp at hx
  | y :: ys, xsP, h, j, x, hx => by
    simp only [denoteEList] at h
    cases hy : st.decodeE y with
    | none => rw [hy] at h; simp at h
    | some yP =>
      cases hr : denoteEList st ys with
      | none => rw [hy, hr] at h; simp at h
      | some rest =>
        rw [hy, hr] at h
        obtain rfl := (Option.some.inj h).symm
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx; exact ⟨yP, rfl, hy⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at hx ⊢
          exact denoteEList_getElem?_bi' hr hx

section CoreBI

variable {env : Env} {fe : EnvV}

private theorem lvlEq_crun_bi' {s s' : σ} {u v : Handle} {uP vP : Level} {r : Option Bool}
    (hok : CheckOK Pf env fe s) (hu : (IndCtx.store s).decodeL u = some uP)
    (hv : (IndCtx.store s).decodeL v = some vP)
    (hrun : (lvlEq? u v : AM σ (Option Bool)) s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ r = some (Level.isEquiv uP vP) := by
  obtain ⟨hk', hx, hr⟩ := (hI (σ := σ)).isEquivL hok.kok hu hv hrun
  exact ⟨⟨⟨⟨(hI (σ := σ)).wf hk', (hI (σ := σ)).ctx hk'⟩, hk', hok.ext⟩, hx⟩, hr⟩

private theorem checkConstantVal_crun_bi' {μ : CheckMode} {s s' : σ} {cv : CValH} {c : ConstantVal}
    {aO aR aS : Bool} (henv : EnvWF env)
    (hok : CheckOK Pf env fe s) (hc : (IndCtx.store s).decCV cv = some c)
    (hrun : (Ind.checkConstantVal μ fe cv aO aR aS : AM σ Unit) s = .ok ((), s')) :
    CoreStep Pf env fe s s' ∧
      ConLeche.checkConstantVal (pureOps .verified) env c aO aR aS = .ok () ∧ resolves env c.type = true := by
  obtain ⟨hk', hx, hr⟩ := (hI (σ := σ)).ccv henv hok.kok hc hrun
  exact ⟨⟨⟨⟨(hI (σ := σ)).wf hk', (hI (σ := σ)).ctx hk'⟩, hk', hok.ext⟩, hx⟩, hr⟩

end CoreBI

private theorem internSortE_run_bi' {s s' : σ} {u : Handle} {uP : Level} {h : Handle}
    (hok : StateOK s) (hu : (IndCtx.store s).decodeL u = some uP)
    (hrun : (internE (.sort u) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.sort uP) := by
  obtain ⟨hs, hi⟩ := intern_run_bi' (v := .e (.sort u)) hok
    (by simp only [Store.KidsOK, hu, Option.isSome_some]) hrun
  exact ⟨hs, (mkSort_spec hok.wf hu hi).2.2⟩

private theorem internFVarE_run_bi' {s s' : σ} {k : Nat} {ty : Handle} {tyP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hrun : (Ind.internFVarE k ty : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.fvar k tyP) := by
  obtain ⟨hs, hi⟩ := intern_run_bi' (v := .e (.fvar k ty)) hok
    (by simp only [Store.KidsOK, ht, Option.isSome_some]) (internFVarE_inv hrun).2
  exact ⟨hs, (mkFVar_spec hok.ctx hok.wf ht ((mkFVar_eq (internFVarE_inv hrun).1).trans hi)).2.2⟩

private theorem PStep.of_grows_bi' {s : σ} {st' : Store} (hok : StateOK s) (hwf' : st'.WF)
    (hg : Kept.Grows (IndCtx.store s) st') : PStep s (IndCtx.setStore s st') := by
  have e := (hI (σ := σ)).store_set s st'
  refine ⟨⟨?_, ?_⟩, ?_, fun P env V hk => (hI (σ := σ)).grow hk hg hwf'⟩
  · rw [e]; exact hwf'
  · rw [e]; exact hg.ext.ctx.trans hok.ctx
  · rw [e]; exact hg.ext

/-- `runStoreW` as a run. -/
private theorem runStoreW_run_bi' {α : Type} {f : Store → Option (α × Store)} {s s' : σ} {a : α}
    (hrun : (runStoreW f : AM σ α) s = .ok (a, s')) :
    ∃ st', f (IndCtx.store s) = some (a, st') ∧ s' = IndCtx.setStore s st' := by
  unfold runStoreW at hrun
  rw [getStore_bind_bi'] at hrun
  revert hrun
  cases hf : f (IndCtx.store s) with
  | none => intro h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨a', st'⟩ := p
    intro h2
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
    have e3 := AM.modify_ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨st', rfl, e3⟩

private theorem denoteEList_length_bi' {st : Store} :
    ∀ {l : List Handle} {xs : List Expr}, denoteEList st l = some xs → l.length = xs.length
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
        simp [denoteEList_length_bi' hl]

private theorem denoteEList_reverse_bi' {st : Store} :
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
        exact denoteEList_snoc_bi' (denoteEList_reverse_bi' hl) ha

private theorem argsDec_of_denote_bi' {st : Store} {l : List Handle} {xs : List Expr}
    (h : denoteEList st l = some xs) : ArgsDec st l.toArray xs.toArray := by
  refine ⟨by simp [denoteEList_length_bi' h], ?_⟩
  intro i hi hi'
  have hl : l[i]? = some l[i] := List.getElem?_eq_getElem (by simpa using hi)
  obtain ⟨xP, hx, hd⟩ := denoteEList_getElem?_bi' h hl
  have : xs[i] = xP := by
    have := List.getElem?_eq_getElem (l := xs) (by simpa using hi')
    rw [this] at hx; exact Option.some.inj hx
  simpa [this] using hd

/-- con-ron `ExprOps.instantiateListFast_run`, on the model: M3a's `instListW` at the push-order
vector's reverse (`InstLVec`). -/
private theorem instantiateListFast_run_bi' {fuel : Nat} {s s' : σ} {e r : Handle} {E : Expr}
    {vs : Array Handle} {ws : List Expr} {d : Nat}
    (hok : StateOK s) (hacc : ExprOps.InstLVec (IndCtx.store s) vs ws)
    (he : (IndCtx.store s).decodeE e = some E)
    (hrun : (instantiateListFastSh fuel e vs d : AM σ Handle) s = .ok (r, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE r = some (E.instantiateList ws d) := by
  unfold instantiateListFastSh at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run_bi' hrun
  have hrev : denoteEList (IndCtx.store s) vs.reverse.toList = some ws := by
    have h1 := denoteEList_reverse_bi' (show denoteEList (IndCtx.store s) vs.toList =
      some ws.reverse by rw [denoteEList_eq_mapM]; exact hacc)
    simpa [Array.toList_reverse] using h1
  have ha : ArgsDec (IndCtx.store s) vs.reverse ws.toArray := by
    have := argsDec_of_denote_bi' hrev
    rwa [Array.toArray_toList] at this
  obtain ⟨hwf', hg, hr⟩ := instListW_spec hok.wf he ha hf
  refine ⟨PStep.of_grows_bi' hok hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]
  simpa using hr

private theorem view_run_bi' {h : Handle} {s s' : σ} {v : NodeE}
    (hrun : (view h : AM σ NodeE) s = .ok (v, s')) :
    s' = s ∧ (IndCtx.store s).viewE? h = some v := by
  unfold view at hrun
  rw [getStore_bind_bi'] at hrun
  revert hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some w => intro hrun; obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, rfl⟩

private theorem denoteRaw_some_inv_bi' {st : Store} {fvs : List Handle} {acc : Array Handle} {e : Handle}
    {o : Option (List Expr × List Expr × Expr)}
    (h : denoteRaw st (some (fvs, acc, e)) = some o) :
    ∃ xs ws x, o = some (xs, ws, x) ∧ denoteEList st fvs = some xs ∧
      ExprOps.InstLVec st acc ws ∧ st.decodeE e = some x := by
  simp only [denoteRaw, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨xs, h1, ws, h2, x, h3, rfl⟩ := h
  refine ⟨xs, ws.reverse, x, rfl, h1, ?_, h3⟩
  unfold ExprOps.InstLVec
  rw [← denoteEList_eq_mapM, List.reverse_reverse]
  exact h2

private theorem denoteOpen_some_bi' {st : Store} {fvs : List Handle} {e : Handle}
    {xs : List Expr} {x : Expr} (h1 : denoteEList st fvs = some xs)
    (h2 : st.decodeE e = some x) : denoteOpen st (some (fvs, e)) = some (some (xs, x)) := by
  simp [denoteOpen, h1, h2]

private theorem denoteOpen_some_inv_bi' {st : Store} {fvs : List Handle} {e : Handle}
    {o : Option (List Expr × Expr)} (h : denoteOpen st (some (fvs, e)) = some o) :
    ∃ xs x, o = some (xs, x) ∧ denoteEList st fvs = some xs ∧ st.decodeE e = some x := by
  simp only [denoteOpen, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨xs, h1, x, h2, rfl⟩ := h
  exact ⟨xs, x, rfl, h1, h2⟩

private theorem openPisRawGo_run_bi' : ∀ (n : Nat) {acc : Array Handle} {ws : List Expr}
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
      rw [denoteEList_eq_mapM]; exact hacc
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨PStep.refl hok, ?_⟩
    simp [denoteRaw, denoteEList, hacc', hh, ConLeche.openPisRawGoC]
  | succ n ih =>
    intro acc ws i h hP s₀ s' r hok hacc hh hrun
    simp only [openPisRawGoSh] at hrun
    obtain ⟨t, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_bi' k1
    rcases AM.ite_ok z1 with ⟨htg, z2⟩ | ⟨htg, z2⟩
    · obtain ⟨dom, body, rfl⟩ := tagN_forallE_bi' (by simpa using htg)
      obtain ⟨w, s₂, k2, z3⟩ := AM.bind_ok z2
      obtain ⟨rfl, hw⟩ := view_run_bi' k2
      rw [hv] at hw
      cases hw
      obtain ⟨domP, bodyP, rfl, hd, hb⟩ := decE_forallE_bi' hok.wf hv hh
      dsimp only at z3
      obtain ⟨dd, s3, k3, z4⟩ := AM.bind_ok z3
      obtain ⟨p3, hdd⟩ := instantiateListFast_run_bi' hok hacc hd k3
      obtain ⟨fv, s4, k4, z5⟩ := AM.bind_ok z4
      obtain ⟨p4, hfv⟩ := internFVarE_run_bi' p3.ok hdd k4
      obtain ⟨o, s5, k5, z6⟩ := AM.bind_ok z5
      have hacc2 : ExprOps.InstLVec (IndCtx.store s4) (acc.push fv)
          (.fvar i (domP.instantiateList ws 0) :: ws) := by
        have h0 : denoteEList (IndCtx.store s4) acc.toList = some ws.reverse :=
          denoteEList_ext_bi' (p3.ext.trans p4.ext) _ _ (by rw [denoteEList_eq_mapM]; exact hacc)
        unfold ExprOps.InstLVec
        rw [← denoteEList_eq_mapM]
        simpa [Array.toList_push] using denoteEList_snoc_bi' h0 hfv
      obtain ⟨p5, ho⟩ := ih p4.ok hacc2 (decodeE_ext (p3.ext.trans p4.ext) hb) k5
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
        obtain ⟨xs, ws', x, hx, h1, h2, h3⟩ := denoteRaw_some_inv_bi' ho
        have h2' : denoteEList (IndCtx.store s5) acc'.toList = some ws'.reverse := by
          rw [denoteEList_eq_mapM]; exact h2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z6
        refine ⟨p35, ?_⟩
        rw [hx]
        simp [denoteRaw, denoteEList, decodeE_ext p5.ext hfv, h1, h2', h3]
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
      refine ⟨PStep.refl hok, ?_⟩
      cases hP with
      | forallE a b =>
        obtain ⟨_, _, hv', -⟩ := decodeE_forallE_inv hh
        rw [hv] at hv'; cases hv'; simp [tagN_bi'] at htg
      | _ => rfl

private theorem openPisAtFvarsF_run_bi' {n i : Nat} {h : Handle} {hP : Expr} {s₀ s' : σ}
    {r : Option (List Handle × Handle)} (hok : StateOK s₀)
    (hh : (IndCtx.store s₀).decodeE h = some hP)
    (hrun : (openPisAtFvarsF n h i : AM σ _) s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ denoteOpen (IndCtx.store s') r = some (ConLeche.openPisAtFvars n hP i) := by
  rw [← ConLeche.Cached.openPisAtFvarsC_eq]
  simp only [openPisAtFvarsF] at hrun
  obtain ⟨o, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, ho⟩ := openPisRawGo_run_bi' n hok
    (show ExprOps.InstLVec (IndCtx.store s₀) #[] [] from rfl) hh k1
  simp only [ConLeche.openPisAtFvarsC, ConLeche.openPisAtFvarsGoC]
  cases o with
  | some q =>
    obtain ⟨fvs, acc, e⟩ := q
    obtain ⟨xs, ws, x, hx, h1, h2, h3⟩ := denoteRaw_some_inv_bi' ho
    rw [hx]
    dsimp only at z1
    obtain ⟨b, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hb⟩ := instantiateListFast_run_bi' p1.ok h2 h3 k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1.trans p2, ?_⟩
    simp only [Expr.instantiateListC_spec]
    exact denoteOpen_some_bi' (denoteEList_ext_bi' p2.ext _ _ h1) hb
  | none =>
    have hn : ConLeche.openPisRawGoC [] n hP i = none := (Option.some.inj ho).symm
    rw [hn]
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    exact ⟨p1, rfl⟩

private theorem denoteCV_inv_bi' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) :
    st.decodeN cv.name = some c.name ∧ denoteNList st cv.levelParams = some c.levelParams ∧
      st.decodeE cv.type = some c.type := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨n, hn, ls, hls, t, ht, rfl⟩ := h
  refine ⟨hn, ?_, ht⟩
  rw [denoteNList_eq_mapM]
  exact hls

private theorem denoteCV_name_bi' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) : st.decodeN cv.name = some c.name :=
  (denoteCV_inv_bi' h).1

/-- An expression node's decode, by the node's kind (M1's `decodeE_of_view`, taken apart). -/
private theorem decodeE_view_bi' {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} {e : Expr}
    (hv : st.viewE? h = some v) (hd : st.decodeE h = some e) :
    match v with
    | .bvar i => e = .bvar i
    | .fvar idx ty => ∃ T, st.decodeE ty = some T ∧ e = .fvar (Store.numIn st.ctx h idx) T
    | .sort u => ∃ U, st.decodeL u = some U ∧ e = .sort U
    | .const n us => ∃ N Us, st.decodeN n = some N ∧ st.decodeLs us = some Us ∧ e = .const N Us
    | .app f a => ∃ F A, st.decodeE f = some F ∧ st.decodeE a = some A ∧ e = .app F A
    | .lam ty b => ∃ T B, st.decodeE ty = some T ∧ st.decodeE b = some B ∧ e = .lam T B
    | .forallE ty b => ∃ T B, st.decodeE ty = some T ∧ st.decodeE b = some B ∧ e = .forallE T B
    | .letE ty w b => ∃ T W B, st.decodeE ty = some T ∧ st.decodeE w = some W ∧
        st.decodeE b = some B ∧ e = .letE T W B
    | .natLit n => e = .lit (.natVal n)
    | .strLit x => ∃ l, IsBytesLit x l ∧ e = .lit l
    | .proj sn i x => ∃ N X, st.decodeN sn = some N ∧ st.decodeE x = some X ∧ e = .proj N i X := by
  have h0 := ConLecheX86.Link.decodeE_of_view hwf hv
  rw [hd] at h0
  cases v <;> dsimp only at h0 ⊢
  · exact Option.some.inj h0
  · obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp h0.symm; exact ⟨T, hT, rfl⟩
  · obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp h0.symm; exact ⟨T, hT, rfl⟩
  · obtain ⟨x, y, h1, h2, h3⟩ := ConLecheX86.Link.opt2_eq_some.mp h0.symm; exact ⟨x, y, h1, h2, h3.symm⟩
  · obtain ⟨x, y, h1, h2, h3⟩ := ConLecheX86.Link.opt2_eq_some.mp h0.symm; exact ⟨x, y, h1, h2, h3.symm⟩
  · obtain ⟨x, y, h1, h2, h3⟩ := ConLecheX86.Link.opt2_eq_some.mp h0.symm; exact ⟨x, y, h1, h2, h3.symm⟩
  · obtain ⟨x, y, h1, h2, h3⟩ := ConLecheX86.Link.opt2_eq_some.mp h0.symm; exact ⟨x, y, h1, h2, h3.symm⟩
  · obtain ⟨x, y, z, h1, h2, h3, h4⟩ := ConLecheX86.Link.opt3_eq_some.mp h0.symm
    exact ⟨x, y, z, h1, h2, h3, h4.symm⟩
  · exact Option.some.inj h0
  · exact decodeE_bytesLit hv hd
  · obtain ⟨x, y, h1, h2, h3⟩ := ConLecheX86.Link.opt2_eq_some.mp h0.symm; exact ⟨x, y, h1, h2, h3.symm⟩

/-- A walk's memo: every entry is the walk's value `F` on the term its handle decodes to. -/
private def MemoOK_bi' {β : Type} (F : Expr → β) (st : Store) (memo : Std.HashMap Handle β) : Prop :=
  ∀ h r, memo[h]? = some r → ∃ e, st.decodeE h = some e ∧ r = F e

private theorem MemoOK_bi'.empty {β : Type} (F : Expr → β) (st : Store) : MemoOK_bi' F st ∅ := by
  intro h r hr; simp at hr

private theorem MemoOK_bi'.insert {β : Type} {F : Expr → β} {st : Store} {memo : Std.HashMap Handle β}
    {h : Handle} {e : Expr} {r : β} (hm : MemoOK_bi' F st memo) (hd : st.decodeE h = some e)
    (hr : r = F e) : MemoOK_bi' F st (memo.insert h r) := by
  intro x y hx
  rw [Std.HashMap.getElem?_insert] at hx
  split at hx
  · rename_i hhx
    have : h = x := by simpa using hhx
    subst this
    exact ⟨e, hd, by rw [← hr]; exact (Option.some.inj hx).symm⟩
  · exact hm x y hx

private theorem MemoOK_bi'.hit {β : Type} {F : Expr → β} {st : Store} {memo : Std.HashMap Handle β}
    {h : Handle} {e : Expr} {r : β} (hm : MemoOK_bi' F st memo) (hd : st.decodeE h = some e)
    (hh : memo[h]? = some r) : r = F e := by
  obtain ⟨e', hd', hr⟩ := hm h r hh
  rw [hd] at hd'; obtain rfl := Option.some.inj hd'
  exact hr

private theorem readNameM_run_bi' {s s' : σ} {h : Handle} {n : Name}
    (hrun : Ind.readNameM h s = .ok (n, s')) : s' = s ∧ (IndCtx.store s).decodeN h = some n := by
  unfold Ind.readNameM at hrun
  rw [getStore_bind_bi'] at hrun
  cases hv : (IndCtx.store s).decodeN h with
  | none => rw [hv] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, hs⟩ := AM.pure_ok hrun
    exact ⟨hs, rfl⟩

private theorem readLevelM_run_bi' {s s' : σ} {h : Handle} {u : Level}
    (hrun : Ind.readLevelM h s = .ok (u, s')) : s' = s ∧ (IndCtx.store s).decodeL h = some u := by
  unfold Ind.readLevelM at hrun
  rw [getStore_bind_bi'] at hrun
  cases hv : (IndCtx.store s).decodeL h with
  | none => rw [hv] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, hs⟩ := AM.pure_ok hrun
    exact ⟨hs, rfl⟩

private theorem readLevelsM_run_bi' {s s' : σ} {h : Handle} {us : List Level}
    (hrun : Ind.readLevelsM h s = .ok (us, s')) :
    s' = s ∧ (IndCtx.store s).decodeLs h = some us := by
  unfold Ind.readLevelsM at hrun
  rw [getStore_bind_bi'] at hrun
  cases hv : (IndCtx.store s).decodeLs h with
  | none => rw [hv] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, hs⟩ := AM.pure_ok hrun
    exact ⟨hs, rfl⟩

/-- The level parameters read back, name by name. -/
private theorem readNames_run_bi' {s : σ} :
    ∀ (lps : List Handle) (lpsP : List Name) (s' : σ) (ks : List Name),
      denoteNList (IndCtx.store s) lps = some lpsP → lps.mapM Ind.readNameM s = .ok (ks, s') →
      s' = s ∧ ks = lpsP
  | [], lpsP, s', ks, hd, hrun => by
    simp only [denoteNList, Option.some.injEq] at hd
    subst hd
    rw [List.mapM_nil] at hrun
    obtain ⟨rfl, hs⟩ := AM.pure_ok hrun
    exact ⟨hs, rfl⟩
  | a :: lps, lpsP, s', ks, hd, hrun => by
    simp only [denoteNList] at hd
    cases ha : (IndCtx.store s).decodeN a with
    | none => rw [ha] at hd; exact nomatch hd
    | some x =>
      cases hr : denoteNList (IndCtx.store s) lps with
      | none => rw [ha, hr] at hd; exact nomatch hd
      | some xs =>
        rw [ha, hr] at hd
        obtain rfl := (Option.some.inj hd).symm
        rw [List.mapM_cons] at hrun
        obtain ⟨n, s1, k1, z1⟩ := AM.bind_ok hrun
        obtain ⟨hs1, hn⟩ := readNameM_run_bi' k1
        rw [hs1] at z1
        obtain ⟨ns, s2, k2, z2⟩ := AM.bind_ok z1
        obtain ⟨hs2, hns⟩ := readNames_run_bi' lps xs s2 ns hr k2
        rw [hs2] at z2
        obtain ⟨hk, hs⟩ := AM.pure_ok z2
        rw [ha] at hn
        obtain rfl := Option.some.inj hn
        exact ⟨hs, by rw [hk, hns]⟩

private theorem alpdGoSh_run_bi' {s : σ} (hok : StateOK s) (ps : List Name) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Bool) (h : Handle) (e : Expr) (s' : σ) (r : Bool)
      (memo' : Std.HashMap Handle Bool),
      MemoOK_bi' (Expr.allLevelParamsDefined ps) (IndCtx.store s) memo →
      (IndCtx.store s).decodeE h = some e →
      Ind.allLevelParamsDefinedGoSh ps memo fuel h s = .ok ((r, memo'), s') →
      s' = s ∧ r = e.allLevelParamsDefined ps ∧
        MemoOK_bi' (Expr.allLevelParamsDefined ps) (IndCtx.store s) memo'
  | 0, memo, h, e, s', r, memo', _, _, hrun => by
    simp only [Ind.allLevelParamsDefinedGoSh] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | fuel + 1, memo, h, e, s', r, memo', hm, hd, hrun => by
    rw [Ind.allLevelParamsDefinedGoSh] at hrun
    cases hmh : memo[h]? with
    | some r0 =>
      rw [hmh] at hrun
      obtain ⟨hr, hs⟩ := AM.pure_ok hrun
      have hr0 := MemoOK_bi'.hit hm hd hmh
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨hs, hr0, hm⟩
    | none =>
      rw [hmh] at hrun
      obtain ⟨v, s0, kv, zv⟩ := AM.bind_ok hrun
      obtain ⟨hs0, hv⟩ := view_run_bi' kv
      rw [hs0] at zv
      have hsh := decodeE_view_bi' hok.wf hv hd
      have fin : ∀ (X : AM σ (Bool × Std.HashMap Handle Bool)),
          (∀ p s1, X s = .ok (p, s1) → s1 = s ∧ p.1 = e.allLevelParamsDefined ps ∧
            MemoOK_bi' (Expr.allLevelParamsDefined ps) (IndCtx.store s) p.2) →
          (X >>= fun p => pure (p.1, p.2.insert h p.1)) s = .ok ((r, memo'), s') →
          s' = s ∧ r = e.allLevelParamsDefined ps ∧
            MemoOK_bi' (Expr.allLevelParamsDefined ps) (IndCtx.store s) memo' := by
        intro X hX hrun'
        obtain ⟨p, s1, k1, z1⟩ := AM.bind_ok hrun'
        obtain ⟨hs1, hp1, hmp⟩ := hX p s1 k1
        rw [hs1] at z1
        obtain ⟨hr, hs⟩ := AM.pure_ok z1
        simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨hs, hp1, MemoOK_bi'.insert hmp hd hp1⟩
      cases v <;> dsimp only at hsh zv
      case bvar i =>
        refine fin _ (fun p s1 zv => ?_) zv
        subst hsh; obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case natLit n =>
        refine fin _ (fun p s1 zv => ?_) zv
        subst hsh; obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case strLit x =>
        refine fin _ (fun p s1 zv => ?_) zv
        obtain ⟨T, -, rfl⟩ := hsh; obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case sort u =>
        obtain ⟨U, hU, rfl⟩ := hsh
        obtain ⟨l, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hl⟩ := readLevelM_run_bi' g1
        rw [hU] at hl; obtain rfl := Option.some.inj hl
        rw [ht1] at y1
        refine fin _ (fun p s1 zv => ?_) y1
        obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case const n us =>
        obtain ⟨N, Us, -, hUs, rfl⟩ := hsh
        obtain ⟨l, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hl⟩ := readLevelsM_run_bi' g1
        rw [hUs] at hl; obtain rfl := Option.some.inj hl
        rw [ht1] at y1
        refine fin _ (fun p s1 zv => ?_) y1
        obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case fvar idx ty =>
        obtain ⟨T, hT, rfl⟩ := hsh
        refine fin _ (fun p s1 zv => ?_) zv
        obtain ⟨ht1, hrx, hm1⟩ := alpdGoSh_run_bi' hok ps fuel memo ty T s1 p.1 p.2 hm hT zv
        exact ⟨ht1, by rw [hrx]; rfl, hm1⟩
      case proj sn i x =>
        obtain ⟨N, X, -, hX, rfl⟩ := hsh
        refine fin _ (fun p s1 zv => ?_) zv
        obtain ⟨ht1, hrx, hm1⟩ := alpdGoSh_run_bi' hok ps fuel memo x X s1 p.1 p.2 hm hX zv
        exact ⟨ht1, by rw [hrx]; rfl, hm1⟩
      case app f a =>
        obtain ⟨F, A, hF, hA, rfl⟩ := hsh
        obtain ⟨⟨b1, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hb1, hm1⟩ := alpdGoSh_run_bi' hok ps fuel memo f F t1 b1 m1 hm hF g1
        rw [ht1] at y1
        dsimp only at y1
        cases b1
        · rw [ite_eq_right (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨rfl, rfl⟩ := AM.pure_ok y2
          exact ⟨rfl, by simp only [Expr.allLevelParamsDefined, ← hb1, Bool.false_and], hm1⟩
        · rw [ite_eq_left (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨ht2, hb2, hm2⟩ := alpdGoSh_run_bi' hok ps fuel m1 a A s1 p.1 p.2 hm1 hA y2
          exact ⟨ht2, by simp only [Expr.allLevelParamsDefined, ← hb1, hb2, Bool.true_and], hm2⟩
      case lam ty b =>
        obtain ⟨F, A, hF, hA, rfl⟩ := hsh
        obtain ⟨⟨b1, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hb1, hm1⟩ := alpdGoSh_run_bi' hok ps fuel memo ty F t1 b1 m1 hm hF g1
        rw [ht1] at y1
        dsimp only at y1
        cases b1
        · rw [ite_eq_left (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨rfl, rfl⟩ := AM.pure_ok y2
          exact ⟨rfl, by simp only [Expr.allLevelParamsDefined, ← hb1, Bool.false_and], hm1⟩
        · rw [ite_eq_right (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨ht2, hb2, hm2⟩ := alpdGoSh_run_bi' hok ps fuel m1 b A s1 p.1 p.2 hm1 hA y2
          exact ⟨ht2, by simp only [Expr.allLevelParamsDefined, ← hb1, hb2, Bool.true_and], hm2⟩
      case forallE ty b =>
        obtain ⟨F, A, hF, hA, rfl⟩ := hsh
        obtain ⟨⟨b1, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hb1, hm1⟩ := alpdGoSh_run_bi' hok ps fuel memo ty F t1 b1 m1 hm hF g1
        rw [ht1] at y1
        dsimp only at y1
        cases b1
        · rw [ite_eq_left (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨rfl, rfl⟩ := AM.pure_ok y2
          exact ⟨rfl, by simp only [Expr.allLevelParamsDefined, ← hb1, Bool.false_and], hm1⟩
        · rw [ite_eq_right (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨ht2, hb2, hm2⟩ := alpdGoSh_run_bi' hok ps fuel m1 b A s1 p.1 p.2 hm1 hA y2
          exact ⟨ht2, by simp only [Expr.allLevelParamsDefined, ← hb1, hb2, Bool.true_and], hm2⟩
      case letE ty w b =>
        obtain ⟨T, W, B, hT, hW, hB, rfl⟩ := hsh
        obtain ⟨⟨b1, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hb1, hm1⟩ := alpdGoSh_run_bi' hok ps fuel memo ty T t1 b1 m1 hm hT g1
        rw [ht1] at y1
        dsimp only at y1
        cases b1
        · rw [ite_eq_left (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨rfl, rfl⟩ := AM.pure_ok y2
          exact ⟨rfl, by simp only [Expr.allLevelParamsDefined, ← hb1, Bool.false_and], hm1⟩
        · rw [ite_eq_right (by decide)] at y1
          obtain ⟨⟨b2, m2⟩, t2, g2, y2⟩ := AM.bind_ok y1
          obtain ⟨ht2, hb2, hm2⟩ := alpdGoSh_run_bi' hok ps fuel m1 w W t2 b2 m2 hm1 hW g2
          rw [ht2] at y2
          dsimp only at y2
          cases b2
          · rw [ite_eq_left (by decide)] at y2
            refine fin _ (fun p s1 y3 => ?_) y2
            obtain ⟨rfl, rfl⟩ := AM.pure_ok y3
            exact ⟨rfl, by simp only [Expr.allLevelParamsDefined, ← hb1, ← hb2, Bool.false_and,
              Bool.true_and], hm2⟩
          · rw [ite_eq_right (by decide)] at y2
            refine fin _ (fun p s1 y3 => ?_) y2
            obtain ⟨ht3, hb3, hm3⟩ := alpdGoSh_run_bi' hok ps fuel m2 b B s1 p.1 p.2 hm2 hB y3
            exact ⟨ht3, by simp only [Expr.allLevelParamsDefined, ← hb1, ← hb2, hb3,
              Bool.true_and], hm3⟩

/-- con-ron `allLevelParamsDefined_run`: one memoized walk at the parameters read back. -/
private theorem allLevelParamsDefined_run_bi' {s s' : σ} {lps : List Handle} {lpsP : List Name}
    {e : Handle} {eP : Expr} {b : Bool} (hok : StateOK s)
    (hl : denoteNList (IndCtx.store s) lps = some lpsP) (hd : (IndCtx.store s).decodeE e = some eP)
    (hrun : Ind.allLevelParamsDefined lps e s = .ok (b, s')) :
    s' = s ∧ b = eP.allLevelParamsDefined lpsP := by
  unfold Ind.allLevelParamsDefined at hrun
  obtain ⟨ks, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨hs1, rfl⟩ := readNames_run_bi' lps lpsP s1 ks hl k1
  rw [hs1] at z1
  obtain ⟨⟨r0, m⟩, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨hs2, hr0, -⟩ := alpdGoSh_run_bi' hok ks coreWalkFuel ∅ e eP s2 r0 m
    (MemoOK_bi'.empty _ _) hd k2
  rw [hs2] at z2
  obtain ⟨hb, hs⟩ := AM.pure_ok z2
  exact ⟨hs, by rw [hb]; exact hr0⟩

end HelpersBI

section HelpersBI2

private theorem dCtors_eq_denoteCtors_bi' (st : Store) :
    ∀ (cs : List (CValH × Nat)), dCtors st cs = denoteCtors st cs
  | [] => by simp [dCtors, denoteCtors]
  | (cv, n) :: cs => by
    have ih := dCtors_eq_denoteCtors_bi' st cs
    simp only [dCtors] at ih ⊢
    rw [List.mapM_cons, denoteCtors, ← ih]
    simp only [dCtor]
    cases Store.decCV st cv <;> cases cs.mapM (dCtor st) <;> simp

private theorem denoteNList_length_bi' {st : Store} :
    ∀ (hs : List Handle) (xs : List ConLeche.Name), denoteNList st hs = some xs →
      hs.length = xs.length
  | [], xs, h => by
    simp only [denoteNList, Option.some.injEq] at h; subst h; rfl
  | a :: hs, xs, h => by
    simp only [denoteNList] at h
    cases ha : st.decodeN a with
    | none => rw [ha] at h; simp at h
    | some x =>
      cases hr : denoteNList st hs with
      | none => rw [ha, hr] at h; simp at h
      | some ys =>
        rw [ha, hr] at h
        obtain rfl := (Option.some.inj h).symm
        simp [denoteNList_length_bi' hs ys hr]

private theorem denoteEList_drop_bi' {st : Store} :
    ∀ {l : List Handle} {xs : List Expr}, denoteEList st l = some xs → ∀ (n : Nat),
      denoteEList st (l.drop n) = some (xs.drop n)
  | [], xs, h, n => by
    simp only [denoteEList, Option.some.injEq] at h; subst h; simp [denoteEList]
  | a :: l, xs, h, n => by
    simp only [denoteEList] at h
    cases ha : st.decodeE a with
    | none => rw [ha] at h; simp at h
    | some x =>
      cases hl : denoteEList st l with
      | none => rw [ha, hl] at h; simp at h
      | some ys =>
        rw [ha, hl] at h
        obtain rfl := (Option.some.inj h).symm
        cases n with
        | zero => simp only [List.drop_zero, denoteEList, ha, hl]
        | succ n => simpa using denoteEList_drop_bi' hl n

/-- the pure side's bind, inverted (`CheckM` is `Except`). -/
private theorem except_bind_ok_bi' {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact nomatch h
  | ok a => exact ⟨a, rfl, h⟩

/-- **A checked former's name is fresh** in the environment it was checked at: con-leche's
`checkBlockTele` begins with `checkConstantVal`, whose first check is the duplicate check
(`checkConstantVal_inv`). -/
private theorem checkBlockTele_fresh_bi' {env : Env} {nP : Nat} {msP : ConLeche.MemberShape}
    {v : ConstantVal × Level}
    (h : FOk (ConLeche.checkBlockTele (pureOps .verified) env nP msP) v) :
    env.find? msP.cvT.name = none := by
  unfold FOk ConLeche.checkBlockTele at h
  obtain ⟨u, h1, -⟩ := except_bind_ok_bi' h
  cases u
  exact (checkConstantVal_inv h1).1

private theorem checkBlockTeles_fresh_bi' {env : Env} {nP : Nat} :
    ∀ {mssP : List ConLeche.MemberShape} {v : List (ConstantVal × Level)},
      FOk (ConLeche.checkBlockTeles (pureOps .verified) env nP mssP) v →
      ∀ ms ∈ mssP, env.find? ms.cvT.name = none
  | [], _, _ => fun _ h => nomatch h
  | msP :: rest, v, h => by
    unfold FOk ConLeche.checkBlockTeles at h
    obtain ⟨a, h1, h2⟩ := except_bind_ok_bi' h
    obtain ⟨b, h3, -⟩ := except_bind_ok_bi' h2
    intro ms hms
    rcases List.mem_cons.mp hms with rfl | hms
    · exact checkBlockTele_fresh_bi' (v := a) h1
    · exact checkBlockTeles_fresh_bi' (v := b) h3 ms hms

/-- A name the extension does not hold, the prefix does not hold (`EnvExt.find`). -/
private theorem find_none_of_ext_bi' {env : Env} (h : Kept.EnvExtT Pf env) {n : ConLeche.Name}
    (hn : env.find? n = none) : Pf.find? n = none := by
  cases hp : Pf.find? n with
  | none => rfl
  | some ci => rw [h.find n ci hp] at hn; exact nomatch hn

private theorem EnvOKV.pushOvl_bi' {st : Store} (hwf : st.WF) {V : EnvV} {env : Env}
    (h : EnvOKV st V env) {c : CInfoH} {cP : ConstantInfo} (hc : st.decCI c = some cP) :
    EnvOKV st (V.pushOvl c) ⟨cP :: env.consts, env.tables⟩ where
  decode := by
    have hd := h.decode
    simp only [EnvV.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hd ⊢
    obtain ⟨envb, henvb, os, hos, rfl⟩ := hd
    refine ⟨envb, henvb, cP :: os, ?_, rfl⟩
    simp only [EnvV.pushOvl, List.mapM_cons, hc, hos, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
  find := by
    intro n N hN
    have hname := EnvGrow.decCI_name hc
    simp only [EnvV.findV, EnvV.pushOvl, List.find?_cons, Env.find?]
    by_cases hcn : c.cv.name = n
    · subst hcn
      have hNe : cP.name = N := by rw [hname] at hN; exact Option.some.inj hN
      simp only [beq_self_eq_true, Option.bind_some, hc, hNe]
    · have hb : (c.cv.name == n) = false := by simpa using hcn
      have hNe : (cP.name == N) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro he; subst he
        exact hcn (decodeN_inj hwf hname hN)
      rw [hb, hNe]
      have hf := h.find n N hN
      simp only [EnvV.findV, Env.find?] at hf
      exact hf
  wk := h.wk

/-- con-ron `EnvRel.push`, on the model: the view with one constant
consed answers for the environment with its decode consed; the prefix stays extended when the
constant's name is not the prefix's (the duplicate check's verdict). -/
private theorem EnvRel.push_bi' {st : Store} (hwf : st.WF) {fe : EnvV} {env : Env}
    (h : EnvRel Pf env fe st) {c : CInfoH} {cP : ConstantInfo} (hc : st.decCI c = some cP)
    (hfr : Pf.find? cP.name = none) :
    EnvRel Pf ⟨cP :: env.consts, env.tables⟩ (fe.push c) st := by
  have hfind : ∀ n, n ≠ cP.name →
      Env.find? ⟨cP :: env.consts, env.tables⟩ n = env.find? n := by
    intro n hn
    have hb : (cP.name == n) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; exact fun he => hn he.symm
    simp only [Env.find?, List.find?_cons, hb]
  refine ⟨EnvOKV.pushOvl_bi' hwf h.ienv hc, ⟨fun n ci hP => ?_, fun T hT => ?_, h.ext.facts⟩⟩
  · have hn : n ≠ cP.name := by rintro rfl; rw [hfr] at hP; exact nomatch hP
    rw [hfind n hn]; exact h.ext.find n ci hP
  · have hn : T ≠ cP.name := by
      rintro rfl; rw [hfr] at hT; exact nomatch hT
    have e2 : Env.findTable? ⟨cP :: env.consts, env.tables⟩ T = env.findTable? T := by
      unfold Env.findTable?; rw [hfind T hn]
    rw [e2]; exact h.ext.table T hT

private theorem ovl_find_bind_bi' {st : Store} (hwf : st.WF) {n : Handle} {N : ConLeche.Name}
    (hN : st.decodeN n = some N) : ∀ {cs : List CInfoH} {os : List ConstantInfo},
    cs.mapM st.decCI = some os →
    (cs.find? (fun c => c.cv.name == n)).bind st.decCI = os.find? (·.name == N)
  | [], os, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | c :: cs, os, h => by
    obtain ⟨ci, os', rfl, hc, hcs⟩ := mapM_option_cons_inv h
    have hb : (c.cv.name == n) = (ci.name == N) := (beq_decodeN hwf (EnvGrow.decCI_name hc) hN).symm
    simp only [List.find?_cons, hb]
    cases ci.name == N with
    | true => simp [hc]
    | false => exact ovl_find_bind_bi' hwf hN hcs

private theorem EnvOKV.of_base_bi' {st : Store} {V : EnvV} {P env : Env} (hwf : st.WF)
    (hb : EnvOK st V.base P) (hd : V.decode st = some env) (hwk : WkOK st V.wk) :
    EnvOKV st V env where
  decode := hd
  wk := hwk
  find := by
    intro n N hN
    have hd' := hd
    simp only [EnvV.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hd'
    obtain ⟨envb, henvb, os, hos, rfl⟩ := hd'
    rw [hb.decode] at henvb
    cases henvb
    have hov := ovl_find_bind_bi' hwf hN hos
    unfold EnvV.findV
    simp only [Env.find?, List.find?_append]
    cases hf : V.ovl.find? (fun c => c.cv.name == n) with
    | some c =>
      rw [hf] at hov
      simp only at hov ⊢
      rw [← hov]
      have hsome := EnvGrow.mapM_some_isSome hos (List.mem_of_find?_eq_some hf)
      cases hci : st.decCI c with
      | none => rw [hci] at hsome; exact absurd hsome (by simp)
      | some ci => simp [hci]
    | none =>
      rw [hf] at hov
      simp only [Option.bind_none] at hov
      rw [← hov]
      have := hb.find n N hN
      simp only [Env.find?] at this
      simpa using this

private theorem IFEnvOKS.mono_bi' {env env₀ : Env} {fe fe₀ : EnvV} {s s' : σ}
    (hb₀ : fe₀.base = fe.base) (h : IFEnvOKS env₀ fe₀ (IndCtx.store s))
    (c : CoreStep Pf env fe s s') : IFEnvOKS env₀ fe₀ (IndCtx.store s') := by
  unfold IFEnvOKS at h ⊢
  have hbase : EnvOK (IndCtx.store s') fe₀.base Pf := hb₀ ▸ (hI (σ := σ)).base c.ok.kok
  exact EnvOKV.of_base_bi' c.ok.state.wf hbase (EnvV.decode_ext c.ext h.decode)
    (fun k => decodeN_ext c.ext (h.wk k))

private theorem consSumCtors_rel_bi' {st : Store} (hwf : st.WF) (nP : Nat) {T : Handle}
    {TP : ConLeche.Name} (hT : st.decodeN T = some TP) :
    ∀ (cs : List (CValH × Nat)) (csP : List (ConstantVal × Nat)) (fe : EnvV) (env : Env),
      denoteCtors st cs = some csP → EnvRel Pf env fe st → (∀ c ∈ csP, Pf.find? c.1.name = none) →
      EnvRel Pf (ConLeche.consSumCtors nP TP csP env) (Ind.consSumCtors nP T cs fe) st
  | [], csP, fe, env, hcs, h, _ => by
    simp only [denoteCtors, Option.some.injEq] at hcs
    subst hcs
    simp only [ConLeche.consSumCtors, Ind.consSumCtors]
    exact h
  | (cv, n) :: cs, csP, fe, env, hcs, h, hf => by
    simp only [denoteCtors] at hcs
    cases hcv : Store.decCV st cv with
    | none => rw [hcv] at hcs; simp at hcs
    | some cP =>
    cases hr : denoteCtors st cs with
    | none => rw [hcv, hr] at hcs; simp at hcs
    | some rest =>
    rw [hcv, hr] at hcs
    obtain rfl := (Option.some.inj hcs).symm
    simp only [Ind.consSumCtors, ConLeche.consSumCtors]
    exact consSumCtors_rel_bi' hwf nP hT cs rest _ _ hr
      (EnvRel.push_bi' hwf h (c := .ctorInfo cv nP n T) (by simp [Store.decCI, hcv, hT])
        (hf _ List.mem_cons_self))
      (fun c hc => hf c (List.mem_cons_of_mem _ hc))

end HelpersBI2

namespace BI

/-! ## Small helpers -/

def dCvL (st : Store) (x : CValH × Handle) : Option (ConstantVal × Level) := do
  let c ← Store.decCV st x.1
  let l ← Store.decodeL st x.2
  pure (c, l)

theorem dCvL_ext : DExt dCvL := by
  intro st st' hx x y h
  simp only [dCvL] at h ⊢
  cases h1 : Store.decCV st x.1 with
  | none => rw [h1] at h; exact nomatch h
  | some c =>
  cases h2 : Store.decodeL st x.2 with
  | none => rw [h1, h2] at h; exact nomatch h
  | some l =>
  rw [h1, h2] at h
  rw [denoteCV_ext_bi' h1 hx, denoteL_ext_bi' h2 hx]
  exact h

theorem dCvL_inv {st : Store} {x : CValH × Handle} {y : ConstantVal × Level}
    (h : dCvL st x = some y) :
    Store.decCV st x.1 = some y.1 ∧ Store.decodeL st x.2 = some y.2 := by
  simp only [dCvL] at h
  cases h1 : Store.decCV st x.1 with
  | none => rw [h1] at h; exact nomatch h
  | some c =>
  cases h2 : Store.decodeL st x.2 with
  | none => rw [h1, h2] at h; exact nomatch h
  | some l =>
  rw [h1, h2] at h
  obtain rfl := (Option.some.inj h).symm
  exact ⟨rfl, rfl⟩

theorem coreStep_of_store {env : Env} {fe : EnvV} {s s' : σ}
    (hck : CheckOK Pf env fe s) (h : s' = s) : CoreStep Pf env fe s s' := by
  subst h
  exact CoreStep.refl hck

end BI

open BI

/-! ## Stage 1: the formers -/

theorem checkBlockTele_specF {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (nP : Nat) (ms : Ind.MemberShape) (msP : ConLeche.MemberShape) :
    CSpecF σ Pf env fe
      (fun st => dMember st ms = some msP)
      (Ind.checkBlockTele .verified fe nP ms)
      (fun st r v => Store.decCV st r.1 = some v.1 ∧ Store.decodeL st r.2 = some v.2 ∧
        Expr.WScoped 0 v.1.type ∧ resolves env msP.cvT.type = true)
      (ConLeche.checkBlockTele (pureOps .verified) env nP msP) := by
  intro s₀ s' r hok hm hrun
  obtain ⟨cv, dv, nI, cs⟩ := msP
  obtain ⟨hcv, rfl, -, -⟩ := dMember_inv hm
  dsimp only at hcv
  simp only [Ind.checkBlockTele] at hrun
  obtain ⟨⟨⟩, s₁, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨c1, hF₁, hres₁⟩ := checkConstantVal_crun_bi' (μ := .verified) henv hok hcv k1
  have hcA := denoteCV_ext_bi' hcv c1.ext
  have hw1 : Expr.WScoped 0 cv.type :=
    Expr.WScoped.of_not_hasFvar (ConLeche.checkConstantVal_typeWF hF₁).1
  have fk1 : FOk (ConLeche.checkConstantVal (pureOps .verified) env cv) () := hF₁
  obtain ⟨t2, s₂, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨c2, ⟨cvTaP, sP⟩, ⟨h2a, h2b, hw2⟩, fk2⟩ := checkSumTele_specF (env := env) fe
    (nP + ms.nIdx) ms.cvT cv hw1 s₁ s₂ t2 c1.ok hcA k2
  obtain ⟨cvTa, sI⟩ := t2
  dsimp only at h2a h2b hw2 z2
  obtain ⟨sq, s₃, k3, z3⟩ := AM.bind_ok z2
  cases sq with
  | none => exact absurd z3 (fun h => AM.fail_ok h)
  | some q =>
  obtain ⟨bs, body⟩ := q
  obtain ⟨rfl, xs, x, hxs, -, hbody⟩ := stripPis_some_bi' c2.ok.state (denoteCV_type_bi' h2a) k3
  dsimp only at z3
  obtain ⟨srt, s₄, k4, z4⟩ := AM.bind_ok z3
  obtain ⟨p4, hsrt⟩ := internSortE_run_bi' c2.ok.state h2b k4
  have hbeq := beq_decodeE p4.ok.wf (denote_ext_bi' hbody p4.ext) hsrt
  by_cases hb : (body == srt) = true
  · rw [ite_eq_left hb] at z4
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z4
    have c4 := c1.trans (c2.trans (p4.toCore c2.ok))
    refine ⟨c4, (cvTaP, sP), ⟨denoteCV_ext_bi' h2a p4.ext, denoteL_ext_bi' h2b p4.ext, hw2, hres₁⟩, ?_⟩
    rw [hb] at hbeq
    unfold ConLeche.checkBlockTele
    refine FOk.bind fk1 (FOk.bind fk2 ?_)
    simp only [hxs]
    refine FOk.bind FOk.unwrapOr ?_
    exact FOk.ite_pos (by simpa using hbeq) (FOk.pure _)
  · rw [ite_eq_right hb] at z4
    exact absurd z4 (fun h => AM.fail_ok h)

theorem checkBlockTeles_specF {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (nP : Nat) :
    ∀ (mss : List Ind.MemberShape) (mssP : List ConLeche.MemberShape),
    CSpecF σ Pf env fe
      (fun st => mss.mapM (dMember st) = some mssP)
      (Ind.checkBlockTeles .verified fe nP mss)
      (fun st r v => r.mapM (dCvL st) = some v ∧ (∀ x ∈ v, Expr.WScoped 0 x.1.type) ∧
        ∀ m ∈ mssP, resolves env m.cvT.type = true)
      (ConLeche.checkBlockTeles (pureOps .verified) env nP mssP) := by
  intro mss
  induction mss with
  | nil =>
    intro mssP s₀ s' r hok hms hrun
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hms
    subst hms
    simp only [Ind.checkBlockTeles] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, [], ⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩, FOk.pure _⟩
  | cons ms rest ih =>
    intro mssP s₀ s' r hok hms hrun
    obtain ⟨msP, restP, rfl, hm, hrest⟩ := mapM_option_cons_inv hms
    simp only [Ind.checkBlockTeles] at hrun
    obtain ⟨t1, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨c1, v1, ⟨h1a, h1b, hw1, hr1⟩, fk1⟩ := checkBlockTele_specF fe henv nP ms msP
      s₀ s₁ t1 hok hm k1
    obtain ⟨t2, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨c2, v2, ⟨h2, hw2, hr2⟩, fk2⟩ := ih restP s₁ s₂ t2 c1.ok
      (dMember_ext.list c1.ext _ _ hrest) k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨c1.trans c2, v1 :: v2, ⟨?_, ?_, List.forall_mem_cons.mpr ⟨hr1, hr2⟩⟩, ?_⟩
    · refine mapM_option_cons ?_ h2
      simp only [dCvL, denoteCV_ext_bi' h1a c2.ext, denoteL_ext_bi' h1b c2.ext]
      rfl
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hw1
      · exact hw2 x hx
    · unfold ConLeche.checkBlockTeles
      exact FOk.bind fk1 (FOk.bind fk2 (FOk.pure _))

theorem checkBlockDomsAt_specF {env : Env} (fe : EnvV)
    (henv : EnvWF env) (off : Nat)
    (fvs doms : List Handle) (fvsP domsP : List Expr)
    (hc : ∀ (i : Nat) (x : Expr), fvsP[i]? = some x → Expr.WScoped (off + i) x.fvarTypeD)
    (ht : ∀ (i : Nat) (x : Expr), domsP[i]? = some x → Expr.WScoped (off + i) x) :
    ∀ (j : Nat),
    CSpecF σ Pf env fe
      (fun st => denoteEList st fvs = some fvsP ∧
        denoteEList st doms = some domsP)
      (Ind.checkBlockDomsAt .verified fe off fvs doms j) (fun _ _ _ => True)
      (ConLeche.checkBlockDomsAt (pureOps .verified) env off fvsP domsP j) := by
  intro j
  induction j with
  | zero =>
    intro s₀ s' r hok _ hrun
    simp only [Ind.checkBlockDomsAt] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨CoreStep.refl hok, (), trivial, ?_⟩
    simp only [ConLeche.checkBlockDomsAt]
    exact FOk.pure ()
  | succ j ih =>
    intro s₀ s' r hok hpre hrun
    obtain ⟨hfvs, hdoms⟩ := hpre
    simp only [Ind.checkBlockDomsAt] at hrun
    obtain ⟨a, s1, k1, hz1⟩ := AM.bind_ok hrun
    obtain ⟨ha, hs1⟩ := unwrapOr_ok k1
    subst s1
    obtain ⟨b, s2, k2, hz2⟩ := AM.bind_ok hz1
    obtain ⟨hb, hs2⟩ := unwrapOr_ok k2
    subst s2
    obtain ⟨aP, haP, hda⟩ := denoteEList_getElem?_bi' hfvs ha
    obtain ⟨bP, hbP, hdb⟩ := denoteEList_getElem?_bi' hdoms hb
    obtain ⟨t, s3, k3, hz3⟩ := AM.bind_ok hz2
    obtain ⟨hs3, ht3⟩ := fvarTypeD_run_bi' hok.state hda k3
    subst s3
    obtain ⟨c, s4, k4, hz4⟩ := AM.bind_ok hz3
    obtain ⟨hk4, hx4, hsim⟩ := (hI (σ := σ)).defeq henv hok.kok ht3 hdb (hc j aP haP)
      (ht j bP hbP) k4
    have c4 : CoreStep Pf env fe s₀ s4 := ⟨⟨⟨(hI (σ := σ)).wf hk4, (hI (σ := σ)).ctx hk4⟩, hk4, hok.ext⟩, hx4⟩
    have fkd : FOk ((pureOps .verified).isDefEq env (off + j) aP.fvarTypeD bP) c := hsim
    obtain ⟨hcv, hz5⟩ := AM.dunless_ok AM.Never.fail_any hz4
    subst hcv
    obtain ⟨hstep, u, -, fk⟩ := ih s4 s' r c4.ok
      ⟨denoteEList_ext_bi' hx4 _ _ hfvs, denoteEList_ext_bi' hx4 _ _ hdoms⟩ hz5
    refine ⟨c4.trans hstep, (), trivial, ?_⟩
    unfold ConLeche.checkBlockDomsAt
    simp only [haP, hbP]
    refine FOk.bind FOk.unwrapOr (FOk.bind FOk.unwrapOr (FOk.bind fkd ?_))
    simpa using fk

theorem checkBlockAgree_specF {env : Env} (fe : EnvV)
    (henv : EnvWF env) (nP : Nat)
    (cvTa₀ : CValH) (cvTa₀P : ConstantVal) (s0 : Handle) (s0P : Level)
    (h0 : Expr.WScoped 0 cvTa₀P.type) :
    ∀ (cvs : List (CValH × Handle)) (cvsP : List (ConstantVal × Level)),
    (∀ x ∈ cvsP, Expr.WScoped 0 x.1.type) →
    CSpecF σ Pf env fe
      (fun st => Store.decCV st cvTa₀ = some cvTa₀P ∧ Store.decodeL st s0 = some s0P ∧
        cvs.mapM (dCvL st) = some cvsP)
      (Ind.checkBlockAgree .verified fe nP cvTa₀ s0 cvs) (fun _ _ _ => True)
      (ConLeche.checkBlockAgree (pureOps .verified) env nP cvTa₀P s0P cvsP) := by
  intro cvs
  induction cvs with
  | nil =>
    intro cvsP _ s₀ s' r hok hpre hrun
    obtain ⟨-, -, hcvs⟩ := hpre
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hcvs
    subst hcvs
    simp only [Ind.checkBlockAgree] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨CoreStep.refl hok, (), trivial, ?_⟩
    simp only [ConLeche.checkBlockAgree]
    exact FOk.pure ()
  | cons x rest ih =>
    intro cvsP hws s₀ s' r hok hpre hrun
    obtain ⟨h0d, hs0, hcvs⟩ := hpre
    obtain ⟨xP, restP, rfl, hx, hrest⟩ := mapM_option_cons_inv hcvs
    obtain ⟨hxcv, hxs⟩ := dCvL_inv hx
    obtain ⟨cvTa, s⟩ := x
    obtain ⟨cvTaP, sP⟩ := xP
    dsimp only at hxcv hxs
    have hwx : Expr.WScoped 0 cvTaP.type := hws _ List.mem_cons_self
    simp only [Ind.checkBlockAgree] at hrun
    obtain ⟨o0, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, ho0⟩ := openPisAtFvarsF_run_bi' hok.state (denoteCV_type_bi' h0d) k1
    obtain ⟨tq0, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨rfl, rfl⟩ := unwrapOr_ok k2
    obtain ⟨fvs0, b0⟩ := tq0
    obtain ⟨xs0, x0, hq0, hxs0, -⟩ := denoteOpen_some_inv_bi' ho0
    obtain ⟨o1, s₃, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨p3, ho1⟩ := openPisAtFvarsF_run_bi' p1.ok
      (denote_ext_bi' (denoteCV_type_bi' hxcv) p1.ext) k3
    obtain ⟨tq, s₄, k4, z4⟩ := AM.bind_ok z3
    obtain ⟨rfl, rfl⟩ := unwrapOr_ok k4
    obtain ⟨fvs1, b1⟩ := tq
    obtain ⟨xs1, x1, hq1, hxs1, -⟩ := denoteOpen_some_inv_bi' ho1
    have hxs0' := denoteEList_ext_bi' p3.ext _ _ hxs0
    have hl0 := denoteEList_length_bi' hxs0'
    have hl1 := denoteEList_length_bi' hxs1
    dsimp only at z4
    by_cases hlen : (fvs1.length == fvs0.length) = true
    · rw [ite_eq_left hlen] at z4
      obtain ⟨doms, s₅, k5, z5⟩ := AM.bind_ok z4
      obtain ⟨p5, hdoms⟩ := fvarTypeDs_run fvs0 xs0 p3.ok hxs0' k5
      have c5 := (p1.trans (p3.trans p5)).toCore hok
      obtain ⟨u6, s₆, k6, z6⟩ := AM.bind_ok z5
      obtain ⟨c6, u6v, -, fk6⟩ := checkBlockDomsAt_specF fe henv 0 fvs1 doms xs1
        (xs0.map Expr.fvarTypeD) (openers_typeD_WScoped hq1 hwx)
        (fun i y hy => by
          rw [List.getElem?_map] at hy
          obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
          exact openers_typeD_WScoped hq0 h0 i z hz) nP s₅ s₆ u6 c5.ok
        ⟨denoteEList_ext_bi' p5.ext _ _ hxs1, hdoms⟩ k6
      have c16 := c5.trans c6
      obtain ⟨o7, s₇, k7, z7⟩ := AM.bind_ok z6
      obtain ⟨c7, ho7⟩ := lvlEq_crun_bi' c6.ok (denoteL_ext_bi' hxs c16.ext)
        (denoteL_ext_bi' hs0 c16.ext) k7
      obtain ⟨b8, s₈, k8, z8⟩ := AM.bind_ok z7
      obtain ⟨hb8, rfl⟩ := liftFueled_ok k8
      obtain ⟨hcv, hz9⟩ := AM.dunless_ok AM.Never.fail_any z8
      subst hcv
      have c17 := c16.trans c7
      obtain ⟨c9, u9, -, fk9⟩ := ih restP (fun y hy => hws y (List.mem_cons_of_mem _ hy)) s₈ s'
        r c7.ok ⟨denoteCV_ext_bi' h0d c17.ext, denoteL_ext_bi' hs0 c17.ext,
          dCvL_ext.list c17.ext _ _ hrest⟩ hz9
      refine ⟨c17.trans c9, (), trivial, ?_⟩
      unfold ConLeche.checkBlockAgree
      rw [ho7] at hb8
      replace hb8 := Option.some.inj hb8
      simp only [hq0, hq1, hb8]
      refine FOk.bind FOk.unwrapOr (FOk.bind FOk.unwrapOr ?_)
      refine FOk.ite_pos (by rw [← hl0, ← hl1]; simpa using hlen)
        (FOk.bind fk6 ?_)
      exact FOk.ite_pos trivial fk9
    · rw [ite_eq_right hlen] at z4
      exact absurd z4 (AM.Never.fail_any _ _ _)

theorem consBlockInds_run_x {p₁ : Ind.BlockShape} {p₁P : ConLeche.BlockShape} (isRec : Bool) :
    ∀ (cvs : List CValH) (cvsP : List ConstantVal) (i : Nat) (fe : EnvV) (env : Env)
      {s s' : σ} {fe' : EnvV}, StateOK s →
      KOK Pf env fe s →
      dShape (IndCtx.store s) p₁ = some p₁P → cvs.mapM (Store.decCV (IndCtx.store s)) = some cvsP →
      EnvRel Pf env fe (IndCtx.store s) → (∀ cv ∈ cvsP, Pf.find? cv.name = none) →
      (∀ cv ∈ cvsP, FamilyFree env cv.name) →
      Ind.consBlockInds p₁ isRec cvs i fe s = .ok (fe', s') →
      PStep s s' ∧ (IndCtx.store s') = (IndCtx.store s) ∧
        EnvRel Pf (ConLeche.consBlockInds p₁P isRec cvsP i env) fe' (IndCtx.store s) ∧
        (∃ ovs : List CInfoH, fe'.ovl = ovs ++ fe.ovl ∧ ovs.length = cvs.length) ∧
        KOK Pf (ConLeche.consBlockInds p₁P isRec cvsP i env) fe' s'
  | [], cvsP, i, fe, env, s, s', fe', hok, hk, _, hcvs, h, _, _, hrun => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hcvs
    subst hcvs
    simp only [Ind.consBlockInds] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨PStep.refl hok, rfl, ?_, ⟨[], rfl, rfl⟩, ?_⟩
    · simp only [ConLeche.consBlockInds]
      exact h
    · simp only [ConLeche.consBlockInds]
      exact hk
  | cv :: rest, cvsP, i, fe, env, s, s', fe', hok, hk, hp, hcvs, h, hfr, hnf, hrun => by
    obtain ⟨cvP, restP, rfl, hcv, hrest⟩ := mapM_option_cons_inv hcvs
    simp only [Ind.consBlockInds] at hrun
    obtain ⟨caps, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨q1, e1, hcaps⟩ := blockCapsAt_run hok hp k1
    rw [e1] at hcaps
    have hci : Store.decCI (IndCtx.store s) (.indInfo cv caps) =
        some (.indInfo cvP (ConLeche.blockCapsAt p₁P i isRec)) := by
      simp only [Store.decCI, hcv, hcaps, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    have hfr0 : Pf.find? (ConstantInfo.indInfo cvP (ConLeche.blockCapsAt p₁P i isRec)).name =
        none := hfr cvP List.mem_cons_self
    obtain ⟨_, s2, kb, z2⟩ := AM.bind_ok z1
    obtain rfl : s2 = IndCtx.bumpGen s1 := AM.modify_ok (f := IndCtx.bumpGen) kb
    have qb : PStep s1 (IndCtx.bumpGen s1) := PStep.bump q1.ok
    have eb : IndCtx.store (IndCtx.bumpGen s1) = IndCtx.store s1 := hI.store_bump s1
    have hpush : EnvRel Pf _ (fe.push (CInfoH.indInfo cv caps)) (IndCtx.store s) :=
      EnvRel.push_bi' hok.wf h hci hfr0
    obtain ⟨q2, e2, h2, ⟨ovs, hovs, hlen⟩, hk2⟩ := consBlockInds_run_x isRec rest restP (i + 1) _ _ qb.ok
      ((hI (σ := σ)).kept (V' := fe.push (CInfoH.indInfo cv caps)) (q1.kok Pf env fe hk) h.ext hpush.ext rfl
        (by rw [e1]; exact hpush.ienv) (((hI (σ := σ)).recs hk).consInd _ _ _ (hnf cvP List.mem_cons_self)))
      (by rw [eb, e1]; exact hp) (by rw [eb, e1]; exact hrest)
      (by rw [eb, e1]; exact hpush)
      (fun c hc => hfr c (List.mem_cons_of_mem _ hc)) (fun c hc => (hnf c (List.mem_cons_of_mem _ hc)).cons (fun _ _ _ e => nomatch e)) z2
    simp only [ConLeche.consBlockInds]
    refine ⟨q1.trans (qb.trans q2), by rw [e2, eb, e1], by rw [← e1, ← eb]; exact h2,
      ⟨ovs ++ [CInfoH.indInfo cv caps], ?_, ?_⟩, hk2⟩
    ·
      rw [hovs]
      simp [EnvV.push, EnvV.pushOvl]
    · simp [hlen]

theorem checkBlockInds_specK_x {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape) (isRec : Bool)
    (hdn : ∀ ms ∈ pP.members, ms.declared.name = ms.cvT.name) :
    ∀ (s₀ s' : σ) (r : EnvV × Ind.BlockShape), CheckOK Pf env fe s₀ →
      (dShape (IndCtx.store s₀) p = some pP ∧ EnvRel Pf env fe (IndCtx.store s₀)) →
      Ind.checkBlockInds .verified fe p isRec s₀ = .ok (r, s') →
      CoreStep Pf env fe s₀ s' ∧
      ∃ v : Env × ConLeche.BlockShape,
        ((EnvRel Pf v.1 r.1 (IndCtx.store s') ∧ dShape (IndCtx.store s') r.2 = some v.2 ∧
        (∀ m ∈ pP.members, resolves env m.cvT.type = true) ∧
        ∃ ovs : List CInfoH, r.1.ovl = ovs ++ fe.ovl ∧ 0 < ovs.length ∧
          ovs.length = p.members.length) ∧
          FOk (ConLeche.checkBlockInds (pureOps .verified) env pP isRec) v) ∧
        KOK Pf v.1 r.1 s' := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hp, hfe⟩ := hpre
  obtain ⟨ms, rs, nP, el, sP, lg, ip, fl⟩ := pP
  have hfl := dShape_flags hp
  obtain ⟨hms, hrs, rfl, hel, hsP, rfl, rfl⟩ := dShape_inv hp
  dsimp only at hms hrs hel hsP hfl hdn
  subst hfl
  simp only [Ind.checkBlockInds] at hrun
  cases hmem : p.members with
  | nil =>
    rw [hmem] at hrun
    exact absurd hrun (fun h => AM.fail_ok h)
  | cons ms₀ rest =>
  rw [hmem] at hrun hms
  obtain ⟨ms₀P, restP, rfl, hm0, hrestP⟩ := mapM_option_cons_inv hms
  dsimp only at hrun
  obtain ⟨t1, s₁, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨c1, ⟨cvTa₀P, s0P⟩, ⟨h1a, h1b, hw1, hr1⟩, fk1⟩ := checkBlockTele_specF fe henv
    p.nP ms₀ ms₀P s₀ s₁ t1 hok hm0 k1
  obtain ⟨cvTa₀, s0⟩ := t1
  dsimp only at h1a h1b z1
  obtain ⟨cvs, s₂, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨c2, cvsP, ⟨h2, hw2, hr2⟩, fk2⟩ := checkBlockTeles_specF fe henv p.nP rest
    restP s₁ s₂ cvs c1.ok (dMember_ext.list c1.ext _ _ hrestP) k2
  have x12 := c2.ext
  obtain ⟨u3, s₃, k3, z3⟩ := AM.bind_ok z2
  obtain ⟨c3, u3v, -, fk3⟩ := checkBlockAgree_specF fe henv p.nP cvTa₀ cvTa₀P s0 s0P
    hw1 cvs cvsP hw2 s₂ s₃ u3 c2.ok
    ⟨denoteCV_ext_bi' h1a x12, denoteL_ext_bi' h1b x12, h2⟩ k3
  have c13 := c1.trans (c2.trans c3)
  obtain ⟨p₁, s₄, k4, z4⟩ := AM.bind_ok z3
  obtain ⟨c4, hp₁⟩ := BlockShape.withSort_spec fe p
    ⟨ms₀P :: restP, rs, p.nP, el, sP, p.large, p.isProp, p.flags⟩ s0 s0P s₃ s₄ p₁
    c3.ok ⟨dShape_ext c13.ext _ _ hp, denoteL_ext_bi' h1b (c2.ext.trans c3.ext)⟩ k4
  have c14 := c13.trans c4
  obtain ⟨fe₁, s₅, k5, z5⟩ := AM.bind_ok z4
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z5
  have hdecl : ((ms₀ :: rest).map (·.declared)).mapM (Store.decCV (IndCtx.store s₄)) =
      some ((ms₀P :: restP).map (·.declared)) := by
    exact declared_denote (dMember_ext.list c14.ext _ _ (mapM_option_cons hm0 hrestP))
  have hfresh : ∀ cv ∈ (ms₀P :: restP).map (·.declared), Pf.find? cv.name = none := by
    intro cv hcv
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hcv
    rw [hdn m hm]
    refine find_none_of_ext_bi' hfe.ext ?_
    rcases List.mem_cons.mp hm with rfl | hm
    · exact checkBlockTele_fresh_bi' fk1
    · exact checkBlockTeles_fresh_bi' fk2 m hm
  have hnofam : ∀ cv ∈ (ms₀P :: restP).map (·.declared), FamilyFree env cv.name := by
    intro cv hcv
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hcv
    refine ((hI (σ := σ)).recs c14.ok.kok).tele.free ?_
    rw [hdn m hm]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact checkBlockTele_fresh_bi' fk1
    · exact checkBlockTeles_fresh_bi' fk2 m hm
  obtain ⟨q5, e5, hrel5, ⟨ovs, hovs, hlen⟩, hkok5⟩ :=
    consBlockInds_run_x isRec _ _ 0 fe env c14.ok.state c14.ok.kok
      hp₁ hdecl (EnvRel.ofCheck c14.ok) hfresh hnofam k5
  refine ⟨c14.trans (q5.toCore c14.ok), (ConLeche.consBlockInds (ConLeche.BlockShape.withSort
      ⟨ms₀P :: restP, rs, p.nP, el, sP, p.large, p.isProp, p.flags⟩ s0P) isRec
      ((ms₀P :: restP).map (·.declared)) 0 env,
      ConLeche.BlockShape.withSort ⟨ms₀P :: restP, rs, p.nP, el, sP, p.large, p.isProp, p.flags⟩ s0P),
    ⟨⟨by rw [e5]; exact hrel5, by rw [e5]; exact hp₁, List.forall_mem_cons.mpr ⟨hr1, hr2⟩, ovs, hovs, ?_, ?_⟩, ?_⟩,
    hkok5⟩
  ·
    rw [hlen]
    simp
  ·
    rw [hlen]
    simp
  · unfold ConLeche.checkBlockInds
    exact FOk.bind fk1 (FOk.bind fk2 (FOk.bind fk3 (FOk.pure _)))

theorem checkBlockInds_spec_x {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape) (isRec : Bool)
    (hdn : ∀ ms ∈ pP.members, ms.declared.name = ms.cvT.name) :
    CSpecF σ Pf env fe
      (fun st => dShape st p = some pP ∧ EnvRel Pf env fe st)
      (Ind.checkBlockInds .verified fe p isRec)
      (fun st r v => EnvRel Pf v.1 r.1 st ∧ dShape st r.2 = some v.2 ∧
        (∀ m ∈ pP.members, resolves env m.cvT.type = true) ∧
        ∃ ovs : List CInfoH, r.1.ovl = ovs ++ fe.ovl ∧ 0 < ovs.length ∧
          ovs.length = p.members.length)
      (ConLeche.checkBlockInds (pureOps .verified) env pP isRec) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hstep, v, hv, -⟩ := checkBlockInds_specK_x fe henv p pP isRec hdn s₀ s' r hok hpre hrun
  exact ⟨hstep, v, hv⟩

theorem checkBlockInds_kok_x {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape) (isRec : Bool)
    (hdn : ∀ ms ∈ pP.members, ms.declared.name = ms.cvT.name) :
    ∀ (s₀ s' : σ) (r : EnvV × Ind.BlockShape), CheckOK Pf env fe s₀ →
      (dShape (IndCtx.store s₀) p = some pP ∧ EnvRel Pf env fe (IndCtx.store s₀)) →
      Ind.checkBlockInds .verified fe p isRec s₀ = .ok (r, s') →
      ∃ env₁, EnvRel Pf env₁ r.1 (IndCtx.store s') ∧ KOK Pf env₁ r.1 s' := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨-, v, ⟨⟨hrel, -, -⟩, -⟩, hkok⟩ :=
    checkBlockInds_specK_x fe henv p pP isRec hdn s₀ s' r hok hpre hrun
  exact ⟨v.1, hrel, hkok⟩

/-! ## Stage 1b: the constructors, and the positivity check -/

theorem BlockShape.nestCtx_spec (p : Ind.BlockShape) (pP : ConLeche.BlockShape)
    (fvs : List Handle) (fvsP : List Expr) (find? : ConLeche.Name → Option ConstantInfo) :
    PSpec σ (fun st => dShape st p = some pP ∧ denoteEList st fvs = some fvsP)
      (Ind.BlockShape.nestCtx p fvs)
      (fun st r => dCtx st find? r = some (pP.nestCtx fvsP find?)) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hp, hfvs⟩ := hpre
  have hnames := BlockShape.memberNames_spec hp
  have hlps := BlockShape.lps_spec hp
  have hnI := BlockShape.nIdxs_spec hp
  have hform : p.formers.mapM (Store.decCV (IndCtx.store s₀)) = some pP.formers := by
    obtain ⟨hms, -⟩ := dShape_inv hp
    simp only [Ind.BlockShape.formers, ConLeche.BlockShape.formers]
    clear hrun hnI
    generalize pP.members = ys at hms ⊢
    generalize p.members = xs at hms
    induction xs generalizing ys with
    | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hms
      subst hms; rfl
    | cons x xs ih =>
      obtain ⟨y, ys', rfl, hy, hys⟩ := mapM_option_cons_inv hms
      exact mapM_option_cons (dMember_inv hy).1 (ih ys' hys)
  have hbd := BlockShape.boundedProp_spec hp
  obtain ⟨ms, rs, nP, el, sP, lg, ip, fl⟩ := pP
  obtain ⟨-, -, rfl, -, hsP, rfl, rfl⟩ := dShape_inv hp
  dsimp only at hsP
  simp only [Ind.BlockShape.nestCtx] at hrun
  obtain ⟨lv, s₁, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hlv⟩ := paramLevels_spec p.lps _ s₀ s₁ lv hok hlps k1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
  refine ⟨p1, ?_⟩
  have x := p1.ext
  simp only [dCtx, denoteNListE_ext_bi' x _ _ hnames, denoteNListE_ext_bi' x _ _ hlps,
    denoteEList_ext_bi' x _ _ hfvs, denoteL_ext_bi' hsP x, hlv, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, ite_true, ConLeche.BlockShape.nestCtx, hnI,
    dExt_denoteCV.list x _ _ hform, hbd]
  rfl

theorem checkBlockCtors_specF_b {env : Env} (fe₀ fe : EnvV)
    (henv : EnvWF env)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape) (env₀ : Env)
    (hb₀ : fe₀.base = fe.base) :
    ∀ (mss : List Ind.MemberShape) (mssP : List ConLeche.MemberShape),
    (∀ ms ∈ mssP, Expr.WScoped 0 ms.cvT.type) →
    CSpecF σ Pf env fe
      (fun st => dShape st p = some pP ∧ mss.mapM (dMember st) = some mssP ∧
        IFEnvOKS env₀ fe₀ st)
      (Ind.checkBlockCtors .verified fe₀ fe p mss)
      (fun _ _ _ => ∀ m ∈ mssP, ∀ c ∈ m.ctors, resolves env c.1.type = true)
      (ConLeche.checkBlockCtors (pureOps .verified) env₀ env pP mssP) := by
  intro mss
  induction mss with
  | nil =>
    intro mssP _ s₀ s' r hok hpre hrun
    obtain ⟨-, hms, -⟩ := hpre
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hms
    subst hms
    simp only [Ind.checkBlockCtors] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, (), (fun _ h => nomatch h), by
      simp only [ConLeche.checkBlockCtors]; exact FOk.pure _⟩
  | cons ms rest ih =>
    intro mssP hws s₀ s' r hok hpre hrun
    obtain ⟨hp, hms, hok₀⟩ := hpre
    obtain ⟨msP, restP, rfl, hm, hrest⟩ := mapM_option_cons_inv hms
    obtain ⟨cvT, dv, nI, csP⟩ := msP
    obtain ⟨hcvT, rfl, hcs, -⟩ := dMember_inv hm
    dsimp only at hcvT hcs
    have hlps := BlockShape.lps_spec hp
    obtain ⟨mm, rs, nP, el, sP, lg, ip⟩ := pP
    obtain ⟨-, -, rfl, -, hsP, rfl, rfl⟩ := dShape_inv hp
    dsimp only at hsP
    simp only [Ind.checkBlockCtors] at hrun
    obtain ⟨t1, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨c1, _, hr1, fk1⟩ := checkSumCtors_specF_b fe₀ fe henv
      ms.cvT.name cvT.name p.lps _ p.nP ms.nIdx p.resSort sP p.isProp p.large ms.cvT cvT env₀
      ms.ctors csP (ConLeche.Cached.ws0_hasFvar (hws _ List.mem_cons_self)) hb₀ s₀ s₁ t1 hok
      ⟨denoteCV_name_bi' hcvT, hlps, hsP, hcvT, by rw [← dCtors_eq_denoteCtors_bi']; exact hcs,
        hok₀⟩ k1
    have x1 := c1.ext
    obtain ⟨c2, _, hr2, fk2⟩ := ih restP
      (fun cv h => hws cv (List.mem_cons_of_mem _ h)) s₁ s' r c1.ok
      ⟨dShape_ext x1 _ _ hp, dMember_ext.list x1 _ _ hrest, IFEnvOKS.mono_bi' hb₀ hok₀ c1⟩ z1
    refine ⟨c1.trans c2, (), List.forall_mem_cons.mpr ⟨hr1, hr2⟩, ?_⟩
    unfold ConLeche.checkBlockCtors
    exact FOk.bind fk1 fk2

theorem checkBlockCtors_types {μ : CheckMode} {env₀ env : Env} {q : ConLeche.BlockShape}
    {l : List ConLeche.MemberShape}
    (h : FOk (ConLeche.checkBlockCtors (pureOps μ) env₀ env q l) ()) :
    ∀ ctorList ∈ l.map (·.ctors), ∀ c ∈ ctorList, Expr.WScoped 0 c.1.type := by
  exact ConLeche.Cached.checkBlockCtors_types h

theorem checkAbsCtorSorts_specF {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (ctx : Ind.NestCtx) (ctxP : ConLeche.NestCtx) (isProp : Bool)
    (hprop : isProp = Level.isEquiv ctxP.sort .zero) :
    ∀ (cs : List (CValH × Nat)) (csP : List (ConstantVal × Nat))
      (os : List (List Ind.NestFieldKind × Handle)) (osP : List (List ConLeche.NestFieldKind × Expr)),
    (∀ o ∈ osP, Expr.WScoped (ctxP.hiAt 0) o.2) →
    CSpecF σ Pf env fe
      (fun st => dCtx st ctxP.find? ctx = some ctxP ∧ dCtors st cs = some csP ∧
        os.mapM (dOut st) = some osP)
      (Ind.checkAbsCtorSorts .verified fe ctx isProp cs os) (fun _ _ _ => True)
      (ConLeche.checkAbsCtorSorts (pureOps .verified) env ctxP csP osP) := by
  intro cs
  induction cs with
  | nil =>
    intro csP os osP _ s₀ s' r hok hpre hrun
    obtain ⟨-, hcs, -⟩ := hpre
    simp only [dCtors, List.mapM_nil, Option.pure_def, Option.some.injEq] at hcs
    subst hcs
    simp only [Ind.checkAbsCtorSorts] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, (), trivial, by
      simp only [ConLeche.checkAbsCtorSorts]; exact FOk.pure ()⟩
  | cons c cs ih =>
    intro csP os osP hws s₀ s' r hok hpre hrun
    obtain ⟨hctx, hcs, hos⟩ := hpre
    obtain ⟨cP, csP', rfl, hc, hcs'⟩ := mapM_option_cons_inv hcs
    cases os with
    | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hos
      subst hos
      simp only [Ind.checkAbsCtorSorts] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨CoreStep.refl hok, (), trivial, by
        simp only [ConLeche.checkAbsCtorSorts]; exact FOk.pure ()⟩
    | cons o os =>
    obtain ⟨oP, osP', rfl, ho, hos'⟩ := mapM_option_cons_inv hos
    obtain ⟨cv, hcv, rfl⟩ : ∃ cv, Store.decCV (IndCtx.store s₀) c.1 = some cv ∧ cP = (cv, c.2) := by
      simp only [dCtor, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, rfl⟩ := hc
      exact ⟨x, hx, rfl⟩
    obtain ⟨tyN, htyN, rfl⟩ : ∃ tyN, Store.decodeE (IndCtx.store s₀) o.2 = some tyN ∧
        oP = (o.1.map kindOf, tyN) := by
      simp only [dOut, Option.map_eq_some_iff] at ho
      obtain ⟨x, hx, rfl⟩ := ho
      exact ⟨x, hx, rfl⟩
    have hW : Expr.WScoped (ctxP.hiAt 0) tyN := hws _ List.mem_cons_self
    obtain ⟨namesP, lpsP, paramsP, sortP, _, hceq, hn, hl, -, hsort, -, _⟩ := dCtx_inv hctx
    have hl' : denoteNList (IndCtx.store s₀) ctx.lps = some ctxP.lps := by rw [hceq]; exact hl
    have hsort' : Store.decodeL (IndCtx.store s₀) ctx.sort = some ctxP.sort := by
      rw [hceq]; exact hsort
    have hhi : ctx.hiAt 0 = ctxP.hiAt 0 := by
      rw [hceq]
      simp [Ind.NestCtx.hiAt, ConLeche.NestCtx.hiAt, denoteNList_length_bi' _ _ hn]
    simp only [Ind.checkAbsCtorSorts] at hrun
    obtain ⟨b, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨h1s, hb⟩ := allLevelParamsDefined_run_bi' hok.state hl' htyN k1
    have c1 := coreStep_of_store hok h1s
    obtain ⟨hbt, z2⟩ := AM.dunless_ok AM.Never.fail_any z1
    obtain ⟨oq, s₂, k2, z3⟩ := AM.bind_ok z2
    obtain ⟨p2, hoq⟩ := openPisAtFvarsF_run_bi' c1.ok.state
      (denote_ext_bi' htyN c1.ext) k2
    obtain ⟨xq, s₃, k3, z4⟩ := AM.bind_ok z3
    obtain ⟨rfl, hs3⟩ := unwrapOr_ok k3
    subst s₃
    obtain ⟨fvs, rest⟩ := xq
    obtain ⟨xsP, xP, hxq, hxs, -⟩ := denoteOpen_some_inv_bi' hoq
    rw [hhi] at hxq
    have c2 := c1.trans (p2.toCore c1.ok)
    obtain ⟨u5, s₅, k5, z5⟩ := AM.bind_ok z4
    have hfvsc := openers_typeD_WScoped hxq hW
    obtain ⟨c5, u5v, -, fk5⟩ := checkStructFieldSortsI_specF fe henv isProp false ctx.sort
      ctxP.sort (ctx.hiAt 0) fvs [] xsP [] c.2 (by rw [hhi]; exact hfvsc) s₂ s₅ u5 c2.ok
      ⟨denoteL_ext_bi' hsort' c2.ext, hxs, rfl⟩ k5
    have c25 := c2.trans c5
    obtain ⟨c6, u6, -, fk6⟩ := ih csP' os osP' (fun y hy => hws y (List.mem_cons_of_mem _ hy))
      s₅ s' r c5.ok ⟨dCtx_ext _ c25.ext _ _ hctx, dCtors_ext c25.ext _ _ hcs',
        dOut_ext.list c25.ext _ _ hos'⟩ z5
    refine ⟨c25.trans c6, (), trivial, ?_⟩
    rw [hb] at hbt
    unfold ConLeche.checkAbsCtorSorts
    simp only [hxq]
    refine FOk.ite_pos hbt (FOk.bind FOk.unwrapOr ?_)
    rw [← hprop, ← hhi]
    exact FOk.bind fk5 fk6

theorem checkAbsCtorSortsAll_specF {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (ctx : Ind.NestCtx) (ctxP : ConLeche.NestCtx) (isProp : Bool)
    (hprop : isProp = Level.isEquiv ctxP.sort .zero) :
    ∀ (css : List (List (CValH × Nat))) (cssP : List (List (ConstantVal × Nat)))
      (oss : List (List (List Ind.NestFieldKind × Handle)))
      (ossP : List (List (List ConLeche.NestFieldKind × Expr))),
    (∀ os ∈ ossP, ∀ o ∈ os, Expr.WScoped (ctxP.hiAt 0) o.2) →
    CSpecF σ Pf env fe
      (fun st => dCtx st ctxP.find? ctx = some ctxP ∧ css.mapM (dCtors st) = some cssP ∧
        dOutss st oss = some ossP)
      (Ind.checkAbsCtorSortsAll .verified fe ctx isProp css oss) (fun _ _ _ => True)
      (ConLeche.checkAbsCtorSortsAll (pureOps .verified) env ctxP cssP ossP) := by
  intro css
  induction css with
  | nil =>
    intro cssP oss ossP _ s₀ s' r hok hpre hrun
    obtain ⟨-, hcs, -⟩ := hpre
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hcs
    subst hcs
    simp only [Ind.checkAbsCtorSortsAll] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, (), trivial, by
      simp only [ConLeche.checkAbsCtorSortsAll]; exact FOk.pure ()⟩
  | cons cs css ih =>
    intro cssP oss ossP hws s₀ s' r hok hpre hrun
    obtain ⟨hctx, hcss, hoss⟩ := hpre
    simp only [dOutss] at hoss
    obtain ⟨csP, cssP', rfl, hc, hcss'⟩ := mapM_option_cons_inv hcss
    cases oss with
    | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hoss
      subst hoss
      simp only [Ind.checkAbsCtorSortsAll] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨CoreStep.refl hok, (), trivial, by
        simp only [ConLeche.checkAbsCtorSortsAll]; exact FOk.pure ()⟩
    | cons os oss =>
    obtain ⟨osP, ossP', rfl, ho, hoss'⟩ := mapM_option_cons_inv hoss
    simp only [Ind.checkAbsCtorSortsAll] at hrun
    obtain ⟨u1, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨c1, u1v, -, fk1⟩ := checkAbsCtorSorts_specF fe henv ctx ctxP isProp hprop cs csP
      os osP (hws osP List.mem_cons_self) s₀ s₁ u1 hok ⟨hctx, hc, ho⟩ k1
    have x1 := c1.ext
    obtain ⟨c2, u2, -, fk2⟩ := ih cssP' oss ossP' (fun y hy => hws y (List.mem_cons_of_mem _ hy))
      s₁ s' r c1.ok ⟨dCtx_ext _ x1 _ _ hctx, dCtors_ext.list x1 _ _ hcss',
        dOutss_ext x1 _ _ hoss'⟩ z1
    refine ⟨c1.trans c2, (), trivial, ?_⟩
    unfold ConLeche.checkAbsCtorSortsAll
    exact FOk.bind fk1 fk2

/-! ## Stage 2: the tail -/

theorem checkBlockIdxSorts_specF {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape) :
    ∀ (mss : List Ind.MemberShape) (mssP : List ConLeche.MemberShape),
    (∀ ms ∈ mssP, Expr.WScoped 0 ms.cvT.type) →
    CSpecF σ Pf env fe
      (fun st => dShape st p = some pP ∧ mss.mapM (dMember st) = some mssP)
      (Ind.checkBlockIdxSorts .verified fe p mss)
      (fun _ _ _ => True)
      (ConLeche.checkBlockIdxSorts (pureOps .verified) env pP mssP) := by
  intro mss
  induction mss with
  | nil =>
    intro mssP _ s₀ s' r hok hpre hrun
    obtain ⟨-, hms⟩ := hpre
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hms
    subst hms
    simp only [Ind.checkBlockIdxSorts] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, (), trivial, by
      simp only [ConLeche.checkBlockIdxSorts]; exact FOk.pure _⟩
  | cons ms rest ih =>
    intro mssP hws s₀ s' r hok hpre hrun
    obtain ⟨hp, hms⟩ := hpre
    obtain ⟨msP, restP, rfl, hm, hrest⟩ := mapM_option_cons_inv hms
    obtain ⟨cvT, dv, nI, csP⟩ := msP
    obtain ⟨hcv, rfl, -, -⟩ := dMember_inv hm
    obtain ⟨mm, rs, nP, el, sP, lg, ip⟩ := pP
    obtain ⟨-, -, rfl, -, hsP, rfl, rfl⟩ := dShape_inv hp
    dsimp only at hsP hcv
    have hw : Expr.WScoped 0 cvT.type := hws _ List.mem_cons_self
    simp only [Ind.checkBlockIdxSorts] at hrun
    obtain ⟨oq, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hoq⟩ := openPisAtFvarsF_run_bi' hok.state (denoteCV_type_bi' hcv) k1
    obtain ⟨tq, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨rfl, hs2⟩ := unwrapOr_ok k2
    subst s₂
    obtain ⟨fvs, b⟩ := tq
    obtain ⟨xsP, xP, htq, hxs, -⟩ := denoteOpen_some_inv_bi' hoq
    have c1 := p1.toCore hok
    obtain ⟨is, s₃, k3, z3⟩ := AM.bind_ok z2
    have hxPos : ∀ (i : Nat) (x : Expr), (xsP.drop p.nP)[i]? = some x →
        Expr.WScoped (p.nP + i) x.fvarTypeD := by
      intro i x hx
      rw [List.getElem?_drop] at hx
      have := openers_typeD_WScoped htq hw (p.nP + i) x hx
      simpa using this
    obtain ⟨c3, _, _, fk3⟩ := checkStructFieldSortsI_specF fe henv true false p.resSort sP
      p.nP (fvs.drop p.nP) [] (xsP.drop p.nP) [] ms.nIdx hxPos s₁ s₃ is c1.ok
      ⟨denoteL_ext_bi' hsP c1.ext, denoteEList_drop_bi' hxs p.nP, rfl⟩ k3
    have c13 := c1.trans c3
    obtain ⟨c4, _, _, fk4⟩ := ih restP (fun cv h => hws cv (List.mem_cons_of_mem _ h))
      s₃ s' r c3.ok ⟨dShape_ext c13.ext _ _ hp, dMember_ext.list c13.ext _ _ hrest⟩ z3
    refine ⟨c13.trans c4, (), trivial, ?_⟩
    unfold ConLeche.checkBlockIdxSorts
    simp only [htq]
    exact FOk.bind FOk.unwrapOr (FOk.bind fk3 fk4)

theorem consBlockCtors_spec_x {st : Store} (hwf : Store.WF st) (nP : Nat) :
    ∀ (css : List (Handle × List (CValH × Nat)))
      (cssP : List (ConLeche.Name × List (ConstantVal × Nat)))
      (fe : EnvV) (env : Env), css.mapM (dGroup st) = some cssP → EnvRel Pf env fe st →
      (∀ g ∈ cssP, ∀ c ∈ g.2, Pf.find? c.1.name = none) →
      InstRel Pf (fun e => e = ConLeche.consBlockCtors nP cssP env) st
        (Ind.consBlockCtors nP css fe)
  | [], cssP, fe, env, hcss, hfe, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hcss
    subst hcss
    simp only [ConLeche.consBlockCtors, Ind.consBlockCtors]
    exact ⟨env, hfe, rfl⟩
  | cs :: css, cssP, fe, env, hcss, hfe, hfr => by
    obtain ⟨gP, cssP', rfl, hg, hcss'⟩ := mapM_option_cons_inv hcss
    obtain ⟨T, cs⟩ := cs
    simp only [dGroup] at hg
    cases hT : Store.decodeN st T with
    | none => rw [hT] at hg; simp at hg
    | some TP =>
    cases hcs : dCtors st cs with
    | none => rw [hT, hcs] at hg; simp at hg
    | some csP =>
    rw [hT, hcs] at hg
    obtain rfl := (Option.some.inj hg).symm
    rw [dCtors_eq_denoteCtors_bi'] at hcs
    simp only [ConLeche.consBlockCtors, Ind.consBlockCtors]
    exact consBlockCtors_spec_x hwf nP css cssP' _ _ hcss'
      (consSumCtors_rel_bi' hwf nP hT cs csP fe env hcs hfe (hfr _ List.mem_cons_self))
      (fun g hg => hfr g (List.mem_cons_of_mem _ hg))

theorem blockNestCtx_spec {env : Env} (fe : EnvV) (henv : EnvWF env)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape)
    (hT : ∀ cv ∈ pP.formers, Expr.WScoped 0 cv.type) :
    CSpecF σ Pf env fe
      (fun st => dShape st p = some pP)
      (Ind.blockNestCtx p)
      (fun st r v => dCtx st env.find? r.1 = some v.1 ∧ denoteEList st r.2 = some v.2 ∧
        NestCtxOk v.1 ∧ (∀ x ∈ v.2, Expr.WScoped (v.1.hiAt 0) x ∧ ∃ i ty, x = .fvar i ty) ∧
        (∀ x ∈ v.1.params, Expr.WScoped (v.1.hiAt 0) x) ∧ v.1.params.length = v.1.nP ∧
        ConLeche.nestHoles v.1 = some v.2 ∧ v.1.nP = pP.nP ∧ v.1.hiAt 0 ≤ 2 ^ 29)
      (ConLeche.blockNestCtx (m := CheckM) pP env.find?) := by
  intro s₀ s' r hok hp hrun
  have hcvs : p.formers.mapM (Store.decCV (IndCtx.store s₀)) = some pP.formers := by
    obtain ⟨hms, -⟩ := dShape_inv hp
    simp only [Ind.BlockShape.formers, ConLeche.BlockShape.formers]
    clear hrun
    generalize pP.members = ys at hms ⊢
    generalize p.members = xs at hms
    induction xs generalizing ys with
    | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hms
      subst hms; rfl
    | cons x xs ih =>
      obtain ⟨y, ys', rfl, hy, hys⟩ := mapM_option_cons_inv hms
      exact mapM_option_cons (dMember_inv hy).1 (ih ys' hys)
  simp only [Ind.blockNestCtx] at hrun
  generalize hfm : p.formers = cvs at hrun hcvs
  generalize hfP : pP.formers = cvsP at hcvs hT
  cases cvs with
  | nil => exact absurd hrun (fun h => AM.fail_ok h)
  | cons cv0 rest =>
  obtain ⟨cv0P, restP, rfl, hcv0, -⟩ := mapM_option_cons_inv hcvs
  have hnP : p.nP = pP.nP := (dShape_inv hp).2.2.1
  dsimp only at hrun
  obtain ⟨o, s₁, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, ho⟩ := openPisAtFvarsF_run_bi' hok.state (denoteCV_type_bi' hcv0) k1
  obtain ⟨pq, s₂, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨rfl, hs2⟩ := unwrapOr_ok k2
  subst s₂
  obtain ⟨fvs, b⟩ := pq
  obtain ⟨xs, x, hpq, hxs, -⟩ := denoteOpen_some_inv_bi' ho
  rw [hnP] at hpq
  obtain ⟨ctx, s₃, k3, z3⟩ := AM.bind_ok z2
  obtain ⟨p3, hctx⟩ := BlockShape.nestCtx_spec p pP fvs xs env.find? s₁ s₃ ctx p1.ok
    ⟨dShape_ext p1.ext _ _ hp, hxs⟩ k3
  have p13 := p1.trans p3
  obtain ⟨oh, s₄, k4, z4⟩ := AM.bind_ok z3
  obtain ⟨p4, hoh, hlow⟩ := nestHoles_spec (env := env) ctx _ s₃ s₄ oh p13.ok hctx k4
  obtain ⟨holes, s₅, k5, z5⟩ := AM.bind_ok z4
  obtain ⟨rfl, hs5⟩ := unwrapOr_ok k5
  subst s₅
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z5
  obtain ⟨holesP, hnh, hholes⟩ := hoh
  have hw0 : Expr.WScoped 0 cv0P.type := hT _ List.mem_cons_self
  have hne : (pP.nestCtx xs env.find?).names ≠ [] := by
    intro h0
    have h1 : pP.members = [] := by simpa [ConLeche.BlockShape.nestCtx, ConLeche.BlockShape.memberNames] using h0
    simp [ConLeche.BlockShape.formers, h1] at hfP
  have hctxOk : NestCtxOk (pP.nestCtx xs env.find?) :=
    ⟨fun n ci hf => (henv.consts ci (Env.find?_mem hf)).1, fun cv hcv => by
      have : cv ∈ pP.formers := by
        simpa [ConLeche.BlockShape.nestCtx, ConLeche.BlockShape.formers] using hcv
      rw [hfP] at this
      exact ConLeche.Cached.ws0_hasFvar (hT cv this)⟩
  have hparN : ∀ y ∈ xs, Expr.WScoped pP.nP y := by
    intro y hy
    have := (ConLeche.openPisAtFvars_WScoped pP.nP cv0P.type 0 hpq hw0).1 y hy
    rwa [Nat.zero_add] at this
  have hpar : ∀ y ∈ xs, Expr.WScoped ((pP.nestCtx xs env.find?).hiAt 0) y := fun y hy =>
    Expr.WScoped.mono (by simp [ConLeche.NestCtx.hiAt, ConLeche.BlockShape.nestCtx])
      (hparN y hy)
  refine ⟨(p13.trans p4).toCore hok, (pP.nestCtx xs env.find?, holesP),
    ⟨dCtx_ext _ p4.ext _ _ hctx, by rw [denoteEList_eq_mapM]; exact hholes, hctxOk, ConLeche.nestHoles_ok hctxOk hparN hnh, hpar,
      ConLeche.Verify.openPisAtFvars_length _ hpq, hnh, rfl, hlow rfl hne⟩, ?_⟩
  unfold ConLeche.blockNestCtx
  simp only [hfP, List.head?_cons]
  refine FOk.bind FOk.unwrapOr ?_
  simp only [hpq]
  refine FOk.bind FOk.unwrapOr ?_
  simp only [hnh]
  exact FOk.bind FOk.unwrapOr (FOk.pure _)

theorem memberCtors_denote {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    (hp : dShape st p = some pP) : p.memberCtors.mapM (dCtors st) = some pP.memberCtors := by
  obtain ⟨hms, -⟩ := dShape_inv hp
  simp only [Ind.BlockShape.memberCtors, ConLeche.BlockShape.memberCtors]
  generalize pP.members = ys at hms ⊢
  generalize p.members = xs at hms
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hms
    subst hms; rfl
  | cons x xs ih =>
    obtain ⟨y, ys', rfl, hy, hys⟩ := mapM_option_cons_inv hms
    exact mapM_option_cons (dMember_inv hy).2.2.1 (ih ys' hys)

theorem checkBlockPositivity_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape)
    (hT : ∀ cv ∈ pP.formers, Expr.WScoped 0 cv.type)
    (hct : ∀ ctorsA ∈ pP.memberCtors, ∀ c ∈ ctorsA, Expr.WScoped 0 c.1.type) :
    CSpecF σ Pf env fe
      (fun st => dShape st p = some pP)
      (Ind.checkBlockPositivity .verified fe p)
      (fun st r v => dOutss st r.1 = some v.1 ∧ dState st r.2 = some v.2)
      (ConLeche.checkBlockPositivity (pureOps .verified) env env.find? pP) := by
  intro s₀ s' r hok hp hrun
  have hcas := memberCtors_denote hp
  have hcl : ∀ cs ∈ pP.memberCtors, ∀ c ∈ cs, c.1.type.hasFvar = false :=
    fun cs hcs c hc => ConLeche.Cached.ws0_hasFvar (hct cs hcs c hc)
  simp only [Ind.checkBlockPositivity] at hrun
  obtain ⟨t1, s₁, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨c1, ⟨ctxP, holesP⟩, ⟨hctx, hholes, hctxOk, hhw, hpar, -, hnh, -, hlow⟩, fk1⟩ :=
    blockNestCtx_spec fe henv p pP hT s₀ s₁ t1 hok hp k1
  obtain ⟨ctx, holes⟩ := t1
  dsimp only at hctx hholes hhw hpar hnh z1
  have x1 := c1.ext
  obtain ⟨u2, s₂, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨c2, u2v, -, fk2⟩ := nestUniform_spec env.find? ctx ctxP hlow p.memberCtors pP.memberCtors
    s₁ s₂ u2 c1.ok ⟨hctx, dCtors_ext.list x1 _ _ hcas⟩ k2
  have x12 := c1.ext.trans c2.ext
  obtain ⟨t3, s₃, k3, z3⟩ := AM.bind_ok z2
  obtain ⟨c3, ⟨outsP, nsP⟩, ⟨houts, hns, hwN⟩, fk3⟩ := nestRoot_spec henv hctxOk hlow holes holesP
    (fun y hy => (hhw y hy).1) (by rw [ConLeche.nestHoles_length hnh]; exact Nat.le_refl _) hpar
    p.memberCtors pP.memberCtors {} {} [] [] hcl s₂ s₃ t3 c2.ok
    ⟨dCtx_ext _ c2.ext _ _ hctx, denoteEList_ext_bi' c2.ext _ _ hholes,
      dCtors_ext.list x12 _ _ hcas, by simp [dState], by simp [dOutss]⟩ k3
  obtain ⟨outs, ns⟩ := t3
  simp only [List.nil_append] at houts
  dsimp only at houts hns z3
  have x13 := x12.trans c3.ext
  obtain ⟨z, s₄, k4, z4⟩ := AM.bind_ok z3
  obtain ⟨p4, hz⟩ := zeroLevel_run_bi' c3.ok.state k4
  have c4 := p4.toCore c3.ok
  obtain ⟨ov, s₅, k5, z5⟩ := AM.bind_ok z4
  obtain ⟨namesP, lpsP, paramsP, sortP, _, hceq, -, -, -, hsort, -, _⟩ := dCtx_inv hctx
  have hfind : ctxP.find? = env.find? := by rw [hceq]
  have hsort' : Store.decodeL (IndCtx.store s₄) ctx.sort = some ctxP.sort := by
    rw [hceq]; exact denoteL_ext_bi' hsort ((c2.ext.trans c3.ext).trans p4.ext)
  obtain ⟨c5, hov⟩ := lvlEq_crun_bi' c4.ok hsort' hz k5
  have x15 := (x13.trans p4.ext).trans c5.ext
  obtain ⟨u6, s₆, k6, z6⟩ := AM.bind_ok z5
  obtain ⟨c6, u6v, -, fk6⟩ := checkAbsCtorSortsAll_specF fe henv ctx ctxP _ (by rw [hov]; simp)
    p.memberCtors pP.memberCtors outs outsP hwN s₅ s₆ u6 c5.ok
    ⟨by rw [hfind]; exact dCtx_ext _ (((c2.ext.trans c3.ext).trans p4.ext).trans c5.ext) _ _ hctx,
      dCtors_ext.list x15 _ _ hcas, dOutss_ext (p4.ext.trans c5.ext) _ _ houts⟩ k6
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z6
  refine ⟨((((c1.trans c2).trans c3).trans c4).trans c5).trans c6, (outsP, nsP),
    ⟨dOutss_ext ((p4.ext.trans c5.ext).trans c6.ext) _ _ houts,
      dState_ext ((p4.ext.trans c5.ext).trans c6.ext) _ _ hns⟩, ?_⟩
  unfold ConLeche.checkBlockPositivity
  exact FOk.bind fk1 (FOk.bind fk2 (FOk.bind fk3 (FOk.bind fk6 (FOk.pure _))))

end ConLecheX86.Link.Ind
