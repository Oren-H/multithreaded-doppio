-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M4b.Proof.RecCheck
public import ConLecheX86.M4b.Proof.ClassRead
public import ConLecheX86.M4b.Proof.FieldTele
public import ConLecheX86.M4b.Proof.Positivity
public import ConLecheX86.M4b.Proof.BlockRec
public import ConLeche.Verify.Cached.GenRecC
public import ConLeche.Verify.Inductives.GenRecRun
public import ConLeche.Verify.Cached.BlockRunC
import all Init.Data.List.Control
public import ConLecheX86.M4b.Proof.BlockShape
public import ConLecheX86.M4b.Proof.RecFree
public import ConLecheX86.M4b.Proof.PosWalks
public import ConLecheX86.M4b.Proof.StructParts
public import ConLeche.Verify.Inductives.RecCheckScope
public import ConLeche.Cached.ExprOpsC
public import ConLeche.Verify.Cached.IndWalksC
public import ConLeche.Verify.Cached.OpsC
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.NewText
public import ConLecheX86.M4b.Proof.Compat
public import ConLecheX86.M3a.AbstractLink
public import ConLecheX86.M3a.InstListLink
public import ConLecheX86.M3a.Inst1Link

@[expose] public section

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}

section HelpersGR

theorem denote_ext_gr' {st st' : Store} {h : Handle} {e : Expr}
    (hd : st.decodeE h = some e) (hx : Store.Ext st st') : st'.decodeE h = some e :=
  decodeE_ext hx hd

theorem denoteN_ext_gr' {st st' : Store} {c : Handle} {x : ConLeche.Name}
    (hd : st.decodeN c = some x) (hx : Store.Ext st st') : st'.decodeN c = some x :=
  decodeN_ext hx hd

theorem denoteL_ext_gr' {st st' : Store} {c : Handle} {u : Level}
    (hd : st.decodeL c = some u) (hx : Store.Ext st st') : st'.decodeL c = some u :=
  decodeL_ext hx hd

theorem denoteCV_ext_gr' {st st' : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) (hx : Store.Ext st st') : Store.decCV st' cv = some c :=
  decCV_ext hx h

theorem denoteEList_ext_gr' {st st' : Store} (hx : Store.Ext st st') :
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

theorem denoteNListE_ext_gr' {st st' : Store} (hx : Store.Ext st st')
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

theorem denoteCtors_ext_gr' {st st' : Store} (hx : Store.Ext st st') :
    ∀ (cs : List (CValH × Nat)) (csP : List (ConstantVal × Nat)),
      denoteCtors st cs = some csP → denoteCtors st' cs = some csP
  | [], csP, h => h
  | (cv, n) :: cs, csP, h => by
    simp only [denoteCtors] at h ⊢
    cases hcv : Store.decCV st cv with
    | none => rw [hcv] at h; simp at h
    | some c =>
      cases hr : denoteCtors st cs with
      | none => rw [hcv, hr] at h; simp at h
      | some rest =>
        rw [hcv, hr] at h
        rw [denoteCV_ext_gr' hcv hx, denoteCtors_ext_gr' hx cs rest hr]
        exact h

/-- the store read, applied. -/
theorem getStore_apply_gr' (s : σ) : (getStore : AM σ Store) s = .ok (IndCtx.store s, s) := rfl

/-- a program that first reads the store. -/
theorem getStore_bind_gr' {α : Type} (f : Store → AM σ α) (s : σ) :
    ((getStore : AM σ Store) >>= f) s = f (IndCtx.store s) s := rfl

/-- the kind of an expression node (`tagOf`'s answer). -/
def tagN_gr' : NodeE → ETag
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

theorem tagOf_run_gr' {h : Handle} {s s' : σ} {t : ETag}
    (hrun : (tagOf h : AM σ ETag) s = .ok (t, s')) :
    s' = s ∧ ∃ v, (IndCtx.store s).viewE? h = some v ∧ t = tagN_gr' v := by
  unfold tagOf at hrun
  rw [getStore_bind_gr'] at hrun
  revert hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some v =>
    cases v <;> intro hrun <;> obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun <;> exact ⟨rfl, _, rfl, rfl⟩

theorem viewSort_run_gr' {h : Handle} {s s' : σ} {o : Option Handle}
    (hrun : (viewSort h : AM σ (Option Handle)) s = .ok (o, s')) :
    s' = s ∧ ∀ u, o = some u → (IndCtx.store s).viewE? h = some (.sort u) := by
  unfold viewSort at hrun
  rw [getStore_bind_gr'] at hrun
  revert hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hrun; obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, (fun _ h => nomatch h)⟩
  | some v =>
    cases v <;> intro hrun <;> obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun <;>
      exact ⟨rfl, fun _ h => by cases h <;> rfl⟩

theorem viewApp_run_gr' {h : Handle} {s s' : σ} {o : Option (Handle × Handle)}
    (hrun : (viewApp h : AM σ (Option (Handle × Handle))) s = .ok (o, s')) :
    s' = s ∧ ∀ f a, o = some (f, a) → (IndCtx.store s).viewE? h = some (.app f a) := by
  unfold viewApp at hrun
  rw [getStore_bind_gr'] at hrun
  revert hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hrun; obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, fun _ _ h => nomatch h⟩
  | some v =>
    cases v <;> intro hrun <;> obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun <;>
      exact ⟨rfl, fun _ _ h => by cases h <;> rfl⟩

theorem viewFVarTy_run_gr' {h : Handle} {s s' : σ} {o : Option Handle}
    (hrun : (viewFVarTy h : AM σ (Option Handle)) s = .ok (o, s')) :
    s' = s ∧ ∀ t, o = some t → ∃ i, (IndCtx.store s).viewE? h = some (.fvar i t) := by
  unfold viewFVarTy at hrun
  rw [getStore_bind_gr'] at hrun
  revert hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hrun; obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, (fun _ h => nomatch h)⟩
  | some v =>
    cases v <;> intro hrun <;> obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun <;>
      exact ⟨rfl, fun _ h => by cases h <;> exact ⟨_, rfl⟩⟩

theorem viewBind_run_gr' {h : Handle} {s s' : σ} {o : Option (Handle × Handle)}
    (hrun : (viewBind h : AM σ (Option (Handle × Handle))) s = .ok (o, s')) :
    s' = s ∧ ∀ t b, o = some (t, b) → ((IndCtx.store s).viewE? h = some (.lam t b) ∨
      (IndCtx.store s).viewE? h = some (.forallE t b)) := by
  unfold viewBind at hrun
  rw [getStore_bind_gr'] at hrun
  revert hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hrun; obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, fun _ _ h => nomatch h⟩
  | some v =>
    cases v <;> intro hrun <;> obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun <;>
      exact ⟨rfl, fun _ _ h => by cases h <;> simp⟩

theorem failDanglingE_ok_gr' {α : Type} {r : α} {s s' : σ}
    (h : (failDanglingE : AM σ α) s = .ok (r, s')) : False := AM.fail_ok h

/-- an expression handle's view, from its decode. -/
theorem view_of_decode_gr' {st : Store} {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    ∃ v, st.viewE? h = some v := by
  cases e with
  | bvar i => exact ⟨_, decodeE_bvar_inv hd⟩
  | fvar i t => obtain ⟨_, _, -, hv, -⟩ := decodeE_fvar_inv hd; exact ⟨_, hv⟩
  | sort u => obtain ⟨_, hv, -⟩ := decodeE_sort_inv hd; exact ⟨_, hv⟩
  | const n us => obtain ⟨_, _, hv, -⟩ := decodeE_const_inv hd; exact ⟨_, hv⟩
  | app f a => obtain ⟨_, _, hv, -⟩ := decodeE_app_inv hd; exact ⟨_, hv⟩
  | lam t b => obtain ⟨_, _, hv, -⟩ := decodeE_lam_inv hd; exact ⟨_, hv⟩
  | forallE t b => obtain ⟨_, _, hv, -⟩ := decodeE_forallE_inv hd; exact ⟨_, hv⟩
  | letE t v b => obtain ⟨_, _, _, hv, -⟩ := decodeE_letE_inv hd; exact ⟨_, hv⟩
  | lit l =>
    cases l with
    | natVal n => exact ⟨_, decodeE_natLit_inv hd⟩
    | strVal x => obtain ⟨_, hv, -⟩ := decodeE_strLit_inv hd; exact ⟨_, hv⟩
    | byteArrayVal b => obtain ⟨_, hv⟩ := viewE_of_byteArrayVal hd; exact ⟨_, hv⟩
  | proj n i e => obtain ⟨_, _, hv, -⟩ := decodeE_proj_inv hd; exact ⟨_, hv⟩

theorem decE_fvar_gr' {st : Store} (hwf : st.WF) {h t : Handle} {i : Nat} {e : Expr}
    (hv : st.viewE? h = some (.fvar i t)) (hd : st.decodeE h = some e) :
    ∃ et, e = .fvar (Store.numIn st.ctx h i) et ∧ st.decodeE t = some et := by
  rw [decodeE_of_view hwf hv] at hd
  dsimp only at hd
  cases ht : st.decodeE t with
  | none => rw [ht] at hd; simp at hd
  | some et => rw [ht] at hd; simp only [Option.map_some, Option.some.injEq] at hd; exact ⟨et, hd.symm, rfl⟩

theorem decE_forallE_gr' {st : Store} (hwf : st.WF) {h t b : Handle} {e : Expr}
    (hv : st.viewE? h = some (.forallE t b)) (hd : st.decodeE h = some e) :
    ∃ et eb, e = .forallE et eb ∧ st.decodeE t = some et ∧ st.decodeE b = some eb := by
  rw [decodeE_of_view hwf hv] at hd
  dsimp only at hd
  obtain ⟨et, eb, h1, h2, h3⟩ := opt2_eq_some.mp hd
  exact ⟨et, eb, h3.symm, h1, h2⟩

theorem decE_app_gr' {st : Store} (hwf : st.WF) {h f a : Handle} {e : Expr}
    (hv : st.viewE? h = some (.app f a)) (hd : st.decodeE h = some e) :
    ∃ ef ea, e = .app ef ea ∧ st.decodeE f = some ef ∧ st.decodeE a = some ea := by
  rw [decodeE_of_view hwf hv] at hd
  dsimp only at hd
  obtain ⟨ef, ea, h1, h2, h3⟩ := opt2_eq_some.mp hd
  exact ⟨ef, ea, h3.symm, h1, h2⟩

theorem decE_sort_gr' {st : Store} (hwf : st.WF) {h u : Handle} {e : Expr}
    (hv : st.viewE? h = some (.sort u)) (hd : st.decodeE h = some e) :
    ∃ lu, e = .sort lu ∧ st.decodeL u = some lu := by
  rw [decodeE_of_view hwf hv] at hd
  dsimp only at hd
  cases hu : st.decodeL u with
  | none => rw [hu] at hd; simp at hd
  | some lu => rw [hu] at hd; simp only [Option.map_some, Option.some.injEq] at hd; exact ⟨lu, hd.symm, rfl⟩

theorem tagN_fvar_gr' {v : NodeE} (h : tagN_gr' v = ETag.fvar) : ∃ i t, v = .fvar i t := by
  cases v <;> simp [tagN_gr'] at h ⊢

theorem tagN_forallE_gr' {v : NodeE} (h : tagN_gr' v = ETag.forallE) : ∃ t b, v = .forallE t b := by
  cases v <;> simp [tagN_gr'] at h ⊢

theorem tagN_app_gr' {v : NodeE} (h : tagN_gr' v = ETag.app) : ∃ f a, v = .app f a := by
  cases v <;> simp [tagN_gr'] at h ⊢

theorem tagN_sort_gr' {v : NodeE} (h : tagN_gr' v = ETag.sort) : ∃ u, v = .sort u := by
  cases v <;> simp [tagN_gr'] at h ⊢

theorem fvarTypeD_run_gr' {s₀ s' : σ} {h r : Handle} {hP : Expr}
    (hok : StateOK s₀) (hd : (IndCtx.store s₀).decodeE h = some hP)
    (hrun : (fvarTypeD h : AM σ Handle) s₀ = .ok (r, s')) :
    s' = s₀ ∧ (IndCtx.store s₀).decodeE r = some hP.fvarTypeD := by
  unfold fvarTypeD at hrun
  obtain ⟨t, s₁, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_gr' k1
  rcases AM.ite_ok z1 with ⟨htg, z2⟩ | ⟨htg, z2⟩
  · obtain ⟨i, ty, rfl⟩ := tagN_fvar_gr' (by simpa using htg)
    obtain ⟨o, s₂, k2, z3⟩ := AM.bind_ok z2
    obtain ⟨rfl, ho⟩ := viewFVarTy_run_gr' k2
    cases o with
    | none => exact absurd z3 (fun h => failDanglingE_ok_gr' h)
    | some ty' =>
      obtain ⟨i', hv'⟩ := ho ty' rfl
      rw [hv] at hv'
      cases hv'
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
      obtain ⟨et, rfl, het⟩ := decE_fvar_gr' hok.wf hv hd
      exact ⟨rfl, het⟩
  · obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨rfl, ?_⟩
    cases hP with
    | fvar i et =>
      obtain ⟨_, _, -, hv', -⟩ := decodeE_fvar_inv hd
      rw [hv] at hv'; cases hv'; simp [tagN_gr'] at htg
    | _ => exact hd

theorem denoteEList_snoc_gr' {st : Store} {as : List Handle} {a : Handle} {xs : List Expr} {x : Expr}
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

theorem getAppFn_run_gr' : ∀ {fuel : Nat} {s₀ s' : σ} {h r : Handle} {hP : Expr},
    StateOK s₀ → (IndCtx.store s₀).decodeE h = some hP →
    (getAppFn fuel h : AM σ Handle) s₀ = .ok (r, s') →
    s' = s₀ ∧ (IndCtx.store s₀).decodeE r = some hP.getAppFn
  | 0, _, _, _, _, _, _, _, hrun => absurd hrun (fun h => AM.fail_ok h)
  | fuel + 1, s₀, s', h, r, hP, hok, hd, hrun => by
    unfold getAppFn at hrun
    obtain ⟨t, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_gr' k1
    rcases AM.ite_ok z1 with ⟨htg, z2⟩ | ⟨htg, z2⟩
    · obtain ⟨f, a, rfl⟩ := tagN_app_gr' (by simpa using htg)
      obtain ⟨o, s₂, k2, z3⟩ := AM.bind_ok z2
      obtain ⟨rfl, ho⟩ := viewApp_run_gr' k2
      cases o with
      | none => exact absurd z3 (fun h => failDanglingE_ok_gr' h)
      | some p =>
        obtain ⟨f', a'⟩ := p
        have hv' := ho f' a' rfl
        rw [hv] at hv'
        cases hv'
        obtain ⟨ef, ea, rfl, hf, -⟩ := decE_app_gr' hok.wf hv hd
        obtain ⟨h1, h2⟩ := getAppFn_run_gr' hok hf z3
        exact ⟨h1, by simpa [Expr.getAppFn] using h2⟩
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
      refine ⟨rfl, ?_⟩
      cases hP with
      | app ef ea =>
        obtain ⟨_, _, hv', -⟩ := decodeE_app_inv hd
        rw [hv] at hv'; cases hv'; simp [tagN_gr'] at htg
      | _ => exact hd

theorem getAppArgs_run_gr' : ∀ {fuel : Nat} {s₀ s' : σ} {h : Handle} {rs : List Handle} {hP : Expr},
    StateOK s₀ → (IndCtx.store s₀).decodeE h = some hP →
    (getAppArgs fuel h : AM σ (List Handle)) s₀ = .ok (rs, s') →
    s' = s₀ ∧ denoteEList (IndCtx.store s₀) rs = some hP.getAppArgs
  | 0, _, _, _, _, _, _, _, hrun => absurd hrun (fun h => AM.fail_ok h)
  | fuel + 1, s₀, s', h, rs, hP, hok, hd, hrun => by
    unfold getAppArgs at hrun
    obtain ⟨t, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_gr' k1
    rcases AM.ite_ok z1 with ⟨htg, z2⟩ | ⟨htg, z2⟩
    · obtain ⟨f, a, rfl⟩ := tagN_app_gr' (by simpa using htg)
      obtain ⟨o, s₂, k2, z3⟩ := AM.bind_ok z2
      obtain ⟨rfl, ho⟩ := viewApp_run_gr' k2
      cases o with
      | none => exact absurd z3 (fun h => failDanglingE_ok_gr' h)
      | some p =>
        obtain ⟨f', a'⟩ := p
        have hv' := ho f' a' rfl
        rw [hv] at hv'
        cases hv'
        obtain ⟨ef, ea, rfl, hf, ha⟩ := decE_app_gr' hok.wf hv hd
        obtain ⟨as, s₃, k3, z4⟩ := AM.bind_ok z3
        obtain ⟨rfl, h2⟩ := getAppArgs_run_gr' hok hf k3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z4
        exact ⟨rfl, by simpa [Expr.getAppArgs] using denoteEList_snoc_gr' h2 ha⟩
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
      refine ⟨rfl, ?_⟩
      cases hP with
      | app ef ea =>
        obtain ⟨_, _, hv', -⟩ := decodeE_app_inv hd
        rw [hv] at hv'; cases hv'; simp [tagN_gr'] at htg
      | _ => simp [Expr.getAppArgs, denoteEList]

theorem stripPis_some_gr' : ∀ {k : Nat} {s₀ s' : σ} {c : Handle} {cP : Expr}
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
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_gr' k1
    rcases AM.ite_ok z1 with ⟨htg, z2⟩ | ⟨htg, z2⟩
    · obtain ⟨ty, bd, rfl⟩ := tagN_forallE_gr' (by simpa using htg)
      obtain ⟨o, s₂, k2, z3⟩ := AM.bind_ok z2
      obtain ⟨rfl, ho⟩ := viewBind_run_gr' k2
      cases o with
      | none => exact absurd z3 (fun h => failDanglingE_ok_gr' h)
      | some p =>
        obtain ⟨ty', bd'⟩ := p
        have hv' := ho ty' bd' rfl
        rw [hv] at hv'
        rcases hv' with hv' | hv' <;> cases hv'
        obtain ⟨et, eb, rfl, het, heb⟩ := decE_forallE_gr' hok.wf hv hd
        obtain ⟨q, s₃, k3, z4⟩ := AM.bind_ok z3
        cases q with
        | none => obtain ⟨he, -⟩ := AM.pure_ok z4; exact nomatch he
        | some q =>
          obtain ⟨he, rfl⟩ := AM.pure_ok z4
          simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨rfl, xs, x, h1, h2, h3⟩ := stripPis_some_gr' hok heb k3
          refine ⟨rfl, et :: xs, x, ?_, ?_, h3⟩
          · simp [Expr.stripPis, h1]
          · simp [denoteEList, het, h2]
    · obtain ⟨he, -⟩ := AM.pure_ok z2; exact nomatch he

/-- **An intern, as a run**: a pure-grade step (the store grows, M2's `intern_grows`, and the core's
invariant is kept at every view, `ISpec.grow`), and the store's own intern answered. -/
theorem intern_run_gr' {v : Node} {s s' : σ} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : (intern v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern v = some (h, IndCtx.store s') := by
  unfold intern at hrun
  rw [getStore_bind_gr'] at hrun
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

theorem zeroLevel_run_gr' {s s' : σ} {z : Handle} (hok : StateOK s)
    (hrun : (zeroLevel : AM σ Handle) s = .ok (z, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeL z = some .zero := by
  obtain ⟨p, hi⟩ := intern_run_gr' (v := .l .zero) hok trivial hrun
  exact ⟨p, (mkLZero_spec hok.wf hi).2.2⟩

theorem internConstE_run_gr' {s s' : σ} {n us h : Handle} {nP : ConLeche.Name} {usP : List Level}
    (hok : StateOK s) (hn : (IndCtx.store s).decodeN n = some nP)
    (hus : (IndCtx.store s).decodeLs us = some usP)
    (hrun : (internE (.const n us) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.const nP usP) := by
  obtain ⟨p, hi⟩ := intern_run_gr' (v := .e (.const n us)) hok
    (by simp only [Store.KidsOK, hn, hus, Option.isSome_some, and_self]) hrun
  exact ⟨p, (mkConst_spec hok.wf hn hus hi).2.2⟩

/-- con-ron `internName` as a run: the name is interned, and decodes to itself. -/
theorem internName_run_gr' : ∀ (n : ConLeche.Name) {s s' : σ} {h : Handle}, StateOK s →
    (internName n : AM σ Handle) s = .ok (h, s') →
    PStep s s' ∧ (IndCtx.store s').decodeN h = some n
  | .anonymous, s, s', h, hok, hrun => by
    unfold internName at hrun
    obtain ⟨p, hi⟩ := intern_run_gr' (v := .n .anonymous) hok trivial hrun
    exact ⟨p, (mkNAnon_spec hok.wf hi).2.2⟩
  | .str pre x, s, s', h, hok, hrun => by
    unfold internName at hrun
    obtain ⟨ph, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hp⟩ := internName_run_gr' pre hok k1
    obtain ⟨sh, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hi2⟩ := intern_run_gr' (v := .s x) p1.ok trivial k2
    have hs := (internS_spec p1.ok.wf hi2).2.2
    have hp2 := decodeN_ext p2.ext hp
    obtain ⟨p3, hi3⟩ := intern_run_gr' (v := .n (.str ph sh)) p2.ok
      (by simp only [Store.KidsOK, hp2, hs, Option.isSome_some, and_self]) z2
    exact ⟨p1.trans (p2.trans p3), (mkNStr_spec p2.ok.wf hp2 hs hi3).2.2⟩
  | .num pre k, s, s', h, hok, hrun => by
    unfold internName at hrun
    obtain ⟨ph, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hp⟩ := internName_run_gr' pre hok k1
    obtain ⟨p3, hi3⟩ := intern_run_gr' (v := .n (.num ph k)) p1.ok
      (by simp only [Store.KidsOK, hp, Option.isSome_some]) z1
    exact ⟨p1.trans p3, (mkNNum_spec p1.ok.wf hp hi3).2.2⟩

theorem readLevelM_run_gr' {s s' : σ} {h : Handle} {u : Level}
    (hrun : (readLevelM h : AM σ Level) s = .ok (u, s')) :
    s' = s ∧ (IndCtx.store s).decodeL h = some u := by
  unfold readLevelM at hrun
  rw [getStore_bind_gr'] at hrun
  revert hrun
  cases hd : (IndCtx.store s).decodeL h with
  | none => intro hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some v => intro hrun; obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, rfl⟩

theorem denoteCV_type_gr' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) : st.decodeE cv.type = some c.type := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨n, -, ls, -, t, ht, rfl⟩ := h
  exact ht

/-- con-ron `ExprOps.denoteEList_getElem?`: a denoted list at an index. -/
theorem denoteEList_getElem?_gr' {st : Store} : ∀ {xs : List Handle} {xsP : List Expr},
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
          exact denoteEList_getElem?_gr' hr hx

section CoreGR

variable {env : Env} {fe : EnvV}

theorem infer_crun_gr' {μ : CheckMode} {fuel : Nat} (henv : EnvWF env)
    {s s' : σ} {d : Nat} {e r : Handle} {eP : Expr}
    (hok : CheckOK Pf env fe s) (he : (IndCtx.store s).decodeE e = some eP)
    (hw : Expr.WScoped d eP)
    (hrun : (inferTypeCore μ fe fuel d e : AM σ Handle) s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ ∃ w, (IndCtx.store s').decodeE r = some w ∧ Expr.WScoped d w ∧
      (pureOps .verified).inferType env d eP = .ok w := by
  obtain ⟨hk', hx, v, hv, hwv, hF⟩ := (hI (σ := σ)).infer henv hok.kok he hw hrun
  exact ⟨⟨⟨⟨(hI (σ := σ)).wf hk', (hI (σ := σ)).ctx hk'⟩, hk', hok.ext⟩, hx⟩, v, hv, hwv, hF⟩

theorem ensureSort_crun_gr' {μ : CheckMode} {fuel : Nat} (henv : EnvWF env)
    {s s' : σ} {d : Nat} {e r : Handle} {eP : Expr}
    (hok : CheckOK Pf env fe s) (he : (IndCtx.store s).decodeE e = some eP)
    (hw : Expr.WScoped d eP)
    (hrun : (ensureSortCore μ fe fuel d e : AM σ Handle) s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ ∃ u, (IndCtx.store s').decodeL r = some u ∧
      (pureOps .verified).ensureSort env d eP = .ok u := by
  obtain ⟨hk', hx, v, hv, hF⟩ := (hI (σ := σ)).ensureSort henv hok.kok he hw hrun
  exact ⟨⟨⟨⟨(hI (σ := σ)).wf hk', (hI (σ := σ)).ctx hk'⟩, hk', hok.ext⟩, hx⟩, v, hv, hF⟩

theorem lvlEq_crun_gr' {s s' : σ} {u v : Handle} {uP vP : Level} {r : Option Bool}
    (hok : CheckOK Pf env fe s) (hu : (IndCtx.store s).decodeL u = some uP)
    (hv : (IndCtx.store s).decodeL v = some vP)
    (hrun : (lvlEq? u v : AM σ (Option Bool)) s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ r = some (Level.isEquiv uP vP) := by
  obtain ⟨hk', hx, hr⟩ := (hI (σ := σ)).isEquivL hok.kok hu hv hrun
  exact ⟨⟨⟨⟨(hI (σ := σ)).wf hk', (hI (σ := σ)).ctx hk'⟩, hk', hok.ext⟩, hx⟩, hr⟩

theorem checkConstantVal_crun_gr' {μ : CheckMode} {s s' : σ} {cv : CValH} {c : ConstantVal}
    {aO aR aS : Bool} (henv : EnvWF env)
    (hok : CheckOK Pf env fe s) (hc : (IndCtx.store s).decCV cv = some c)
    (hrun : (Ind.checkConstantVal μ fe cv aO aR aS : AM σ Unit) s = .ok ((), s')) :
    CoreStep Pf env fe s s' ∧
      ConLeche.checkConstantVal (pureOps .verified) env c aO aR aS = .ok () ∧ resolves env c.type = true := by
  obtain ⟨hk', hx, hr⟩ := (hI (σ := σ)).ccv henv hok.kok hc hrun
  exact ⟨⟨⟨⟨(hI (σ := σ)).wf hk', (hI (σ := σ)).ctx hk'⟩, hk', hok.ext⟩, hx⟩, hr⟩

end CoreGR

end HelpersGR

section HelpersGR2

theorem internE_kids_run_gr' {s s' : σ} {v : NodeE} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK (.e v)) (hrun : (internE v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern (.e v) = some (h, IndCtx.store s') :=
  intern_run_gr' hok hk hrun

theorem internBVarE_run_gr' {s s' : σ} {i : Nat} {h : Handle} (hok : StateOK s)
    (hrun : (internE (.bvar i) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.bvar i) := by
  obtain ⟨hs, hi⟩ := intern_run_gr' (v := .e (.bvar i)) hok trivial hrun
  exact ⟨hs, (mkBVar_spec hok.wf hi).2.2⟩

theorem internAppE_run_gr' {s s' : σ} {f a : Handle} {fP aP : Expr} {h : Handle}
    (hok : StateOK s) (hf : (IndCtx.store s).decodeE f = some fP)
    (ha : (IndCtx.store s).decodeE a = some aP)
    (hrun : (internE (.app f a) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.app fP aP) := by
  obtain ⟨hs, hi⟩ := intern_run_gr' (v := .e (.app f a)) hok
    (by simp only [Store.KidsOK, hf, ha, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkApp_spec hok.wf hf ha hi).2.2⟩

theorem internLamE_run_gr' {s s' : σ} {ty b : Handle} {tyP bP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hb : (IndCtx.store s).decodeE b = some bP)
    (hrun : (internE (.lam ty b) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.lam tyP bP) := by
  obtain ⟨hs, hi⟩ := intern_run_gr' (v := .e (.lam ty b)) hok
    (by simp only [Store.KidsOK, ht, hb, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkLam_spec hok.wf ht hb hi).2.2⟩

theorem internForallEE_run_gr' {s s' : σ} {ty b : Handle} {tyP bP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hb : (IndCtx.store s).decodeE b = some bP)
    (hrun : (internE (.forallE ty b) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.forallE tyP bP) := by
  obtain ⟨hs, hi⟩ := intern_run_gr' (v := .e (.forallE ty b)) hok
    (by simp only [Store.KidsOK, ht, hb, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkForallE_spec hok.wf ht hb hi).2.2⟩

theorem internSortE_run_gr' {s s' : σ} {u : Handle} {uP : Level} {h : Handle}
    (hok : StateOK s) (hu : (IndCtx.store s).decodeL u = some uP)
    (hrun : (internE (.sort u) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.sort uP) := by
  obtain ⟨hs, hi⟩ := intern_run_gr' (v := .e (.sort u)) hok
    (by simp only [Store.KidsOK, hu, Option.isSome_some]) hrun
  exact ⟨hs, (mkSort_spec hok.wf hu hi).2.2⟩

theorem internFVarE_run_gr' {s s' : σ} {k : Nat} {ty : Handle} {tyP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hrun : (Ind.internFVarE k ty : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.fvar k tyP) := by
  obtain ⟨hs, hi⟩ := intern_run_gr' (v := .e (.fvar k ty)) hok
    (by simp only [Store.KidsOK, ht, Option.isSome_some]) (internFVarE_inv hrun).2
  exact ⟨hs, (mkFVar_spec hok.ctx hok.wf ht ((mkFVar_eq (internFVarE_inv hrun).1).trans hi)).2.2⟩

theorem mkAppN_run_gr' : ∀ (args : List Handle) (argsP : List Expr) {s s' : σ}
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
        obtain ⟨hstep1, hg⟩ := internAppE_run_gr' hok hf ha h1
        obtain ⟨hstep2, hr⟩ := ih xs hstep1.ok hg (denoteEList_ext_gr' hstep1.ext _ _ has) h2
        exact ⟨hstep1.trans hstep2, hr⟩

theorem PStep.of_grows_gr' {s : σ} {st' : Store} (hok : StateOK s) (hwf' : st'.WF)
    (hg : Kept.Grows (IndCtx.store s) st') : PStep s (IndCtx.setStore s st') := by
  have e := (hI (σ := σ)).store_set s st'
  refine ⟨⟨?_, ?_⟩, ?_, fun P env V hk => (hI (σ := σ)).grow hk hg hwf'⟩
  · rw [e]; exact hwf'
  · rw [e]; exact hg.ext.ctx.trans hok.ctx
  · rw [e]; exact hg.ext

/-- `runStoreW` as a run. -/
theorem runStoreW_run_gr' {α : Type} {f : Store → Option (α × Store)} {s s' : σ} {a : α}
    (hrun : (runStoreW f : AM σ α) s = .ok (a, s')) :
    ∃ st', f (IndCtx.store s) = some (a, st') ∧ s' = IndCtx.setStore s st' := by
  unfold runStoreW at hrun
  rw [getStore_bind_gr'] at hrun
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

/-- con-ron `ExprOps.abstractRangeFast_spec`, on our model. -/
theorem abstractRangeFast_run_gr' {fuel : Nat} {s s' : σ} {e r : Handle} {E : Expr} {d k c : Nat}
    (hok : StateOK s) (he : Store.decodeE (IndCtx.store s) e = some E)
    (hrun : abstractRangeFast fuel e d k c s = .ok (r, s')) :
    PStep s s' ∧ Store.decodeE (IndCtx.store s') r = some (E.abstractRange d k c) := by
  unfold abstractRangeFast at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run_gr' hrun
  obtain ⟨hwf', hg, hr⟩ := absRangeW_spec hok.ctx hok.wf he hf
  refine ⟨PStep.of_grows_gr' hok hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hr

end HelpersGR2

section HelpersGR3

theorem denoteEList_length_gr' {st : Store} :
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
        simp [denoteEList_length_gr' hl]

theorem denoteEList_reverse_gr' {st : Store} :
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
        exact denoteEList_snoc_gr' (denoteEList_reverse_gr' hl) ha

theorem argsDec_of_denote_gr' {st : Store} {l : List Handle} {xs : List Expr}
    (h : denoteEList st l = some xs) : ArgsDec st l.toArray xs.toArray := by
  refine ⟨by simp [denoteEList_length_gr' h], ?_⟩
  intro i hi hi'
  have hl : l[i]? = some l[i] := List.getElem?_eq_getElem (by simpa using hi)
  obtain ⟨xP, hx, hd⟩ := denoteEList_getElem?_gr' h hl
  have : xs[i] = xP := by
    have := List.getElem?_eq_getElem (l := xs) (by simpa using hi')
    rw [this] at hx; exact Option.some.inj hx
  simpa [this] using hd

/-- con-ron `ExprOps.instantiateListFast_run`, on the model: M3a's `instListW` at the push-order
vector's reverse (`InstLVec`). -/
theorem instantiateListFast_run_gr' {fuel : Nat} {s s' : σ} {e r : Handle} {E : Expr}
    {vs : Array Handle} {ws : List Expr} {d : Nat}
    (hok : StateOK s) (hacc : ExprOps.InstLVec (IndCtx.store s) vs ws)
    (he : (IndCtx.store s).decodeE e = some E)
    (hrun : (instantiateListFastSh fuel e vs d : AM σ Handle) s = .ok (r, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE r = some (E.instantiateList ws d) := by
  unfold instantiateListFastSh at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run_gr' hrun
  have hrev : denoteEList (IndCtx.store s) vs.reverse.toList = some ws := by
    have h1 := denoteEList_reverse_gr' (show denoteEList (IndCtx.store s) vs.toList =
      some ws.reverse by rw [denoteEList_eq_mapM]; exact hacc)
    simpa [Array.toList_reverse] using h1
  have ha : ArgsDec (IndCtx.store s) vs.reverse ws.toArray := by
    have := argsDec_of_denote_gr' hrev
    rwa [Array.toArray_toList] at this
  obtain ⟨hwf', hg, hr⟩ := instListW_spec hok.wf he ha hf
  refine ⟨PStep.of_grows_gr' hok hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]
  simpa using hr

theorem view_run_gr' {h : Handle} {s s' : σ} {v : NodeE}
    (hrun : (view h : AM σ NodeE) s = .ok (v, s')) :
    s' = s ∧ (IndCtx.store s).viewE? h = some v := by
  unfold view at hrun
  rw [getStore_bind_gr'] at hrun
  revert hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some w => intro hrun; obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, rfl⟩

theorem denoteRaw_some_inv_gr' {st : Store} {fvs : List Handle} {acc : Array Handle} {e : Handle}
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

theorem denoteOpen_some_gr' {st : Store} {fvs : List Handle} {e : Handle}
    {xs : List Expr} {x : Expr} (h1 : denoteEList st fvs = some xs)
    (h2 : st.decodeE e = some x) : denoteOpen st (some (fvs, e)) = some (some (xs, x)) := by
  simp [denoteOpen, h1, h2]

theorem denoteOpen_some_inv_gr' {st : Store} {fvs : List Handle} {e : Handle}
    {o : Option (List Expr × Expr)} (h : denoteOpen st (some (fvs, e)) = some o) :
    ∃ xs x, o = some (xs, x) ∧ denoteEList st fvs = some xs ∧ st.decodeE e = some x := by
  simp only [denoteOpen, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨xs, h1, x, h2, rfl⟩ := h
  exact ⟨xs, x, rfl, h1, h2⟩

theorem openPisRawGo_run_gr' : ∀ (n : Nat) {acc : Array Handle} {ws : List Expr}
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
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_gr' k1
    rcases AM.ite_ok z1 with ⟨htg, z2⟩ | ⟨htg, z2⟩
    · obtain ⟨dom, body, rfl⟩ := tagN_forallE_gr' (by simpa using htg)
      obtain ⟨w, s₂, k2, z3⟩ := AM.bind_ok z2
      obtain ⟨rfl, hw⟩ := view_run_gr' k2
      rw [hv] at hw
      cases hw
      obtain ⟨domP, bodyP, rfl, hd, hb⟩ := decE_forallE_gr' hok.wf hv hh
      dsimp only at z3
      obtain ⟨dd, s3, k3, z4⟩ := AM.bind_ok z3
      obtain ⟨p3, hdd⟩ := instantiateListFast_run_gr' hok hacc hd k3
      obtain ⟨fv, s4, k4, z5⟩ := AM.bind_ok z4
      obtain ⟨p4, hfv⟩ := internFVarE_run_gr' p3.ok hdd k4
      obtain ⟨o, s5, k5, z6⟩ := AM.bind_ok z5
      have hacc2 : ExprOps.InstLVec (IndCtx.store s4) (acc.push fv)
          (.fvar i (domP.instantiateList ws 0) :: ws) := by
        have h0 : denoteEList (IndCtx.store s4) acc.toList = some ws.reverse :=
          denoteEList_ext_gr' (p3.ext.trans p4.ext) _ _ (by rw [denoteEList_eq_mapM]; exact hacc)
        unfold ExprOps.InstLVec
        rw [← denoteEList_eq_mapM]
        simpa [Array.toList_push] using denoteEList_snoc_gr' h0 hfv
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
        obtain ⟨xs, ws', x, hx, h1, h2, h3⟩ := denoteRaw_some_inv_gr' ho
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
        rw [hv] at hv'; cases hv'; simp [tagN_gr'] at htg
      | _ => rfl

theorem openPisAtFvarsF_run_gr' {n i : Nat} {h : Handle} {hP : Expr} {s₀ s' : σ}
    {r : Option (List Handle × Handle)} (hok : StateOK s₀)
    (hh : (IndCtx.store s₀).decodeE h = some hP)
    (hrun : (openPisAtFvarsF n h i : AM σ _) s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ denoteOpen (IndCtx.store s') r = some (ConLeche.openPisAtFvars n hP i) := by
  rw [← ConLeche.Cached.openPisAtFvarsC_eq]
  simp only [openPisAtFvarsF] at hrun
  obtain ⟨o, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, ho⟩ := openPisRawGo_run_gr' n hok
    (show ExprOps.InstLVec (IndCtx.store s₀) #[] [] from rfl) hh k1
  simp only [ConLeche.openPisAtFvarsC, ConLeche.openPisAtFvarsGoC]
  cases o with
  | some q =>
    obtain ⟨fvs, acc, e⟩ := q
    obtain ⟨xs, ws, x, hx, h1, h2, h3⟩ := denoteRaw_some_inv_gr' ho
    rw [hx]
    dsimp only at z1
    obtain ⟨b, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hb⟩ := instantiateListFast_run_gr' p1.ok h2 h3 k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1.trans p2, ?_⟩
    simp only [Expr.instantiateListC_spec]
    exact denoteOpen_some_gr' (denoteEList_ext_gr' p2.ext _ _ h1) hb
  | none =>
    have hn : ConLeche.openPisRawGoC [] n hP i = none := (Option.some.inj ho).symm
    rw [hn]
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    exact ⟨p1, rfl⟩

end HelpersGR3

section HelpersGR4

theorem denoteEList_cons_inv_gr' {st : Store} {a : Handle} {as : List Handle}
    {xs : List Expr} (h : denoteEList st (a :: as) = some xs) :
    ∃ x xs', st.decodeE a = some x ∧ denoteEList st as = some xs' ∧ xs = x :: xs' := by
  simp only [denoteEList] at h
  cases ha : st.decodeE a with
  | none => rw [ha] at h; simp at h
  | some x =>
    cases has : denoteEList st as with
    | none => rw [ha, has] at h; simp at h
    | some ys =>
      rw [ha, has] at h
      exact ⟨x, ys, rfl, rfl, (Option.some.inj h).symm⟩

theorem denoteEList_getElem2_gr' {st : Store} :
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

theorem beq_handle_eq_gr' {st : Store} (hwf : st.WF) {c n : Handle} {nm y : ConLeche.Name}
    (hn : st.decodeN c = some nm) (hy : st.decodeN n = some y) : (c == n) = (nm == y) :=
  (beq_decodeN hwf hn hy).symm

theorem denoteCV_inv_gr' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) :
    st.decodeN cv.name = some c.name ∧ denoteNList st cv.levelParams = some c.levelParams ∧
      st.decodeE cv.type = some c.type := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨n, hn, ls, hls, t, ht, rfl⟩ := h
  refine ⟨hn, ?_, ht⟩
  rw [denoteNList_eq_mapM]
  exact hls

theorem denoteCV_name_gr' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) : st.decodeN cv.name = some c.name :=
  (denoteCV_inv_gr' h).1

end HelpersGR4

section HelpersGR5

theorem denoteLs_ext_gr' {st st' : Store} {c : Handle} {us : List Level}
    (hd : st.decodeLs c = some us) (hx : Store.Ext st st') : st'.decodeLs c = some us :=
  decodeLs_ext hx hd

theorem denoteEList_append_gr' {st : Store} :
    ∀ {a : List Handle} {as : List Expr} {b : List Handle} {bs : List Expr},
      denoteEList st a = some as → denoteEList st b = some bs →
      denoteEList st (a ++ b) = some (as ++ bs)
  | [], as, b, bs, h1, h2 => by
    simp only [denoteEList, Option.some.injEq] at h1; subst h1; simpa using h2
  | x :: a, as, b, bs, h1, h2 => by
    obtain ⟨y, ys, hy, hys, rfl⟩ := denoteEList_cons_inv_gr' h1
    simp only [List.cons_append, denoteEList, hy, denoteEList_append_gr' hys h2]

theorem denoteEList_drop_gr' {st : Store} :
    ∀ {hs : List Handle} {xs : List Expr}, denoteEList st hs = some xs → ∀ (n : Nat),
      denoteEList st (hs.drop n) = some (xs.drop n)
  | [], xs, h, n => by
    simp only [denoteEList, Option.some.injEq] at h; subst h; simp [denoteEList]
  | x :: hs, xs, h, n => by
    obtain ⟨y, ys, hy, hys, rfl⟩ := denoteEList_cons_inv_gr' h
    cases n with
    | zero => simpa [denoteEList, hy, hys]
    | succ n => simpa using denoteEList_drop_gr' hys n

theorem denoteEList_take_gr' {st : Store} :
    ∀ {hs : List Handle} {xs : List Expr}, denoteEList st hs = some xs → ∀ (n : Nat),
      denoteEList st (hs.take n) = some (xs.take n)
  | [], xs, h, n => by
    simp only [denoteEList, Option.some.injEq] at h; subst h; simp [denoteEList]
  | x :: hs, xs, h, n => by
    obtain ⟨y, ys, hy, hys, rfl⟩ := denoteEList_cons_inv_gr' h
    cases n with
    | zero => simp [denoteEList]
    | succ n => simp [denoteEList, hy, denoteEList_take_gr' hys n]

/-- the frame's `REL` (a `mapM` of decodes) from con-ron's `denoteEList` form. -/
theorem REL_of_gr' {st : Store} {hs : List Handle} {xs : List Expr}
    (h : denoteEList st hs = some xs) : REL xs st hs := by
  show hs.mapM st.decodeE = some xs
  rw [← denoteEList_eq_mapM]; exact h

/-- con-ron's `denoteEList` form from the frame's `REL`. -/
theorem denoteEList_of_REL_gr' {st : Store} {hs : List Handle} {xs : List Expr}
    (h : REL xs st hs) : denoteEList st hs = some xs := by
  rw [denoteEList_eq_mapM]; exact h

theorem ListRel.toEList_gr' {st : Store} :
    ∀ {bs : List Handle} {cs : List Expr},
      ListRel (fun st b c => Store.decodeE st b = some c) st bs cs →
      denoteEList st bs = some cs := by
  intro bs
  induction bs with
  | nil => intro cs h; cases cs with
    | nil => rfl
    | cons _ _ => exact h.elim
  | cons b bs ih =>
    intro cs h
    cases cs with
    | nil => exact h.elim
    | cons c cs =>
      obtain ⟨h1, h2⟩ := h
      simp only [denoteEList, h1, ih h2]

end HelpersGR5

/-! ## The generator's records, denoted -/

def cfOf : Ind.ClassField → ConLeche.ClassField
  | .ordinary => .ordinary
  | .recursive c t => .recursive c t

def dClassCtor (st : Store) (x : Ind.ClassCtor) : Option ConLeche.ClassCtor := do
  let cv ← Store.decCV st x.cv
  let tyD ← Store.decodeE st x.tyD
  let tyN ← Store.decodeE st x.tyN
  pure ⟨cv, x.nF, x.kinds.map cfOf, tyD, tyN⟩

def dClassGen (st : Store) (g : Ind.ClassGen) : Option ConLeche.ClassGen := do
  let params ← denoteEList st g.params
  let cls ← g.cls.mapM (dMajor st)
  let fts ← denoteEList st g.formerTys
  let slots ← g.slots.mapM (dSlot st)
  let ctors ← g.ctors.mapM (fun xs => xs.mapM (dClassCtor st))
  let elim ← Store.decodeL st g.elim
  let pre ← denoteEList st g.pre
  pure ⟨g.nP, params, cls, fts, slots, ctors, elim, pre⟩

theorem dClassCtor_ext : DExt dClassCtor := by
  intro st st' hx x y h
  simp only [dClassCtor, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h ⊢
  obtain ⟨cv, h1, tyD, h2, tyN, h3, rfl⟩ := h
  exact ⟨cv, dExt_denoteCV hx _ _ h1, tyD, denote_ext_gr' h2 hx, tyN, denote_ext_gr' h3 hx, rfl⟩

theorem dClassCtors_ext : DExt (fun st (xss : List (List Ind.ClassCtor)) =>
    xss.mapM (fun xs => xs.mapM (dClassCtor st))) :=
  DExt.list (DExt.list dClassCtor_ext)

theorem dClassGen_ext : DExt dClassGen := by
  intro st st' hx g y h
  simp only [dClassGen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h ⊢
  obtain ⟨params, h1, cls, h2, fts, h3, slots, h4, ctors, h5, elim, h6, pre, h7, h8⟩ := h
  exact ⟨params, denoteEList_ext_gr' hx _ _ h1, cls, dMajor_ext.list hx _ _ h2, fts,
    denoteEList_ext_gr' hx _ _ h3, slots, dSlot_ext.list hx _ _ h4, ctors,
    dClassCtors_ext hx _ _ h5, elim, denoteL_ext_gr' h6 hx, pre, denoteEList_ext_gr' hx _ _ h7, h8⟩

theorem dClassGen_inv {st : Store} {g : Ind.ClassGen} {gP : ConLeche.ClassGen}
    (h : dClassGen st g = some gP) :
    g.nP = gP.nP ∧ denoteEList st g.params = some gP.params ∧
      g.cls.mapM (dMajor st) = some gP.cls ∧
      denoteEList st g.formerTys = some gP.formerTys ∧
      g.slots.mapM (dSlot st) = some gP.slots ∧
      g.ctors.mapM (fun xs => xs.mapM (dClassCtor st)) = some gP.ctors ∧
      Store.decodeL st g.elim = some gP.elim ∧ denoteEList st g.pre = some gP.pre := by
  simp only [dClassGen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨params, h1, cls, h2, fts, h3, slots, h4, ctors, h5, elim, h6, pre, h7, h8⟩ := h
  obtain rfl := (Option.some.inj h8).symm
  exact ⟨rfl, h1, h2, h3, h4, h5, h6, h7⟩

theorem dClassCtor_inv {st : Store} {x : Ind.ClassCtor} {xP : ConLeche.ClassCtor}
    (h : dClassCtor st x = some xP) :
    Store.decCV st x.cv = some xP.cv ∧ x.nF = xP.nF ∧ xP.kinds = x.kinds.map cfOf ∧
      Store.decodeE st x.tyD = some xP.tyD ∧ Store.decodeE st x.tyN = some xP.tyN := by
  simp only [dClassCtor, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨cv, h1, tyD, h2, tyN, h3, rfl⟩ := h
  exact ⟨h1, rfl, rfl, h2, h3⟩

theorem dClassGen_pre {st : Store} {g : Ind.ClassGen} {gP : ConLeche.ClassGen}
    {pre : List Handle} {preP : List Expr}
    (h : dClassGen st g = some gP) (hp : denoteEList st pre = some preP) :
    dClassGen st { g with pre := pre } = some { gP with pre := preP } := by
  obtain ⟨hnP, h1, h2, h3, h4, h5, h6, -⟩ := dClassGen_inv h
  simp only [dClassGen, h1, h2, h3, h4, h5, h6, hp, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, hnP]

theorem mapM_denoteE {st : Store} :
    ∀ {l : List Handle} {v : List Expr}, l.mapM (fun e => Store.decodeE st e) = some v →
      denoteEList st l = some v
  | [], v, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | a :: l, v, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases ha : Store.decodeE st a with
    | none => rw [ha] at h; simp at h
    | some x =>
    cases hl : l.mapM (fun e => Store.decodeE st e) with
    | none => rw [ha, hl] at h; simp at h
    | some xs =>
    rw [ha, hl] at h
    simp only [Option.bind_some, Option.some.injEq] at h
    subst h
    simp only [denoteEList, ha, mapM_denoteE hl]

abbrev RLE (v : List Expr × Expr) : Store → List Handle × Handle → Prop :=
  fun st r => denoteEList st r.1 = some v.1 ∧ Store.decodeE st r.2 = some v.2

abbrev RLL2 (v : List Expr × List Expr) : Store → List Handle × List Handle → Prop :=
  fun st r => denoteEList st r.1 = some v.1 ∧ denoteEList st r.2 = some v.2

/-! ## Local helpers -/

namespace GR

theorem mapM_E_pstep {f : Handle → AM σ Handle} {F : Expr → Expr}
    (hf : ∀ (e : Handle) (eP : Expr) (s₀ s' : σ) (r : Handle), StateOK s₀ →
      Store.decodeE (IndCtx.store s₀) e = some eP → f e s₀ = .ok (r, s') →
      PStep s₀ s' ∧ Store.decodeE (IndCtx.store s') r = some (F eP)) :
    ∀ (idx : List Handle) (idxP : List Expr) (s₀ s' : σ) (r : List Handle),
      StateOK s₀ → denoteEList (IndCtx.store s₀) idx = some idxP →
      idx.mapM f s₀ = .ok (r, s') →
      PStep s₀ s' ∧ denoteEList (IndCtx.store s') r = some (idxP.map F) := by
  intro idx
  induction idx with
  | nil =>
    intro idxP s₀ s' r hok h hrun
    simp only [denoteEList, Option.some.injEq] at h
    subst h
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons e es ih =>
    intro idxP s₀ s' r hok h hrun
    obtain ⟨eP, esP, he, hes, rfl⟩ := denoteEList_cons_inv_gr' h
    simp only [List.mapM_cons] at hrun
    obtain ⟨x, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hx1⟩ := hf e eP s₀ s1 x hok he k1
    obtain ⟨xs, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hxs⟩ := ih esP s1 s2 xs p1.ok (denoteEList_ext_gr' p1.ext _ _ hes) k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1.trans p2, ?_⟩
    simp only [denoteEList, List.map_cons, denote_ext_gr' hx1 p2.ext, hxs]

end GR

open GR

/-! ## The generator -/

theorem closeLamsGo_spec (i : Nat) (bs : List Handle) :
    ∀ (k : Nat) (bsP : List Expr) (body : Handle) (bodyP : Expr),
    PSpec σ (fun st => denoteEList st bs = some bsP ∧ Store.decodeE st body = some bodyP)
      (Ind.closeLamsGo i k bs body)
      (RE (Expr.closeLamsGoC i k bsP bodyP)) := by
  induction bs with
  | nil =>
    intro k bsP body bodyP s₀ s' r hok hpre hrun
    obtain ⟨hbs, hbody⟩ := hpre
    simp only [denoteEList, Option.some.injEq] at hbs
    subst hbs
    simp only [Ind.closeLamsGo] at hrun
    obtain ⟨p, hr⟩ := abstractRangeFast_run_gr' hok hbody hrun
    refine ⟨p, ?_⟩
    show Store.decodeE _ r = _
    rw [hr, Expr.closeLamsGoC, Expr.abstractRangeC_spec]
  | cons dom bs ih =>
    intro k bsP body bodyP s₀ s' r hok hpre hrun
    obtain ⟨hbs, hbody⟩ := hpre
    simp only [denoteEList] at hbs
    cases hdom : Store.decodeE (IndCtx.store s₀) dom with
    | none => rw [hdom] at hbs; simp at hbs
    | some domP =>
    cases hrest : denoteEList (IndCtx.store s₀) bs with
    | none => rw [hdom, hrest] at hbs; simp at hbs
    | some rest =>
    rw [hdom, hrest] at hbs
    obtain rfl := (Option.some.inj hbs).symm
    simp only [Ind.closeLamsGo] at hrun
    obtain ⟨d', s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hd'⟩ := abstractRangeFast_run_gr' hok hdom k1
    obtain ⟨inner, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hin⟩ := ih (k + 1) rest body bodyP s1 s2 inner p1.ok
      ⟨denoteEList_ext_gr' p1.ext _ _ hrest, denote_ext_gr' hbody p1.ext⟩ k2
    obtain ⟨p3, hr⟩ := internLamE_run_gr' p2.ok (denote_ext_gr' hd' p2.ext) hin z2
    refine ⟨p1.trans (p2.trans p3), ?_⟩
    show Store.decodeE _ r = _
    rw [hr, Expr.closeLamsGoC, Expr.abstractRangeC_spec, Expr.mkLam_eq]

theorem closeLams_spec (bs : List Handle)
    (bsP : List Expr) (i : Nat) (body : Handle) (bodyP : Expr) :
    PSpec σ (fun st => denoteEList st bs = some bsP ∧ Store.decodeE st body = some bodyP)
      (Ind.closeLams bs i body)
      (RE (ConLeche.closeLams bsP i bodyP)) := by
  rw [← Expr.closeLamsC_eq]
  exact closeLamsGo_spec i bs 0 bsP body bodyP

theorem exprGetD_spec (xs : List Handle) (xsP : List Expr) (i : Nat) :
    PSpec σ (fun st => denoteEList st xs = some xsP) (Ind.exprGetD xs i)
      (RE (xsP.getD i default)) := by
  intro s₀ s' r hok hxs hrun
  simp only [Ind.exprGetD] at hrun
  obtain ⟨hj1, hj2⟩ := denoteEList_getElem2_gr' hxs i
  rw [List.getD_eq_getElem?_getD]
  cases hc : xs[i]? with
  | none =>
    rw [hc] at hrun
    rw [hj1.mp hc, Option.getD_none]
    exact internBVarE_run_gr' hok hrun
  | some x =>
    rw [hc] at hrun
    obtain ⟨y, hy, hd⟩ := hj2 x hc
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    rw [hy, Option.getD_some]
    exact ⟨PStep.refl hok, hd⟩

theorem classBinder_run {x : Handle} {xP : Expr} {s₀ s' : σ} {r : Handle}
    (hok : StateOK s₀) (hx : Store.decodeE (IndCtx.store s₀) x = some xP)
    (hrun : Ind.classBinder x s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ Store.decodeE (IndCtx.store s') r = some (ConLeche.classBinder xP) := by
  obtain ⟨rfl, ht⟩ := fvarTypeD_run_gr' hok hx hrun
  exact ⟨PStep.refl hok, ht⟩

theorem ClassGen.binder_run {g : Ind.ClassGen} {gP : ConLeche.ClassGen}
    (x : Handle) (xP : Expr) (s₀ s' : σ) (r : Handle)
    (hok : StateOK s₀) (hx : Store.decodeE (IndCtx.store s₀) x = some xP)
    (hrun : g.binder x s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ Store.decodeE (IndCtx.store s') r = some (gP.binder xP) := by
  obtain ⟨rfl, ht⟩ := fvarTypeD_run_gr' hok hx hrun
  exact ⟨PStep.refl hok, ht⟩

theorem ClassGen.slotVar_spec (g : Ind.ClassGen) (gP : ConLeche.ClassGen) (sl : Nat) :
    PSpecP σ (fun st => dClassGen st g = some gP) (g.slotVar sl) (RE (gP.slotVar sl)) := by
  intro s₀ s' r hok hg hrun
  have hnP := (dClassGen_inv hg).1
  simp only [Ind.ClassGen.slotVar] at hrun
  obtain ⟨u, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hu⟩ := zeroLevel_run_gr' hok k1
  obtain ⟨z, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨p2, hz⟩ := internSortE_run_gr' p1.ok hu k2
  obtain ⟨p3, hr⟩ := internFVarE_run_gr' p2.ok hz z2
  refine ⟨p1.trans (p2.trans p3), ?_⟩
  simp only [ConLeche.ClassGen.slotVar, RE, hr, hnP]

theorem ClassGen.motVar_spec (g : Ind.ClassGen) (gP : ConLeche.ClassGen) (c : Nat) :
    PSpecP σ (fun st => dClassGen st g = some gP) (g.motVar c) (RE (gP.motVar c)) := by
  intro s₀ s' r hok hg hrun
  have hsl := (dClassGen_inv hg).2.2.2.2.1
  simp only [Ind.ClassGen.motVar] at hrun
  rw [motiveSlot_eq [] hsl c] at hrun
  exact ClassGen.slotVar_spec g gP _ s₀ s' r hok hg hrun

theorem ClassGen.major_spec (g : Ind.ClassGen) (gP : ConLeche.ClassGen) (c d : Nat) :
    PSpecP σ (fun st => dClassGen st g = some gP) (g.major c d) (ROp RLE (gP.major c d)) := by
  intro s₀ s' r hok hg hrun
  obtain ⟨-, -, hcls, hfts, -⟩ := dClassGen_inv hg
  simp only [Ind.ClassGen.major] at hrun
  obtain ⟨ci, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hci⟩ := targetMajorAt_spec g.cls gP.cls c s₀ s1 ci hok hcls k1
  obtain ⟨fty, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨p2, hfty⟩ := exprGetD_spec g.formerTys gP.formerTys c s1 s2 fty p1.ok
    (denoteEList_ext_gr' p1.ext _ _ hfts) k2
  obtain ⟨hind, hlvls, hds, -, hnIdx, -⟩ := dMajor_inv (dMajor_ext p2.ext _ _ hci)
  obtain ⟨o, s3, k3, z3⟩ := AM.bind_ok z2
  obtain ⟨p3, ho⟩ := instPisWith_spec ci.ds _ fty _ s2 s3 o p2.ok ⟨hds, hfty⟩ k3
  simp only [ConLeche.ClassGen.major]
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
    refine ⟨p1.trans (p2.trans p3), ?_⟩
    have hn : ConLeche.instPisWith (gP.cls.getD c default).ds
        (gP.formerTys.getD c default) = none := ho
    show _ = none
    rw [hn]; rfl
  | some ty =>
    obtain ⟨tyP, hty, htyd⟩ := ho
    have p13 := p1.trans (p2.trans p3)
    dsimp only at z3
    obtain ⟨o2, s4, k4, z4⟩ := AM.bind_ok z3
    obtain ⟨p4, ho2⟩ := openPisAtFvarsF_run_gr' p3.ok htyd k4
    simp only [hty, Option.bind_eq_bind, Option.bind_some]
    rw [hnIdx] at ho2
    cases o2 with
    | none =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z4
      refine ⟨p13.trans p4, ?_⟩
      have hn := (Option.some.inj ho2).symm
      show _ = none
      rw [hn]; rfl
    | some q =>
      obtain ⟨ifs, body⟩ := q
      obtain ⟨ifsP, bodyP, hq, hifs, -⟩ := denoteOpen_some_inv_gr' ho2
      dsimp only at z4
      obtain ⟨hd, s5, k5, z5⟩ := AM.bind_ok z4
      have p14 := p13.trans p4
      have p24 := p3.trans p4
      obtain ⟨p5, hhd⟩ := internConstE_run_gr' p4.ok (denoteN_ext_gr' hind p24.ext)
        (denoteLs_ext_gr' hlvls p24.ext) k5
      obtain ⟨maj, s6, k6, z6⟩ := AM.bind_ok z5
      have p25 := p24.trans p5
      obtain ⟨p6, hmaj⟩ := mkAppN_run_gr' _ _ p5.ok hhd
        (denoteEList_append_gr' (denoteEList_ext_gr' p25.ext _ _ hds)
          (denoteEList_ext_gr' (p5.ext) _ _ hifs)) k6
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z6
      refine ⟨(p14.trans p5).trans p6, ?_⟩
      rw [hq]
      exact ⟨_, rfl, denoteEList_ext_gr' p6.ext _ _ (denoteEList_ext_gr' p5.ext _ _ hifs), hmaj⟩

theorem ClassGen.motiveTy_spec (g : Ind.ClassGen) (gP : ConLeche.ClassGen) (c d : Nat) :
    PSpecP σ (fun st => dClassGen st g = some gP) (g.motiveTy c d) (ROp RE (gP.motiveTy c d)) := by
  intro s₀ s' r hok hg hrun
  simp only [Ind.ClassGen.motiveTy] at hrun
  obtain ⟨o, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, ho⟩ := ClassGen.major_spec g gP c d s₀ s1 o hok hg k1
  simp only [ConLeche.ClassGen.motiveTy]
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    refine ⟨p1, ?_⟩
    have hn : gP.major c d = none := ho
    show _ = none
    rw [hn]; rfl
  | some q =>
    obtain ⟨ifs, maj⟩ := q
    obtain ⟨⟨ifsP, majP⟩, hq, hifs, hmaj⟩ := ho
    simp only [hq, Option.bind_eq_bind, Option.bind_some]
    dsimp only at z1
    have helim := (dClassGen_inv (dClassGen_ext p1.ext _ _ hg)).2.2.2.2.2.2.1
    obtain ⟨srt, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hsrt⟩ := internSortE_run_gr' p1.ok helim k2
    obtain ⟨body, s3, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨p3, hbody⟩ := internForallEE_run_gr' p2.ok (denote_ext_gr' hmaj p2.ext) hsrt k3
    obtain ⟨bs, s4, k4, z4⟩ := AM.bind_ok z3
    obtain ⟨p4, hbs⟩ := mapM_E_pstep (F := ConLeche.classBinder)
      (fun e eP s₀ s' r hok he hrun => classBinder_run hok he hrun) ifs ifsP s3 s4 bs p3.ok
      (denoteEList_ext_gr' (p2.ext.trans p3.ext) _ _ hifs) k4
    obtain ⟨cl, s5, k5, z5⟩ := AM.bind_ok z4
    obtain ⟨p5, hcl⟩ := closeTelescope_spec bs _ d body _ s4 s5 cl p4.ok
      ⟨hbs, denote_ext_gr' hbody p4.ext⟩ k5
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z5
    exact ⟨p1.trans (p2.trans (p3.trans (p4.trans p5))), _, rfl, hcl⟩

theorem ClassGen.ihParts_spec (g : Ind.ClassGen) (gP : ConLeche.ClassGen) (t tele : Nat)
    (w : Handle) (wP : Expr) (d : Nat) :
    PSpec σ (fun st => dClassGen st g = some gP ∧ Store.decodeE st w = some wP)
      (g.ihParts t tele w d) (ROp RLL2 (gP.ihParts t tele wP d)) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hg, hw⟩ := hpre
  have hcls := (dClassGen_inv hg).2.2.1
  simp only [Ind.ClassGen.ihParts] at hrun
  obtain ⟨o, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, ho⟩ := openPisAtFvarsF_run_gr' hok hw k1
  simp only [ConLeche.ClassGen.ihParts]
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    refine ⟨p1, ?_⟩
    have hn := (Option.some.inj ho).symm
    show _ = none
    rw [hn]; rfl
  | some q =>
    obtain ⟨xs, leaf⟩ := q
    obtain ⟨xsP, leafP, hq, hxs, hleaf⟩ := denoteOpen_some_inv_gr' ho
    simp only [hq, Option.bind_eq_bind, Option.bind_some]
    dsimp only at z1
    obtain ⟨args, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨rfl, hargs⟩ := getAppArgs_run_gr' p1.ok hleaf k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1, _, rfl, hxs, ?_⟩
    have hj := mapM_option_getElem? (st := (IndCtx.store s₀)) hcls t
    show denoteEList _ (List.drop _ args) = some (List.drop _ _)
    rw [List.getD_eq_getElem?_getD]
    split
    · rename_i m hc
      rw [hc] at hj
      obtain ⟨mP, hmP, hd⟩ := hj
      rw [hmP, Option.getD_some, ← (dMajor_inv hd).2.2.2.1]
      exact denoteEList_drop_gr' hargs _
    · rename_i hc
      rw [hc] at hj
      have : gP.cls[t]? = none := hj
      rw [this]
      exact denoteEList_drop_gr' hargs _

/-! ### The minor premise -/

namespace GR

def mapIdxFromP {α β : Type} (f : α → Nat → Option β) : Nat → List α → Option (List β)
  | _, [] => some []
  | k, a :: as => do
    let b ← f a k
    let bs ← mapIdxFromP f (k + 1) as
    pure (b :: bs)

theorem mapM_range'_getD {α β : Type} [Inhabited α] (f : α → Nat → Option β) :
    ∀ (l L : List α) (k : Nat), L.drop k = l →
      (List.range' k l.length).mapM (fun j => f (L.getD j default) j) = mapIdxFromP f k l
  | [], _, _, _ => rfl
  | a :: as, L, k, h => by
    have hk : L.getD k default = a := by
      have h0 : (L.drop k)[0]? = some a := by rw [h]; rfl
      rw [List.getElem?_drop, Nat.add_zero] at h0
      rw [List.getD_eq_getElem?_getD, h0]; rfl
    have h' : L.drop (k + 1) = as := by
      have := congrArg (List.drop 1) h
      simpa [List.drop_drop, Nat.add_comm] using this
    simp only [List.length_cons, List.range'_succ, List.mapM_cons, mapIdxFromP, hk,
      mapM_range'_getD f as L (k + 1) h']

theorem mapM_range_getD {α β : Type} [Inhabited α] (f : α → Nat → Option β) (L : List α)
    (g : Nat → Option β) (hg : ∀ j, g j = f (L.getD j default) j) :
    (List.range L.length).mapM g = mapIdxFromP f 0 L := by
  rw [show g = fun j => f (L.getD j default) j from funext hg, List.range_eq_range']
  exact mapM_range'_getD f L L 0 rfl

theorem recs_eq (nF : Nat) (ks : List Ind.ClassField) :
    ((List.range nF).filterMap fun i =>
      match ks.getD i .ordinary with
      | .recursive t tele => some (i, t, tele)
      | .ordinary => none) =
    ((List.range nF).filterMap fun i =>
      match (ks.map cfOf).getD i .ordinary with
      | .recursive t tele => some (i, t, tele)
      | .ordinary => none) := by
  congr 1
  funext i
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ks[i]? with
  | none => rfl
  | some k => cases k <;> rfl

def minorIhP (gP : ConLeche.ClassGen) (x : ConLeche.ClassCtor) (d : Nat) (fvsP wsP : List Expr)
    (q : Nat × Nat × Nat) (l : Nat) : Option Expr :=
  match q with
  | (i, t, tele) => do
    let e := d + x.nF + l
    let (xs, idx) ← gP.ihParts t tele (wsP.getD i default) e
    pure (closeTelescope (xs.map gP.binder) e
      (Expr.mkAppN (gP.motVar t) (idx ++ [Expr.mkAppN (fvsP.getD i default) xs])))

end GR

theorem ClassGen.minorTy_ihsGo_spec (g : Ind.ClassGen) (gP : ConLeche.ClassGen)
    (x : Ind.ClassCtor) (xP : ConLeche.ClassCtor) (hnF : x.nF = xP.nF) (d : Nat)
    (fvs ws : List Handle) (fvsP wsP : List Expr) :
    ∀ (rest : List (Nat × Nat × Nat)) (l : Nat),
    PSpecP σ (fun st => dClassGen st g = some gP ∧ denoteEList st fvs = some fvsP ∧
        denoteEList st ws = some wsP)
      (Ind.ClassGen.minorTy.ihsGo g x d fvs ws l rest)
      (ROp REL (mapIdxFromP (minorIhP gP xP d fvsP wsP) l rest)) := by
  intro rest
  induction rest with
  | nil =>
    intro l s₀ s' r hok _ hrun
    simp only [Ind.ClassGen.minorTy.ihsGo] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, [], rfl, rfl⟩
  | cons q rest ih =>
    intro l s₀ s' r hok hpre hrun
    obtain ⟨i, t, tele⟩ := q
    obtain ⟨hg, hfvs, hws⟩ := hpre
    simp only [Ind.ClassGen.minorTy.ihsGo] at hrun
    obtain ⟨w, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hw⟩ := exprGetD_spec ws wsP i s₀ s1 w hok hws k1
    obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, ho⟩ := ClassGen.ihParts_spec g gP t tele w _ (d + x.nF + l) s1 s2 o p1.ok
      ⟨dClassGen_ext p1.ext _ _ hg, hw⟩ k2
    have p12 := p1.trans p2
    simp only [mapIdxFromP, minorIhP, ← hnF]
    cases o with
    | none =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
      refine ⟨p12, ?_⟩
      have hn : gP.ihParts t tele (wsP.getD i default) (d + x.nF + l) = none := ho
      show _ = none
      simp only [hn, Option.bind_eq_bind, Option.bind_none]
    | some pr =>
      obtain ⟨xs, idx⟩ := pr
      obtain ⟨⟨xsP, idxP⟩, hq, hxs, hidx⟩ := ho
      simp only [hq, Option.bind_eq_bind, Option.bind_some]
      dsimp only at z2
      obtain ⟨f, s3, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨p3, hf⟩ := exprGetD_spec fvs fvsP i s2 s3 f p2.ok
        (denoteEList_ext_gr' p12.ext _ _ hfvs) k3
      obtain ⟨fx, s4, k4, z4⟩ := AM.bind_ok z3
      obtain ⟨p4, hfx⟩ := mkAppN_run_gr' _ _ p3.ok hf (denoteEList_ext_gr' p3.ext _ _ hxs) k4
      have p14 := p12.trans (p3.trans p4)
      obtain ⟨mt, s5, k5, z5⟩ := AM.bind_ok z4
      obtain ⟨p5, hmt⟩ := ClassGen.motVar_spec g gP t s4 s5 mt p4.ok
        (dClassGen_ext p14.ext _ _ hg) k5
      obtain ⟨body, s6, k6, z6⟩ := AM.bind_ok z5
      obtain ⟨p6, hbody⟩ := mkAppN_run_gr' _ _ p5.ok hmt
        (denoteEList_append_gr' (denoteEList_ext_gr' ((p3.trans p4).trans p5).ext _ _ hidx)
          (show denoteEList _ [fx] = some [(fvsP.getD i default).mkAppN xsP] by
            simp only [denoteEList, denote_ext_gr' hfx p5.ext])) k6
      obtain ⟨bs, s7, k7, z7⟩ := AM.bind_ok z6
      have p16 := (p14.trans p5).trans p6
      obtain ⟨p7, hbs⟩ := mapM_E_pstep (F := gP.binder) (ClassGen.binder_run (g := g) (gP := gP)) xs xsP s6 s7
        bs p6.ok (denoteEList_ext_gr' ((p3.trans p4).trans (p5.trans p6)).ext _ _ hxs) k7
      obtain ⟨ihE, s8, k8, z8⟩ := AM.bind_ok z7
      obtain ⟨p8, hihE⟩ := closeTelescope_spec bs _ _ body _ s7 s8 ihE p7.ok
        ⟨hbs, denote_ext_gr' hbody p7.ext⟩ k8
      have p18 := (p16.trans p7).trans p8
      obtain ⟨o2, s9, k9, z9⟩ := AM.bind_ok z8
      obtain ⟨p9, ho2⟩ := ih (l + 1) s8 s9 o2 p8.ok
        ⟨dClassGen_ext p18.ext _ _ hg, denoteEList_ext_gr' p18.ext _ _ hfvs,
          denoteEList_ext_gr' p18.ext _ _ hws⟩ k9
      cases o2 with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z9
        refine ⟨p18.trans p9, ?_⟩
        have hn : mapIdxFromP (minorIhP gP xP d fvsP wsP) (l + 1) rest = none := ho2
        show _ = none
        simp only [hn, Option.bind_none]; rfl
      | some ihs =>
        obtain ⟨ihsP, hihs, hihsd⟩ := ho2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z9
        refine ⟨p18.trans p9, (ConLeche.closeTelescope (xsP.map gP.binder) (d + x.nF + l)
          ((gP.motVar t).mkAppN (idxP ++ [(fvsP.getD i default).mkAppN xsP]))) :: ihsP,
          ?_, ?_⟩
        · simp only [hihs, Option.bind_some, Option.pure_def]
        · apply REL_of_gr'
          show denoteEList _ (ihE :: ihs) = _
          simp only [denoteEList, denote_ext_gr' hihE p9.ext, denoteEList_of_REL_gr' hihsd, hnF]

theorem ClassGen.minorTy_spec (g : Ind.ClassGen) (gP : ConLeche.ClassGen) (c : Nat)
    (x : Ind.ClassCtor) (xP : ConLeche.ClassCtor) (d : Nat) :
    PSpecP σ (fun st => dClassGen st g = some gP ∧ dClassCtor st x = some xP)
      (g.minorTy c x d) (ROp RE (gP.minorTy c xP d)) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hg, hx⟩ := hpre
  obtain ⟨hnP, -, hcls, -, -, -, -, -⟩ := dClassGen_inv hg
  obtain ⟨hcv, hnF, hkinds, htyD, htyN⟩ := dClassCtor_inv hx
  simp only [Ind.ClassGen.minorTy] at hrun
  obtain ⟨ci, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hci⟩ := targetMajorAt_spec g.cls gP.cls c s₀ s1 ci hok hcls k1
  obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨p2, ho⟩ := openPisAtFvarsF_run_gr' p1.ok (denote_ext_gr' htyD p1.ext) k2
  have p12 := p1.trans p2
  simp only [ConLeche.ClassGen.minorTy]
  rw [hnF] at ho
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p12, ?_⟩
    have hn := (Option.some.inj ho).symm
    show _ = none
    simp only [hn, Option.bind_eq_bind, Option.bind_none]
  | some q =>
    obtain ⟨fvs, res⟩ := q
    obtain ⟨fvsP, resP, hq, hfvs, hres⟩ := denoteOpen_some_inv_gr' ho
    simp only [hq, Option.bind_eq_bind, Option.bind_some]
    dsimp only at z2
    obtain ⟨o2, s3, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨p3, ho2⟩ := targetPiDomsWith_spec fvs fvsP x.tyN xP.tyN s2 s3 o2 p2.ok
      ⟨hfvs, denote_ext_gr' htyN p12.ext⟩ k3
    cases o2 with
    | none =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
      refine ⟨p12.trans p3, ?_⟩
      have hn : ConLeche.targetPiDomsWith fvsP xP.tyN = none := ho2
      show _ = none
      simp only [hn, Option.bind_none]
    | some ws =>
      obtain ⟨wsP, hws, hwsd⟩ := ho2
      simp only [hws, Option.bind_some]
      dsimp only at z3
      have p13 := p12.trans p3
      obtain ⟨o3, s4, k4, z4⟩ := AM.bind_ok z3
      generalize hT : List.filterMap _ (List.range x.nF) = T at k4
      obtain ⟨p4, ho3⟩ := ClassGen.minorTy_ihsGo_spec g gP x xP hnF d fvs ws fvsP wsP _ 0
        s3 s4 o3 p3.ok
        ⟨dClassGen_ext p13.ext _ _ hg, denoteEList_ext_gr' p3.ext _ _ hfvs, denoteEList_of_REL_gr' hwsd⟩ k4
      rw [GR.mapM_range_getD (GR.minorIhP gP xP d fvsP wsP) _ _ ?hg]
      case hg => intro j; rfl
      generalize hU : List.filterMap _ (List.range xP.nF) = U
      have hUT : U = T := by
        rw [← hU, ← hT, hkinds, ← hnF]; exact (recs_eq _ _).symm
      subst hUT
      cases o3 with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z4
        refine ⟨p13.trans p4, ?_⟩
        have hn := ho3
        simp only [ROp] at hn
        show _ = none
        simp only [hn, Option.bind_none]
      | some ihs =>
        obtain ⟨ihsP, hihs, hihsd⟩ := ho3
        simp only [hihs, Option.bind_some]
        dsimp only at z4
        have p14 := p13.trans p4
        obtain ⟨ra, s5, k5, z5⟩ := AM.bind_ok z4
        obtain ⟨rfl, hra⟩ := getAppArgs_run_gr' p4.ok (denote_ext_gr' hres (p3.ext.trans p4.ext)) k5
        obtain ⟨hind, hlvls, hds, hnPc, -⟩ := dMajor_inv (dMajor_ext (p2.ext.trans (p3.ext.trans p4.ext)) _ _ hci)
        obtain ⟨cc, s6, k6, z6⟩ := AM.bind_ok z5
        obtain ⟨p6, hcc⟩ := internConstE_run_gr' p4.ok
          (denoteCV_name_gr' (dExt_denoteCV p14.ext _ _ hcv)) hlvls k6
        obtain ⟨capp, s7, k7, z7⟩ := AM.bind_ok z6
        obtain ⟨p7, hcapp⟩ := mkAppN_run_gr' _ _ p6.ok hcc
          (denoteEList_append_gr' (denoteEList_ext_gr' p6.ext _ _ hds)
            (denoteEList_ext_gr' (p3.ext.trans (p4.ext.trans p6.ext)) _ _ hfvs)) k7
        have p17 := (p14.trans p6).trans p7
        obtain ⟨mc, s8, k8, z8⟩ := AM.bind_ok z7
        obtain ⟨p8, hmc⟩ := ClassGen.motVar_spec g gP c s7 s8 mc p7.ok
          (dClassGen_ext p17.ext _ _ hg) k8
        obtain ⟨concl, s9, k9, z9⟩ := AM.bind_ok z8
        have hra8 : denoteEList (IndCtx.store s8) (ra.drop ci.nPc) =
            some (resP.getAppArgs.drop (gP.cls.getD c default).nPc) := by
          rw [← hnPc]
          exact denoteEList_drop_gr' (denoteEList_ext_gr' (p6.ext.trans (p7.ext.trans p8.ext)) _ _ hra) _
        have hcapp8 : denoteEList (IndCtx.store s8) [capp] =
            some [Expr.mkAppN (.const xP.cv.name (gP.cls.getD c default).lvls)
              ((gP.cls.getD c default).ds ++ fvsP)] := by
          simp only [denoteEList, denote_ext_gr' hcapp p8.ext]
        obtain ⟨p9, hconcl⟩ := mkAppN_run_gr' _ _ p8.ok hmc (denoteEList_append_gr' hra8 hcapp8) k9
        have p19 := (p17.trans p8).trans p9
        obtain ⟨fbs, s10, k10, z10⟩ := AM.bind_ok z9
        obtain ⟨p10, hfbs⟩ := mapM_E_pstep (F := gP.binder) (ClassGen.binder_run (g := g) (gP := gP)) fvs fvsP
          s9 s10 fbs p9.ok (denoteEList_ext_gr' (p3.ext.trans (p4.ext.trans (p6.ext.trans
            (p7.ext.trans (p8.ext.trans p9.ext))))) _ _ hfvs) k10
        obtain ⟨rr, s11, k11, z11⟩ := AM.bind_ok z10
        obtain ⟨p11, hrr⟩ := closeTelescope_spec _ _ d concl _ s10 s11 rr p10.ok
          ⟨denoteEList_append_gr' hfbs
            (denoteEList_ext_gr' (p6.ext.trans (p7.ext.trans (p8.ext.trans (p9.ext.trans
              p10.ext)))) _ _ (denoteEList_of_REL_gr' hihsd)), denote_ext_gr' hconcl p10.ext⟩ k11
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z11
        exact ⟨(p19.trans p10).trans p11, _, rfl, hrr⟩

/-! ### The prefix -/

namespace GR

def isMotiveP : ConLeche.ClassSlot → Bool
  | .motive _ => true
  | _ => false

def slotP (gP : ConLeche.ClassGen) (sl : ConLeche.ClassSlot) (s : Nat) : Option Expr :=
  match sl with
  | .motive _ =>
    gP.motiveTy ((List.range s).filter fun s' => isMotiveP (gP.slots.getD s' default)).length
      (gP.nP + s)
  | .minor c C _ => do
    let x ← (gP.ctors.getD c []).find? (·.cv.name == C)
    gP.minorTy c x (gP.nP + s)

theorem motive_count {st : Store} {slots : List Ind.ClassSlot}
    {slotsP : List ConLeche.ClassSlot} (h : slots.mapM (dSlot st) = some slotsP)
    (pA : Ind.ClassSlot → Bool) (hA : ∀ a aP, dSlot st a = some aP → pA a = isMotiveP aP) :
    ∀ s, s ≤ slots.length → ((slots.take s).filter pA).length =
      ((List.range s).filter fun s' => isMotiveP (slotsP.getD s' default)).length := by
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    rw [List.take_add_one, List.range_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append, ih (by omega)]
    congr 1
    have hj := mapM_option_getElem? (st := st) h s
    have hlt : s < slots.length := by omega
    rw [List.getElem?_eq_getElem hlt] at hj ⊢
    obtain ⟨aP, haP, hd⟩ := hj
    simp only [Option.toList_some, List.filter_cons, List.filter_nil, hA _ _ hd,
      List.getD_eq_getElem?_getD, haP, Option.getD_some]
    split <;> rfl

theorem find_ctor {st : Store} (hwf : Store.WF st) {C : Handle} {CP : ConLeche.Name}
    (hC : Store.decodeN st C = some CP) :
    ∀ (xs : List Ind.ClassCtor) (xsP : List ConLeche.ClassCtor),
      xs.mapM (dClassCtor st) = some xsP →
      ROp (fun xP st x => dClassCtor st x = some xP) (xsP.find? (·.cv.name == CP)) st
        (xs.find? (·.cv.name == C))
  | [], xsP, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | x :: xs, xsP, h => by
    obtain ⟨xP, xsP', rfl, hx, hxs⟩ := mapM_option_cons_inv h
    have hn := denoteCV_name_gr' (dClassCtor_inv hx).1
    have hb := beq_handle_eq_gr' hwf hn hC
    simp only [List.find?_cons]
    rw [hb]
    cases (xP.cv.name == CP)
    · exact find_ctor hwf hC xs xsP' hxs
    · exact ⟨xP, rfl, hx⟩

end GR

theorem ClassGen.prefixBinders_slotsGo_spec (g : Ind.ClassGen) (gP : ConLeche.ClassGen) :
    ∀ (rest : List Ind.ClassSlot) (s : Nat), g.slots.drop s = rest →
    PSpecP σ (fun st => dClassGen st g = some gP)
      (Ind.ClassGen.prefixBinders.slotsGo g s rest)
      (ROp REL (mapIdxFromP (GR.slotP gP) s (gP.slots.drop s))) := by
  intro rest
  induction rest with
  | nil =>
    intro s hdrop s₀ s' r hok hg hrun
    simp only [Ind.ClassGen.prefixBinders.slotsGo] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    have hsl := (dClassGen_inv hg).2.2.2.2.1
    have hlen := ConLeche.option_mapM_length hsl
    have : gP.slots.drop s = [] := by
      rw [List.drop_eq_nil_iff] at hdrop ⊢; omega
    rw [this]
    exact ⟨PStep.refl hok, [], rfl, rfl⟩
  | cons sl sls ih =>
    intro s hdrop s₀ s' r hok hg hrun
    obtain ⟨hnP, -, -, -, hsl, hctors, -, -⟩ := dClassGen_inv hg
    have hlen := ConLeche.option_mapM_length hsl
    have hslen : s < g.slots.length := by
      have : (g.slots.drop s).length = sls.length + 1 := by rw [hdrop]; rfl
      rw [List.length_drop] at this; omega
    have hj := mapM_option_getElem? (st := (IndCtx.store s₀)) hsl s
    have hsl0 : g.slots[s]? = some sl := by
      have h0 : (g.slots.drop s)[0]? = some sl := by rw [hdrop]; rfl
      rwa [List.getElem?_drop, Nat.add_zero] at h0
    rw [hsl0] at hj
    obtain ⟨slP, hslP, hdsl⟩ := hj
    have hdropP : gP.slots.drop s = slP :: gP.slots.drop (s + 1) := by
      have hlt : s < gP.slots.length := by omega
      rw [List.drop_eq_getElem_cons hlt]
      rw [List.getElem?_eq_getElem hlt] at hslP
      rw [Option.some.inj hslP]
    have hdrop' : g.slots.drop (s + 1) = sls := by
      have := congrArg (List.drop 1) hdrop
      simpa [List.drop_drop, Nat.add_comm] using this
    rw [hdropP]
    simp only [mapIdxFromP]
    simp only [Ind.ClassGen.prefixBinders.slotsGo] at hrun
    cases sl
    case' motive k =>
      simp only [dSlot, Option.map_eq_some_iff] at hdsl
      obtain ⟨kP, -, rfl⟩ := hdsl
      dsimp only at hrun
      obtain ⟨tyo, s1, k1, z1⟩ := AM.bind_ok hrun
      obtain ⟨p1, ho⟩ := ClassGen.motiveTy_spec g gP _ _ s₀ s1 tyo hok hg k1
      rw [GR.motive_count hsl _ (fun a aP had => by
        cases a with
        | motive _ =>
          simp only [dSlot, Option.map_eq_some_iff] at had
          obtain ⟨_, _, rfl⟩ := had; rfl
        | minor _ _ _ =>
          simp only [dSlot, Option.map_eq_some_iff] at had
          obtain ⟨_, _, rfl⟩ := had; rfl) s (by omega), hnP] at ho
      obtain ⟨X, hXo, hslot⟩ : ∃ X : Option Expr, ROp RE X (IndCtx.store s1) tyo ∧
          GR.slotP gP (.motive kP) s = X := ⟨_, ho, rfl⟩
      clear k1 ho
      rw [hslot]
    case' minor c C ihs =>
      simp only [dSlot, Option.map_eq_some_iff] at hdsl
      obtain ⟨CP, hCP, rfl⟩ := hdsl
      have hcj := mapM_option_getElem? (st := (IndCtx.store s₀)) hctors c
      have hcs : (g.ctors.getD c []).mapM (dClassCtor (IndCtx.store s₀)) =
          some (gP.ctors.getD c []) := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        cases hc : g.ctors[c]? with
        | none =>
          rw [hc] at hcj
          have : gP.ctors[c]? = none := hcj
          rw [this]; rfl
        | some xs =>
          rw [hc] at hcj
          obtain ⟨xsP, hxsP, hd⟩ := hcj
          rw [hxsP]; exact hd
      have hf := GR.find_ctor hok.wf hCP _ _ hcs
      dsimp only at hrun
      generalize hfx : List.find? _ (g.ctors.getD c []) = fx at hrun
      rw [hfx] at hf
      cases fx
      case' none =>
        have hn : (gP.ctors.getD c []).find? (·.cv.name == CP) = none := hf
        dsimp only at hrun
        obtain ⟨tyo, s1, k1, z1⟩ := AM.bind_ok hrun
        obtain ⟨htyo, hs1⟩ := AM.pure_ok k1
        have p1 : PStep s₀ s1 := by rw [hs1]; exact PStep.refl hok
        have hXo0 : ROp RE (none : Option Expr) (IndCtx.store s1) tyo := by rw [htyo]; rfl
        have hslot0 : GR.slotP gP (.minor c CP ihs) s =
            (none : Option Expr) := by
          simp only [GR.slotP, hn, Option.bind_eq_bind, Option.bind_none]
        obtain ⟨X, hXo, hslot⟩ : ∃ X : Option Expr, ROp RE X (IndCtx.store s1) tyo ∧
            GR.slotP gP (.minor c CP ihs) s = X :=
          ⟨none, hXo0, hslot0⟩
        clear k1 htyo hs1
        rw [hslot]
      case' some x =>
        obtain ⟨xP, hxP, hdx⟩ := hf
        dsimp only at hrun
        obtain ⟨tyo, s1, k1, z1⟩ := AM.bind_ok hrun
        obtain ⟨p1, ho⟩ := ClassGen.minorTy_spec g gP c x xP (g.nP + s) s₀ s1 tyo hok
          ⟨hg, hdx⟩ k1
        rw [hnP] at ho
        obtain ⟨X, hXo, hslot⟩ : ∃ X : Option Expr, ROp RE X (IndCtx.store s1) tyo ∧
            GR.slotP gP (.minor c CP ihs) s = X :=
          ⟨_, ho, by simp only [GR.slotP, hxP, Option.bind_eq_bind, Option.bind_some]⟩
        clear k1 ho
        rw [hslot]
    all_goals
      cases tyo with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
        refine ⟨p1, ?_⟩
        have hn : X = none := hXo
        show _ = none
        simp only [hn, Option.bind_eq_bind, Option.bind_none]
      | some ty =>
        obtain ⟨tP, htP, hty⟩ := hXo
        simp only [htP, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        dsimp only at z1
        obtain ⟨o2, s2, k2, z2⟩ := AM.bind_ok z1
        obtain ⟨p2, ho2⟩ := ih (s + 1) hdrop' s1 s2 o2 p1.ok
          (dClassGen_ext p1.ext _ _ hg) k2
        cases o2 with
        | none =>
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
          refine ⟨p1.trans p2, ?_⟩
          have hn : mapIdxFromP (GR.slotP gP) (s + 1) (gP.slots.drop (s + 1)) = none := ho2
          show _ = none
          simp only [hn, Option.bind_none]
        | some rs =>
          obtain ⟨rsP, hrs, hrsd⟩ := ho2
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
          refine ⟨p1.trans p2, tP :: rsP, ?_, ?_⟩
          · simp only [hrs, Option.bind_some]
          · apply REL_of_gr'
            show denoteEList _ (ty :: rs) = _
            simp only [denoteEList, denote_ext_gr' hty p2.ext, denoteEList_of_REL_gr' hrsd]

theorem ClassGen.prefixBinders_spec (g : Ind.ClassGen) (gP : ConLeche.ClassGen) :
    PSpecP σ (fun st => dClassGen st g = some gP) g.prefixBinders
      (ROp REL gP.prefixBinders) := by
  intro s₀ s' r hok hg hrun
  obtain ⟨-, hpar, -, -, -, -, -, -⟩ := dClassGen_inv hg
  simp only [Ind.ClassGen.prefixBinders] at hrun
  obtain ⟨pbs, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hpbs⟩ := mapM_E_pstep (F := gP.binder) (ClassGen.binder_run (g := g) (gP := gP)) g.params
    gP.params s₀ s1 pbs hok hpar k1
  obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨p2, ho⟩ := ClassGen.prefixBinders_slotsGo_spec g gP g.slots 0 rfl s1 s2 o p1.ok
    (dClassGen_ext p1.ext _ _ hg) k2
  simp only [ConLeche.ClassGen.prefixBinders]
  rw [GR.mapM_range_getD (GR.slotP gP) _ _ ?hg]
  case hg => intro j; rfl
  rw [List.drop_zero] at ho
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1.trans p2, ?_⟩
    have hn : mapIdxFromP (GR.slotP gP) 0 gP.slots = none := ho
    show _ = none
    simp only [hn, Option.bind_eq_bind, Option.bind_none]
  | some sbs =>
    obtain ⟨sbsP, hsbs, hsbsd⟩ := ho
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1.trans p2, _, ?_, REL_of_gr' (denoteEList_append_gr' (denoteEList_ext_gr' p2.ext _ _ hpbs)
      (denoteEList_of_REL_gr' hsbsd))⟩
    simp only [hsbs, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-! ### The recursor type and the rule -/

theorem classGenRecTy_spec (g : Ind.ClassGen) (gP : ConLeche.ClassGen) (c : Nat) :
    PSpecP σ (fun st => dClassGen st g = some gP) (Ind.classGenRecTy g c)
      (ROp RE (ConLeche.classGenRecTy gP c)) := by
  intro s₀ s' r hok hg hrun
  obtain ⟨-, -, -, -, -, -, -, hpre⟩ := dClassGen_inv hg
  have hlen : g.pre.length = gP.pre.length := denoteEList_length_gr' hpre
  simp only [Ind.classGenRecTy] at hrun
  obtain ⟨o, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, ho⟩ := ClassGen.major_spec g gP c _ s₀ s1 o hok hg k1
  rw [hlen] at ho
  simp only [ConLeche.classGenRecTy]
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    refine ⟨p1, ?_⟩
    have hn : gP.major c gP.pre.length = none := ho
    show _ = none
    simp only [hn, Option.bind_eq_bind, Option.bind_none]
  | some q =>
    obtain ⟨ifs, maj⟩ := q
    obtain ⟨⟨ifsP, majP⟩, hq, hifs, hmaj⟩ := ho
    simp only [hq, Option.bind_eq_bind, Option.bind_some]
    dsimp only at z1
    have hil : ifs.length = ifsP.length := denoteEList_length_gr' hifs
    obtain ⟨t, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, ht⟩ := internFVarE_run_gr' p1.ok hmaj k2
    have ht' : Store.decodeE (IndCtx.store s2) t = some (.fvar (gP.pre.length + ifsP.length) majP) := by
      rw [ht, hlen, hil]
    obtain ⟨ibs, s3, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨p3, hibs⟩ := mapM_E_pstep (F := gP.binder) (ClassGen.binder_run (g := g) (gP := gP)) ifs ifsP
      s2 s3 ibs p2.ok (denoteEList_ext_gr' p2.ext _ _ hifs) k3
    have p13 := p1.trans (p2.trans p3)
    obtain ⟨mv, s4, k4, z4⟩ := AM.bind_ok z3
    obtain ⟨p4, hmv⟩ := ClassGen.motVar_spec g gP c s3 s4 mv p3.ok
      (dClassGen_ext p13.ext _ _ hg) k4
    obtain ⟨body, s5, k5, z5⟩ := AM.bind_ok z4
    have hargs : denoteEList (IndCtx.store s4) (ifs ++ [t]) =
        some (ifsP ++ [.fvar (gP.pre.length + ifsP.length) majP]) :=
      denoteEList_append_gr' (denoteEList_ext_gr' ((p2.trans p3).trans p4).ext _ _ hifs)
        (by simp only [denoteEList, denote_ext_gr' ht' (p3.ext.trans p4.ext)])
    obtain ⟨p5, hbody⟩ := mkAppN_run_gr' _ _ p4.ok hmv hargs k5
    obtain ⟨rr, s6, k6, z6⟩ := AM.bind_ok z5
    have hbs : denoteEList (IndCtx.store s5) (g.pre ++ ibs ++ [maj]) =
        some (gP.pre ++ ifsP.map gP.binder ++ [majP]) := by
      refine denoteEList_append_gr' (denoteEList_append_gr'
        (denoteEList_ext_gr' (p13.trans (p4.trans p5)).ext _ _ hpre)
        (denoteEList_ext_gr' (p4.trans p5).ext _ _ hibs)) ?_
      simp only [denoteEList, denote_ext_gr' hmaj (p2.trans (p3.trans (p4.trans p5))).ext]
    obtain ⟨p6, hrr⟩ := closeTelescope_spec _ _ 0 body _ s5 s6 rr p5.ok ⟨hbs, hbody⟩ k6
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z6
    exact ⟨(p13.trans (p4.trans p5)).trans p6, _, rfl, hrr⟩

theorem classRecOf_rel {st : Store} (recCls : List Nat) {cvGs : List CValH}
    {cvGsP : List ConstantVal} (h : cvGs.mapM (Store.decCV st) = some cvGsP) (t : Nat) :
    ROp (fun n st r => Store.decodeN st r = some n) (ConLeche.classRecOf recCls cvGsP t) st
      (Ind.classRecOf recCls cvGs t) := by
  have hlen : cvGs.length = cvGsP.length := (ConLeche.option_mapM_length h).symm
  simp only [Ind.classRecOf, ConLeche.classRecOf, hlen]
  cases hf : (List.range cvGsP.length).find? (fun r => recCls.getD r 0 == t) with
  | none => rfl
  | some j =>
    have hj : j < cvGsP.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    refine ⟨(cvGsP.getD j default).name, rfl, ?_⟩
    have hj' : j < cvGs.length := by omega
    have hjj := mapM_option_getElem? (st := st) h j
    rw [List.getElem?_eq_getElem hj'] at hjj
    obtain ⟨cP, hcP, hd⟩ := hjj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    rw [hcP, Option.getD_some]
    exact denoteCV_name_gr' hd

namespace GR

def filterMapOP {α β : Type} (f : α → Option (Option β)) : List α → Option (List β)
  | [] => some []
  | a :: l => do
    match ← f a with
    | none => filterMapOP f l
    | some b => do
      let bs ← filterMapOP f l
      pure (b :: bs)

theorem filterMapM_eq {α β : Type} (f : α → Option (Option β)) :
    ∀ (l : List α), l.filterMapM f = filterMapOP f l
  | [] => rfl
  | a :: l => by
    rw [List.filterMapM_cons, filterMapM_eq f l]
    simp only [filterMapOP]
    cases f a with
    | none => rfl
    | some b =>
      cases b with
      | none => rfl
      | some b => rfl

theorem mapM_pstepP {α β γ : Type} (f : α → AM σ β) (g : α → γ)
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
      (fun x hx => hPx p1.ext (hP x (by simp [hx]))) k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hz2
    exact ⟨p1.trans p2, hRx p2.ext hb, hcs⟩

theorem find_hit {st : Store} (hwf : Store.WF st) (c : Nat) {C : Handle} {CP : ConLeche.Name}
    (hC : Store.decodeN st C = some CP) :
    ∀ (k : Nat) (sls : List Ind.ClassSlot) (slsP : List ConLeche.ClassSlot),
      sls.mapM (dSlot st) = some slsP →
      ((List.range' k sls.length).zip sls |>.find? fun (_, sl) =>
          match sl with
          | .minor c' C' _ => c' == c && C' == C
          | .motive _ => false).map (·.1) =
      ((List.range' k slsP.length).zip slsP |>.find? fun (_, sl) =>
          match sl with
          | .minor c' C' _ => c' == c && C' == CP
          | _ => false).map (·.1)
  | _, [], slsP, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | k, sl :: sls, slsP, h => by
    obtain ⟨slP, slsP', rfl, hd, hds⟩ := mapM_option_cons_inv h
    simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.find?_cons]
    have ih := find_hit hwf c hC (k + 1) sls slsP' hds
    cases sl with
    | motive key =>
      simp only [dSlot, Option.map_eq_some_iff] at hd
      obtain ⟨_, _, rfl⟩ := hd
      exact ih
    | minor c' C' ihs =>
      simp only [dSlot, Option.map_eq_some_iff] at hd
      obtain ⟨CP', hCP', rfl⟩ := hd
      dsimp only
      rw [beq_handle_eq_gr' hwf hCP' hC]
      split
      · rfl
      · exact ih

end GR

namespace GR

def callP (gP : ConLeche.ClassGen) (recCls : List Nat) (cvGsP : List ConstantVal)
    (rlvlsP : List Level) (xP : ConLeche.ClassCtor) (fvsP wsP pvarsP : List Expr) (rP : Nat)
    (i : Nat) : Option (Option Expr) :=
  match xP.kinds.getD i .ordinary with
  | .ordinary => some none
  | .recursive t tele => do
    let f := fvsP.getD i default
    let (xs, idx) ← gP.ihParts t tele (wsP.getD i default) (rP + xP.nF)
    let r ← ConLeche.classRecOf recCls cvGsP t
    pure (some (ConLeche.closeLams (xs.map gP.binder) (rP + xP.nF)
      (Expr.mkAppN (.const r rlvlsP) (pvarsP ++ idx ++ [Expr.mkAppN f xs]))))

end GR

theorem classGenRule_callsGo_spec (g : Ind.ClassGen) (gP : ConLeche.ClassGen)
    (recCls : List Nat) (cvGs : List CValH) (cvGsP : List ConstantVal)
    (rlvls : Handle) (rlvlsP : List Level) (x : Ind.ClassCtor) (xP : ConLeche.ClassCtor)
    (hnF : x.nF = xP.nF) (hkinds : xP.kinds = x.kinds.map cfOf) (rP : Nat)
    (fvs ws pvars : List Handle) (fvsP wsP pvarsP : List Expr) :
    ∀ (n i : Nat),
    PSpecP σ (fun st => dClassGen st g = some gP ∧ denoteEList st fvs = some fvsP ∧
        denoteEList st ws = some wsP ∧ denoteEList st pvars = some pvarsP ∧
        cvGs.mapM (Store.decCV st) = some cvGsP ∧ Store.decodeLs st rlvls = some rlvlsP)
      (Ind.classGenRule.callsGo g recCls cvGs rlvls x rP fvs ws pvars n i)
      (ROp REL (GR.filterMapOP (GR.callP gP recCls cvGsP rlvlsP xP fvsP wsP pvarsP rP)
        (List.range' i n))) := by
  intro n
  induction n with
  | zero =>
    intro i s₀ s' r hok _ hrun
    simp only [Ind.classGenRule.callsGo] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, [], rfl, rfl⟩
  | succ n ih =>
    intro i s₀ s' r hok hpre hrun
    obtain ⟨hg, hfvs, hws, hpv, hcv, hrl⟩ := hpre
    simp only [Ind.classGenRule.callsGo] at hrun
    simp only [List.range'_succ, GR.filterMapOP]
    have hk : xP.kinds.getD i .ordinary = cfOf (x.kinds.getD i .ordinary) := by
      rw [hkinds, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases x.kinds[i]? <;> rfl
    simp only [GR.callP, hk]
    generalize x.kinds.getD i .ordinary = kd at hrun
    cases kd with
    | ordinary =>
      simp only [cfOf]
      exact ih (i + 1) s₀ s' r hok ⟨hg, hfvs, hws, hpv, hcv, hrl⟩ hrun
    | recursive t tele =>
      simp only [cfOf]
      dsimp only at hrun
      obtain ⟨w, s1, k1, z1⟩ := AM.bind_ok hrun
      obtain ⟨p1, hw⟩ := exprGetD_spec ws wsP i s₀ s1 w hok hws k1
      obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨p2, ho⟩ := ClassGen.ihParts_spec g gP t tele w _ (rP + x.nF) s1 s2 o p1.ok
        ⟨dClassGen_ext p1.ext _ _ hg, hw⟩ k2
      rw [hnF] at ho
      have p12 := p1.trans p2
      cases o with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
        refine ⟨p12, ?_⟩
        have hn : gP.ihParts t tele (wsP.getD i default) (rP + xP.nF) = none := ho
        show _ = none
        simp only [hn, Option.bind_eq_bind, Option.bind_none]
      | some pr =>
        obtain ⟨xs, idx⟩ := pr
        obtain ⟨⟨xsP, idxP⟩, hq, hxs, hidx⟩ := ho
        simp only [hq, Option.bind_eq_bind, Option.bind_some]
        dsimp only at z2
        have hro := classRecOf_rel (st := (IndCtx.store s2)) recCls
          (dExt_denoteCV.list p12.ext _ _ hcv) t
        revert z2
        cases hr : Ind.classRecOf recCls cvGs t with
        | none =>
          intro z2
          rw [hr] at hro
          have hn : ConLeche.classRecOf recCls cvGsP t = none := hro
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
          refine ⟨p12, ?_⟩
          show _ = none
          simp only [hn, Option.bind_none]
        | some rn =>
          intro z2
          rw [hr] at hro
          obtain ⟨rnP, hrn, hrnd⟩ := hro
          simp only [hrn, Option.bind_some]
          dsimp only at z2
          obtain ⟨f, s3, k3, z3⟩ := AM.bind_ok z2
          obtain ⟨p3, hf⟩ := exprGetD_spec fvs fvsP i s2 s3 f p2.ok
            (denoteEList_ext_gr' p12.ext _ _ hfvs) k3
          obtain ⟨fx, s4, k4, z4⟩ := AM.bind_ok z3
          obtain ⟨p4, hfx⟩ := mkAppN_run_gr' _ _ p3.ok hf (denoteEList_ext_gr' p3.ext _ _ hxs) k4
          have p14 := p12.trans (p3.trans p4)
          obtain ⟨rc, s5, k5, z5⟩ := AM.bind_ok z4
          obtain ⟨p5, hrc⟩ := internConstE_run_gr' p4.ok
            (denoteN_ext_gr' hrnd (p3.ext.trans p4.ext)) (denoteLs_ext_gr' hrl p14.ext) k5
          obtain ⟨app, s6, k6, z6⟩ := AM.bind_ok z5
          have hfx5 : denoteEList (IndCtx.store s5) [fx] = some [(fvsP.getD i default).mkAppN xsP] := by
            simp only [denoteEList, denote_ext_gr' hfx p5.ext]
          have hargs := denoteEList_append_gr' (denoteEList_append_gr'
            (denoteEList_ext_gr' (p14.trans p5).ext _ _ hpv)
            (denoteEList_ext_gr' ((p3.trans p4).trans p5).ext _ _ hidx)) hfx5
          obtain ⟨p6, happ⟩ := mkAppN_run_gr' _ _ p5.ok hrc hargs k6
          obtain ⟨bs, s7, k7, z7⟩ := AM.bind_ok z6
          obtain ⟨p7, hbs⟩ := mapM_E_pstep (F := gP.binder) (ClassGen.binder_run (g := g) (gP := gP)) xs xsP s6 s7
            bs p6.ok (denoteEList_ext_gr' ((p3.trans p4).trans (p5.trans p6)).ext _ _ hxs) k7
          obtain ⟨call, s8, k8, z8⟩ := AM.bind_ok z7
          obtain ⟨p8, hcall⟩ := closeLams_spec bs _ _ app _ s7 s8 call p7.ok
            ⟨hbs, denote_ext_gr' happ p7.ext⟩ k8
          rw [hnF] at hcall
          have p18 := ((p14.trans p5).trans (p6.trans p7)).trans p8
          obtain ⟨o2, s9, k9, z9⟩ := AM.bind_ok z8
          obtain ⟨p9, ho2⟩ := ih (i + 1) s8 s9 o2 p8.ok
            ⟨dClassGen_ext p18.ext _ _ hg, denoteEList_ext_gr' p18.ext _ _ hfvs,
              denoteEList_ext_gr' p18.ext _ _ hws, denoteEList_ext_gr' p18.ext _ _ hpv,
              dExt_denoteCV.list p18.ext _ _ hcv, denoteLs_ext_gr' hrl p18.ext⟩ k9
          simp only [Option.pure_def, Option.bind_some]
          cases o2 with
          | none =>
            obtain ⟨rfl, rfl⟩ := AM.pure_ok z9
            refine ⟨p18.trans p9, ?_⟩
            have hn := ho2
            simp only [ROp] at hn
            show _ = none
            simp only [hn, Option.bind_none]
          | some rs =>
            obtain ⟨rsP, hrs, hrsd⟩ := ho2
            obtain ⟨rfl, rfl⟩ := AM.pure_ok z9
            refine ⟨p18.trans p9, (ConLeche.closeLams (xsP.map gP.binder) (rP + xP.nF)
              ((Expr.const rnP rlvlsP).mkAppN (pvarsP ++ idxP ++
                [(fvsP.getD i default).mkAppN xsP]))) :: rsP, ?_, ?_⟩
            · simp only [hrs, Option.bind_some]
            · apply REL_of_gr'
              show denoteEList _ (call :: rs) = _
              simp only [denoteEList, denote_ext_gr' hcall p9.ext, denoteEList_of_REL_gr' hrsd]

theorem classGenRule_spec (g : Ind.ClassGen) (gP : ConLeche.ClassGen)
    (recCls : List Nat) (cvGs : List CValH) (cvGsP : List ConstantVal)
    (rlvls : Handle) (rlvlsP : List Level) (c : Nat) (x : Ind.ClassCtor)
    (xP : ConLeche.ClassCtor) :
    PSpecP σ (fun st => dClassGen st g = some gP ∧ dClassCtor st x = some xP ∧
        cvGs.mapM (Store.decCV st) = some cvGsP ∧ Store.decodeLs st rlvls = some rlvlsP)
      (Ind.classGenRule g recCls cvGs rlvls c x)
      (ROp RE (ConLeche.classGenRule gP (ConLeche.classRecOf recCls cvGsP) rlvlsP c xP)) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hg, hx, hcv, hrl⟩ := hpre
  obtain ⟨hnP, hpar, -, -, hsl, -, -, hpre⟩ := dClassGen_inv hg
  obtain ⟨hcvx, hnF, hkinds, htyD, htyN⟩ := dClassCtor_inv hx
  have hlen : g.pre.length = gP.pre.length := denoteEList_length_gr' hpre
  have hsll : g.slots.length = gP.slots.length := (ConLeche.option_mapM_length hsl).symm
  have hhit := GR.find_hit hok.wf c (denoteCV_name_gr' hcvx) 0 g.slots gP.slots hsl
  rw [← List.range_eq_range', ← List.range_eq_range'] at hhit
  simp only [Ind.classGenRule] at hrun
  simp only [ConLeche.classGenRule]
  generalize hU : List.find? _ ((List.range gP.slots.length).zip gP.slots) = U
  generalize hT : List.find? _ ((List.range g.slots.length).zip g.slots) = T at hrun
  have hUT : T.map (·.1) = U.map (·.1) := by rw [← hU, ← hT]; exact hhit
  cases T with
  | none =>
    have hn : U = none := by
      cases U with
      | none => rfl
      | some _ => simp at hUT
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨PStep.refl hok, ?_⟩
    show _ = none
    simp only [hn, Option.bind_eq_bind, Option.bind_none]
  | some hs =>
    obtain ⟨sidx, sl⟩ := hs
    obtain ⟨⟨sidx', slP⟩, rfl, hsid⟩ : ∃ u, U = some u ∧ sidx = u.1 := by
      cases U with
      | none => simp at hUT
      | some u => exact ⟨u, rfl, by simpa using hUT⟩
    subst hsid
    simp only [Option.bind_eq_bind, Option.bind_some]
    dsimp only at hrun
    obtain ⟨o, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, ho⟩ := openPisAtFvarsF_run_gr' hok htyD k1
    rw [hnF, hlen] at ho
    cases o with
    | none =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      refine ⟨p1, ?_⟩
      have hn := (Option.some.inj ho).symm
      show _ = none
      simp only [hn, Option.bind_none]
    | some q =>
      obtain ⟨fvs, res⟩ := q
      obtain ⟨fvsP, resP, hq, hfvs, -⟩ := denoteOpen_some_inv_gr' ho
      simp only [hq, Option.bind_some]
      dsimp only at z1
      obtain ⟨o2, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨p2, ho2⟩ := targetPiDomsWith_spec fvs fvsP x.tyN xP.tyN s1 s2 o2 p1.ok
        ⟨hfvs, denote_ext_gr' htyN p1.ext⟩ k2
      have p12 := p1.trans p2
      cases o2 with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
        refine ⟨p12, ?_⟩
        have hn : ConLeche.targetPiDomsWith fvsP xP.tyN = none := ho2
        show _ = none
        simp only [hn, Option.bind_none]
      | some ws =>
        obtain ⟨wsP, hws, hwsd⟩ := ho2
        simp only [hws, Option.bind_some]
        dsimp only at z2
        obtain ⟨pvars, s3, k3, z3⟩ := AM.bind_ok z2
        obtain ⟨p3, hpv⟩ := GR.mapM_pstepP _
          (fun i => if i < gP.nP then gP.params.getD i default else gP.slotVar (i - gP.nP))
          (fun st b c => Store.decodeE st b = some c) (fun _ st => dClassGen st g = some gP)
          (fun hx h => denote_ext_gr' h hx) (fun hx h => dClassGen_ext hx _ _ h)
          (fun i s₀ s' b hok hg hrun => by
            have hpar' := (dClassGen_inv hg).2.1
            rw [hnP] at hrun
            by_cases hi : i < gP.nP
            · rw [ite_eq_left hi] at hrun ⊢
              exact exprGetD_spec g.params gP.params i s₀ s' b hok hpar' hrun
            · rw [ite_eq_right hi] at hrun ⊢
              exact ClassGen.slotVar_spec g gP _ s₀ s' b hok hg hrun)
          (List.range g.pre.length) s2 s3 pvars p2.ok
          (fun _ _ => dClassGen_ext p12.ext _ _ hg) k3
        have hpvE := ListRel.toEList_gr' hpv
        rw [hlen] at hpvE
        have p13 := p12.trans p3
        obtain ⟨o3, s4, k4, z4⟩ := AM.bind_ok z3
        obtain ⟨p4, ho3⟩ := classGenRule_callsGo_spec g gP recCls cvGs cvGsP rlvls rlvlsP x xP
          hnF hkinds _ fvs ws pvars fvsP wsP _ x.nF 0 s3 s4 o3 p3.ok
          ⟨dClassGen_ext p13.ext _ _ hg, denoteEList_ext_gr' (p2.ext.trans p3.ext) _ _ hfvs,
            denoteEList_ext_gr' p3.ext _ _ (denoteEList_of_REL_gr' hwsd), hpvE, dExt_denoteCV.list p13.ext _ _ hcv,
            denoteLs_ext_gr' hrl p13.ext⟩ k4
        rw [GR.filterMapM_eq, show List.range xP.nF = List.range' 0 xP.nF from
          List.range_eq_range']
        rw [hnF, hlen] at ho3
        cases o3 with
        | none =>
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z4
          refine ⟨p13.trans p4, ?_⟩
          have hn := ho3
          simp only [ROp] at hn
          show _ = none
          change (GR.filterMapOP (GR.callP gP recCls cvGsP rlvlsP xP fvsP wsP _ gP.pre.length)
            (List.range' 0 xP.nF)).bind _ = none
          rw [hn]; rfl
        | some ihs =>
          obtain ⟨ihsP, hihs, hihsd⟩ := ho3
          change PStep s₀ s' ∧ ROp RE ((GR.filterMapOP (GR.callP gP recCls cvGsP rlvlsP xP fvsP
            wsP _ gP.pre.length) (List.range' 0 xP.nF)).bind _) (IndCtx.store s') r
          rw [hihs]
          simp only [Option.bind_some]
          dsimp only at z4
          have p14 := p13.trans p4
          obtain ⟨sv, s5, k5, z5⟩ := AM.bind_ok z4
          obtain ⟨p5, hsv⟩ := ClassGen.slotVar_spec g gP sidx s4 s5 sv p4.ok
            (dClassGen_ext p14.ext _ _ hg) k5
          obtain ⟨body, s6, k6, z6⟩ := AM.bind_ok z5
          obtain ⟨p6, hbody⟩ := mkAppN_run_gr' _ _ p5.ok hsv
            (denoteEList_append_gr' (denoteEList_ext_gr' (p2.ext.trans (p3.ext.trans (p4.ext.trans
              p5.ext))) _ _ hfvs) (denoteEList_ext_gr' p5.ext _ _ (denoteEList_of_REL_gr' hihsd))) k6
          obtain ⟨fbs, s7, k7, z7⟩ := AM.bind_ok z6
          obtain ⟨p7, hfbs⟩ := mapM_E_pstep (F := gP.binder) (ClassGen.binder_run (g := g) (gP := gP)) fvs fvsP
            s6 s7 fbs p6.ok (denoteEList_ext_gr' (p2.ext.trans (p3.ext.trans (p4.ext.trans
              (p5.ext.trans p6.ext)))) _ _ hfvs) k7
          have p17 := (p14.trans p5).trans (p6.trans p7)
          obtain ⟨rr, s8, k8, z8⟩ := AM.bind_ok z7
          obtain ⟨p8, hrr⟩ := closeLams_spec _ _ 0 body _ s7 s8 rr p7.ok
            ⟨denoteEList_append_gr' (denoteEList_ext_gr' p17.ext _ _ hpre) hfbs,
              denote_ext_gr' hbody p7.ext⟩ k8
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z8
          exact ⟨p17.trans p8, _, rfl, hrr⟩

/-! ## The stage -/

theorem isMinor_count {st : Store} :
    ∀ {slots : List Ind.ClassSlot} {slotsP : List ConLeche.ClassSlot},
      slots.mapM (dSlot st) = some slotsP →
      (slots.filter Ind.ClassSlot.isMinor).length =
        (slotsP.filter ConLeche.ClassSlot.isMinor).length
  | [], _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | sl :: sls, _, h => by
    obtain ⟨slP, slsP, rfl, hd, hds⟩ := mapM_option_cons_inv h
    have ih := isMinor_count hds
    cases sl with
    | motive k =>
      simp only [dSlot, Option.map_eq_some_iff] at hd
      obtain ⟨_, _, rfl⟩ := hd
      simp only [List.filter_cons, Ind.ClassSlot.isMinor, ConLeche.ClassSlot.isMinor]
      exact ih
    | minor c C ihs =>
      simp only [dSlot, Option.map_eq_some_iff] at hd
      obtain ⟨_, _, rfl⟩ := hd
      simp only [List.filter_cons, Ind.ClassSlot.isMinor, ConLeche.ClassSlot.isMinor,
        ite_true, List.length_cons]
      rw [ih]

theorem classMinorSlot_spec (rd : Ind.ClassRead) (rdP : ConLeche.ClassRead) (c : Nat)
    (C : Handle) (CP : ConLeche.Name) :
    PSpec σ (fun st => dClassRead st rd = some rdP ∧ Store.decodeN st C = some CP)
      (Ind.classMinorSlot rd c C)
      (fun _ r => FOk (ConLeche.classMinorSlot (m := CheckM) rdP c CP) r) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hrd, hC⟩ := hpre
  simp only [dClassRead, Option.map_eq_some_iff] at hrd
  obtain ⟨slotsP, hsl, rfl⟩ := hrd
  have hlen : rd.slots.length = slotsP.length := (ConLeche.option_mapM_length hsl).symm
  simp only [Ind.classMinorSlot] at hrun
  simp only [ConLeche.classMinorSlot]
  generalize hT : List.filterMap _ (List.range rd.slots.length) = T at hrun
  generalize hU : List.filterMap _ (List.range (ConLeche.ClassRead.slots ⟨slotsP, rd.recCls⟩).length) = U
  have hTU : T = U := by
    rw [← hT, ← hU]
    show _ = List.filterMap _ (List.range slotsP.length)
    rw [hlen]
    congr 1
    funext j
    have hj := mapM_option_getElem? (st := (IndCtx.store s₀)) hsl j
    cases hs : rd.slots[j]? with
    | none =>
      rw [hs] at hj
      have : slotsP[j]? = none := hj
      simp only [this]
    | some sl =>
      rw [hs] at hj
      obtain ⟨slP, hslP, hd⟩ := hj
      show _ = (match slotsP[j]? with
        | some (.minor c' C' ihs) => if c' == c && C' == CP then some (j, ihs) else none
        | _ => none)
      rw [hslP]
      cases sl with
      | motive k =>
        simp only [dSlot, Option.map_eq_some_iff] at hd
        obtain ⟨_, _, rfl⟩ := hd
        rfl
      | minor c' C' ihs =>
        simp only [dSlot, Option.map_eq_some_iff] at hd
        obtain ⟨CP', hCP', rfl⟩ := hd
        dsimp only
        rw [beq_handle_eq_gr' hok.wf hCP' hC]
  subst hTU
  match T, hrun with
  | [], hrun => exact absurd hrun (fun hc => AM.fail_ok hc)
  | [h], hrun =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, FOk.pure _⟩
  | _ :: _ :: _, hrun => exact absurd hrun (fun hc => AM.fail_ok hc)

theorem classFieldsOf_spec (p : Ind.BlockShape) (pP : ConLeche.BlockShape)
    (ctor : ConLeche.Name) (ihs : List (Nat × Nat)) :
    ∀ (fs : List Handle) (fsP : List Expr) (i : Nat),
    PSpec σ (fun st => dShape st p = some pP ∧ denoteEList st fs = some fsP)
      (Ind.classFieldsOf p ihs i fs)
      (fun _ r => FOk (ConLeche.classFieldsOf (m := CheckM) pP ctor ihs i fsP) (r.map cfOf)) := by
  intro fs
  induction fs with
  | nil =>
    intro fsP i s₀ s' r hok hpre hrun
    obtain ⟨-, hfs⟩ := hpre
    simp only [denoteEList, Option.some.injEq] at hfs
    subst hfs
    simp only [Ind.classFieldsOf] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, by simp only [ConLeche.classFieldsOf]; exact FOk.pure _⟩
  | cons f fs ih =>
    intro fsP i s₀ s' r hok hpre hrun
    obtain ⟨hsh, hfs⟩ := hpre
    obtain ⟨fP, fsP', hf, hfs', rfl⟩ := denoteEList_cons_inv_gr' hfs
    simp only [Ind.classFieldsOf] at hrun
    obtain ⟨w, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, hw⟩ := fvarTypeD_run_gr' hok hf k1
    obtain ⟨occ, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, rfl⟩ := nestOcc_spec p.memberNames pP.memberNames 0 0 (Nat.zero_le _) w _ s1 s2 occ hok
      ⟨BlockShape.memberNames_spec hsh, hw⟩ k2
    simp only [ConLeche.classFieldsOf]
    generalize hH : ihs.filter (·.1 == i) = H at z2 ⊢
    generalize hO : Expr.nestOcc pP.memberNames 0 0 fP.fvarTypeD = O at z2 ⊢
    have hsh2 := dShape_ext p2.ext _ _ hsh
    have hfs2 := denoteEList_ext_gr' p2.ext _ _ hfs'
    cases O with
    | false =>
      cases H with
      | nil =>
        simp only [Bool.not_false, List.length_nil, beq_self_eq_true, Bool.and_self,
          ↓reduceIte] at z2
        obtain ⟨rest, s3, k3, z3⟩ := AM.bind_ok z2
        obtain ⟨p3, hrest⟩ := ih fsP' (i + 1) s2 s3 rest p2.ok ⟨hsh2, hfs2⟩ k3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
        refine ⟨p2.trans p3, ?_⟩
        exact FOk.bind (FOk.pure _) (FOk.bind hrest (FOk.pure _))
      | cons h t =>
        simp only [Bool.not_false, List.length_cons, Bool.true_and, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] at z2
        exact absurd z2 (fun hc => AM.fail_ok (by
          have : (Nat.succ t.length == 0) = false := by simp
          simp only [this, Bool.false_eq_true, ↓reduceIte] at hc; exact hc))
    | true =>
      match H, z2 with
      | [], z2 =>
        simp at z2; exact absurd z2 (fun hc => AM.fail_ok hc)
      | [(a, t)], z2 =>
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          List.length_singleton, beq_self_eq_true, Bool.and_self] at z2
        obtain ⟨q, s3, k3, z3⟩ := AM.bind_ok z2
        obtain ⟨p3, hq1, -⟩ := piBinders_spec coreWalkFuel w _ s2 s3 q p2.ok
          (denote_ext_gr' hw p2.ext) k3
        obtain ⟨bs, leaf⟩ := q
        dsimp only at z3
        obtain ⟨rest, s4, k4, z4⟩ := AM.bind_ok z3
        obtain ⟨p4, hrest⟩ := ih fsP' (i + 1) s3 s4 rest p3.ok
          ⟨dShape_ext p3.ext _ _ hsh2, denoteEList_ext_gr' p3.ext _ _ hfs2⟩ k4
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z4
        refine ⟨p2.trans (p3.trans p4), ?_⟩
        have hbl : bs.length = fP.fvarTypeD.piBinders.1.length := denoteEList_length_gr' hq1
        simp only [List.map_cons, cfOf, List.getD_cons_zero, hbl]
        exact FOk.bind (FOk.pure _) (FOk.bind hrest (FOk.pure _))
      | _ :: _ :: _, z2 =>
        simp at z2; exact absurd z2 (fun hc => AM.fail_ok hc)

theorem classLeafAt_spec (m : Ind.TargetMajor) (mP : ConLeche.TargetMajor) (leaf : Handle)
    (leafP : Expr) :
    PSpec σ (fun st => dMajor st m = some mP ∧ Store.decodeE st leaf = some leafP)
      (Ind.classLeafAt m leaf) (RV (ConLeche.classLeafAt mP leafP)) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hm, hleaf⟩ := hpre
  have hind := (dMajor_inv hm).1
  simp only [Ind.classLeafAt] at hrun
  obtain ⟨hd, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hhd⟩ := getAppFn_run_gr' hok hleaf k1
  simp only [ConLeche.classLeafAt]
  obtain ⟨t, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_gr' k2
  by_cases ct : (tagN_gr' v == ETag.const) = true
  · rw [if_pos ct] at z2
    have hvc : ∃ n us, v = .const n us := by
      cases v <;> simp [tagN_gr'] at ct ⊢
    obtain ⟨n, us, rfl⟩ := hvc
    obtain ⟨o, s3, k3, z3⟩ := AM.bind_ok z2
    unfold viewConst at k3
    rw [getStore_bind_gr', hv] at k3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok k3
    dsimp only at z3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
    rw [decodeE_of_view hok.wf hv] at hhd
    dsimp only at hhd
    obtain ⟨IP, usP, hI, -, hga⟩ := opt2_eq_some.mp hhd
    refine ⟨PStep.refl hok, ?_⟩
    show _ = (match leafP.getAppFn with
      | .const I _ => I == mP.ind
      | _ => false)
    rw [← hga]
    exact beq_handle_eq_gr' hok.wf hI hind
  · rw [if_neg ct] at z2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨PStep.refl hok, ?_⟩
    show _ = (match leafP.getAppFn with
      | .const I _ => I == mP.ind
      | _ => false)
    cases hga : leafP.getAppFn with
    | const I us =>
      rw [hga] at hhd
      obtain ⟨nh, ush, hv', -⟩ := decodeE_const_inv hhd
      rw [hv] at hv'
      cases hv'
      exact absurd (by simp [tagN_gr']) ct
    | _ => rfl

theorem ROp_REL_getD {st : Store} {x : Option (List Expr)} {o : Option (List Handle)}
    (h : ROp REL x st o) : denoteEList st (o.getD []) = some (x.getD []) := by
  cases o with
  | none =>
    have hx : x = none := h
    rw [hx]; rfl
  | some l =>
    obtain ⟨v, hv, hl⟩ := h
    rw [hv]; exact denoteEList_of_REL_gr' hl

/-- A major whose parts are scoped by its own variables, and these were made below the door. -/
def MajOK (M : ConLeche.TargetMajor) : Prop := Cached.TargetMajScoped M ∧ M.pfvs.length ≤ 2 ^ 29

theorem MajOK.getD {l : List ConLeche.TargetMajor} (h : ∀ M ∈ l, MajOK M) (i : Nat) : MajOK (l.getD i default) := by
  refine ⟨Cached.TargetMajScoped.getD (fun M hM => (h M hM).1) i, ?_⟩
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i]? with
  | none => exact Nat.zero_le _
  | some M => exact (h M (List.mem_of_getElem? hx)).2

theorem classNodesAgree_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape) (formerTys : List Handle)
    (formerTysP : List Expr) (mc : Ind.TargetMajor) (McP : ConLeche.TargetMajor)
    (tele : List Handle) (teleP : List Expr) (leaf : Handle)
    (leafP : Expr) (fvs : List Handle) (fvsP : List Expr) (i : Nat) (ctor : ConLeche.Name)
    (hformer : ∀ t ∈ formerTysP, Expr.WScoped 0 t) (hMc : MajOK McP) :
    ∀ (es : List Ind.NestCtorNf) (esP : List ConLeche.NestCtorNf),
    CSpecF σ Pf env fe
      (fun st => dShape st p = some pP ∧ denoteEList st formerTys = some formerTysP ∧
        dMajor st mc = some McP ∧ denoteEList st tele = some teleP ∧
        Store.decodeE st leaf = some leafP ∧ denoteEList st fvs = some fvsP ∧
        es.mapM (dCtorNf st) = some esP)
      (Ind.classNodesAgree .verified fe p formerTys mc tele leaf fvs i es) (fun _ _ _ => True)
      (ConLeche.classNodesAgree (pureOps .verified) env pP formerTysP McP teleP leafP fvsP i ctor
        esP) := by
  intro es
  induction es with
  | nil =>
    intro esP s₀ s' r hok hpre hrun
    obtain ⟨-, -, -, -, -, -, hes⟩ := hpre
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hes
    subst hes
    simp only [Ind.classNodesAgree] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, (), trivial, by simp only [ConLeche.classNodesAgree]; exact FOk.pure _⟩
  | cons e es ih =>
    intro esP s₀ s' r hok hpre hrun
    obtain ⟨hsh, hft, hmc, htele, hleaf, hfvs, hes⟩ := hpre
    obtain ⟨eP, esP', rfl, he, hes'⟩ := mapM_option_cons_inv hes
    have hety := (RC.dCtorNf_inv he).2.2.2
    simp only [Ind.classNodesAgree] at hrun
    simp only [ConLeche.classNodesAgree]
    obtain ⟨o, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, ho⟩ := targetPiDomsWith_spec fvs fvsP e.ty eP.ty s₀ s1 o hok.state
      ⟨hfvs, hety⟩ k1
    have c1 := p1.toCore hok
    have hdoms := ROp_REL_getD ho
    obtain ⟨hj1, hj2⟩ := denoteEList_getElem2_gr' hdoms i
    generalize hD : (o.getD [])[i]? = D at z1
    cases D with
    | none =>
      exact absurd z1 (fun hc => AM.fail_ok hc)
    | some f =>
      obtain ⟨fP, hfP, hfd⟩ := hj2 f hD
      rw [hfP]
      obtain ⟨b, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨c2, v, rfl, hK⟩ := targetK53_spec fe henv p pP formerTys formerTysP mc McP tele
        teleP leaf f leafP fP hformer hMc.1 hMc.2 s1 s2 b c1.ok
        ⟨dShape_ext c1.ext _ _ hsh, denoteEList_ext_gr' c1.ext _ _ hft, dMajor_ext c1.ext _ _ hmc,
          denoteEList_ext_gr' c1.ext _ _ htele, denote_ext_gr' hleaf c1.ext, hfd⟩ k2
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at z2
        exact absurd z2 (fun hc => AM.fail_ok hc)
      | true =>
        simp only [↓reduceIte] at z2
        have c12 := c1.trans c2
        obtain ⟨c3, ⟨⟩, -, hR⟩ := ih esP' s2 s' r c2.ok
          ⟨dShape_ext c12.ext _ _ hsh, denoteEList_ext_gr' c12.ext _ _ hft,
            dMajor_ext c12.ext _ _ hmc, denoteEList_ext_gr' c12.ext _ _ htele,
            denote_ext_gr' hleaf c12.ext, denoteEList_ext_gr' c12.ext _ _ hfvs,
            dCtorNf_ext.list c12.ext _ _ hes'⟩ z2
        refine ⟨c12.trans c3, (), trivial, ?_⟩
        exact FOk.bind hK (by simp only [↓reduceIte]; exact FOk.seq (FOk.pure ()) hR)

theorem classFieldsAgree_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape) (formerTys : List Handle)
    (formerTysP : List Expr) (ms : List Ind.TargetMajor) (MsP : List ConLeche.TargetMajor)
    (fvs : List Handle) (fvsP : List Expr) (es : List Ind.NestCtorNf)
    (esP : List ConLeche.NestCtorNf) (ctor : ConLeche.Name)
    (hformer : ∀ t ∈ formerTysP, Expr.WScoped 0 t)
    (hMs : ∀ M ∈ MsP, MajOK M) :
    ∀ (ks : List Ind.ClassField) (i : Nat),
    CSpecF σ Pf env fe
      (fun st => dShape st p = some pP ∧ denoteEList st formerTys = some formerTysP ∧
        ms.mapM (dMajor st) = some MsP ∧ denoteEList st fvs = some fvsP ∧
        es.mapM (dCtorNf st) = some esP)
      (Ind.classFieldsAgree .verified fe p formerTys ms fvs es i ks) (fun _ _ _ => True)
      (ConLeche.classFieldsAgree (pureOps .verified) env pP formerTysP MsP fvsP ctor esP i
        (ks.map cfOf)) := by
  intro ks
  induction ks with
  | nil =>
    intro i s₀ s' r hok _ hrun
    simp only [Ind.classFieldsAgree] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, (), trivial, by
      simp only [List.map_nil, ConLeche.classFieldsAgree]; exact FOk.pure _⟩
  | cons kd ks ih =>
    intro i s₀ s' r hok hpre hrun
    obtain ⟨hsh, hft, hms, hfvs, hes⟩ := hpre
    cases kd with
    | ordinary =>
      simp only [Ind.classFieldsAgree] at hrun
      obtain ⟨c1, u, hu, hF⟩ := ih (i + 1) s₀ s' r hok ⟨hsh, hft, hms, hfvs, hes⟩ hrun
      exact ⟨c1, u, hu, by simpa only [List.map_cons, cfOf, ConLeche.classFieldsAgree] using hF⟩
    | recursive t tele =>
      simp only [Ind.classFieldsAgree] at hrun
      simp only [List.map_cons, cfOf, ConLeche.classFieldsAgree]
      obtain ⟨fv, s1, k1, z1⟩ := AM.bind_ok hrun
      obtain ⟨p1, hfv⟩ := exprGetD_spec fvs fvsP i s₀ s1 fv hok.state hfvs k1
      obtain ⟨fty, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨rfl, hfty⟩ := fvarTypeD_run_gr' p1.ok hfv k2
      obtain ⟨q, s3, k3, z3⟩ := AM.bind_ok z2
      cases q with
      | none => exact absurd z3 (fun hc => AM.fail_ok hc)
      | some q =>
        obtain ⟨teleB, leaf⟩ := q
        obtain ⟨rfl, teleP, leafP, hsp, hteleB, hleaf⟩ := stripPis_some_gr' p1.ok hfty k3
        rw [hsp]
        dsimp only at z3
        obtain ⟨mt, s4, k4, z4⟩ := AM.bind_ok z3
        obtain ⟨p4, hmt⟩ := targetMajorAt_spec ms MsP t _ s4 mt p1.ok
          (dMajor_ext.list p1.ext _ _ hms) k4
        obtain ⟨b, s5, k5, z5⟩ := AM.bind_ok z4
        obtain ⟨p5, rfl⟩ := classLeafAt_spec mt _ leaf leafP s4 s5 b p4.ok
          ⟨hmt, denote_ext_gr' hleaf p4.ext⟩ k5
        have c15 := (p1.trans (p4.trans p5)).toCore hok
        by_cases hb : ConLeche.classLeafAt (MsP.getD t default) leafP = true
        · rw [ite_eq_left hb] at z5
          obtain ⟨u1, s6, k6, z6⟩ := AM.bind_ok z5
          have p45 := p4.trans p5
          obtain ⟨c6, ⟨⟩, -, hN⟩ := classNodesAgree_spec fe henv p pP formerTys formerTysP mt
            (MsP.getD t default) teleB teleP leaf leafP fvs fvsP i ctor hformer
            (MajOK.getD hMs t) es esP s5 s6 u1 c15.ok
            ⟨dShape_ext c15.ext _ _ hsh, denoteEList_ext_gr' c15.ext _ _ hft,
              dMajor_ext p5.ext _ _ hmt, denoteEList_ext_gr' p45.ext _ _ hteleB,
              denote_ext_gr' hleaf p45.ext, denoteEList_ext_gr' c15.ext _ _ hfvs,
              dCtorNf_ext.list c15.ext _ _ hes⟩ k6
          have c16 := c15.trans c6
          obtain ⟨c7, ⟨⟩, -, hR⟩ := ih (i + 1) s6 s' r c6.ok
            ⟨dShape_ext c16.ext _ _ hsh, denoteEList_ext_gr' c16.ext _ _ hft,
              dMajor_ext.list c16.ext _ _ hms, denoteEList_ext_gr' c16.ext _ _ hfvs,
              dCtorNf_ext.list c16.ext _ _ hes⟩ z6
          refine ⟨c16.trans c7, (), trivial, FOk.bind FOk.unwrapOr ?_⟩
          simp only [hb, ↓reduceIte]
          exact FOk.seq hN hR
        · rw [ite_eq_right hb] at z5
          exact absurd z5 (fun hc => AM.fail_ok hc)

theorem filter_nfs {st : Store} (hwf : Store.WF st) {C : Handle} {CP : ConLeche.Name}
    (hC : Store.decodeN st C = some CP) :
    ∀ (es : List Ind.NestCtorNf) (esP : List ConLeche.NestCtorNf),
      es.mapM (dCtorNf st) = some esP →
      (es.filter (·.ctor == C)).mapM (dCtorNf st) = some (esP.filter (·.ctor == CP))
  | [], esP, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | e :: es, esP, h => by
    obtain ⟨eP, esP', rfl, he, hes⟩ := mapM_option_cons_inv h
    have ih := filter_nfs hwf hC es esP' hes
    have hb := beq_handle_eq_gr' hwf (RC.dCtorNf_inv he).1 hC
    simp only [List.filter_cons, hb]
    split
    · simp only [List.mapM_cons, he, ih, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    · exact ih

theorem classCtorOf_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape) (formerTys : List Handle)
    (formerTysP : List Expr) (rd : Ind.ClassRead) (rdP : ConLeche.ClassRead)
    (ms : List Ind.TargetMajor) (MsP : List ConLeche.TargetMajor) (c : Nat)
    (cA : CValH × Nat) (cAP : ConstantVal × Nat)
    (hformer : ∀ t ∈ formerTysP, Expr.WScoped 0 t)
    (hMs : ∀ M ∈ MsP, MajOK M) :
    CSpecF σ Pf env fe
      (fun st => dShape st p = some pP ∧ denoteEList st formerTys = some formerTysP ∧
        dClassRead st rd = some rdP ∧ ms.mapM (dMajor st) = some MsP ∧ dCtor st cA = some cAP)
      (Ind.classCtorOf .verified fe p formerTys rd ms c cA) (fun st r v => dClassCtor st r = some v)
      (ConLeche.classCtorOf (pureOps .verified) env pP formerTysP rdP MsP c cAP) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hsh, hft, hrd, hms, hcA⟩ := hpre
  simp only [dCtor, Option.map_eq_some_iff] at hcA
  obtain ⟨cvP, hcv, rfl⟩ := hcA
  have hname := denoteCV_name_gr' hcv
  obtain ⟨-, -, hnP, -, -, -, -⟩ := dShape_inv hsh
  have hk' := BlockShape.k_spec hsh
  simp only [Ind.classCtorOf] at hrun
  simp only [ConLeche.classCtorOf]
  obtain ⟨m, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hm⟩ := targetMajorAt_spec ms MsP c s₀ s1 m hok.state hms k1
  obtain ⟨-, -, hmds, -, -, -, -, hnfs, -⟩ := dMajor_inv hm
  have hE := filter_nfs p1.ok.wf (denoteN_ext_gr' hname p1.ext) _ _ hnfs
  generalize hEs : m.nfs.filter (·.ctor == cA.1.name) = Es at z1 hE
  generalize hEP : (MsP.getD c default).nfs.filter (·.ctor == cvP.name) = EsP at hE ⊢
  cases Es with
  | nil => exact absurd z1 (fun hc => AM.fail_ok hc)
  | cons e0 Es' =>
    obtain ⟨e0P, EsP', rfl, he0, hEs'⟩ := mapM_option_cons_inv hE
    have he0ty := (RC.dCtorNf_inv he0).2.2.2
    dsimp only at z1
    obtain ⟨sl, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hsl⟩ := classMinorSlot_spec rd rdP c cA.1.name cvP.name s1 s2 sl p1.ok
      ⟨dClassRead_ext p1.ext _ _ hrd, denoteN_ext_gr' hname p1.ext⟩ k2
    obtain ⟨slot, ihs⟩ := sl
    dsimp only at z2
    obtain ⟨o, s3, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨p3, ho⟩ := openPisAtFvarsF_run_gr' p2.ok (denote_ext_gr' he0ty p2.ext) k3
    rw [hnP, hk'] at ho
    cases o with
    | none => exact absurd z3 (fun hc => AM.fail_ok hc)
    | some q =>
      obtain ⟨fvs, body⟩ := q
      obtain ⟨fvsP, bodyP, hq, hfvs, -⟩ := denoteOpen_some_inv_gr' ho
      dsimp only at z3
      have p13 := p1.trans (p2.trans p3)
      obtain ⟨kinds, s4, k4, z4⟩ := AM.bind_ok z3
      obtain ⟨p4, hkinds⟩ := classFieldsOf_spec p pP cvP.name ihs fvs fvsP 0 s3 s4 kinds p3.ok
        ⟨dShape_ext p13.ext _ _ hsh, hfvs⟩ k4
      have p14 := p13.trans p4
      have c14 := p14.toCore hok
      obtain ⟨u, s5, k5, z5⟩ := AM.bind_ok z4
      obtain ⟨c5, ⟨⟩, -, hagree⟩ := classFieldsAgree_spec fe henv p pP formerTys formerTysP ms
        MsP fvs fvsP (e0 :: Es') (e0P :: EsP') cvP.name hformer hMs kinds 0 s4 s5 u c14.ok
        ⟨dShape_ext c14.ext _ _ hsh, denoteEList_ext_gr' c14.ext _ _ hft,
          dMajor_ext.list c14.ext _ _ hms, denoteEList_ext_gr' p4.ext _ _ hfvs,
          dCtorNf_ext.list (p2.trans (p3.trans p4)).ext _ _ hE⟩ k5
      have c15 := c14.trans c5
      obtain ⟨t0, s6, k6, z6⟩ := AM.bind_ok z5
      obtain ⟨c6, ht0⟩ := targetCtorAt_spec fe m _ cA.1 cvP s5 s6 t0 c5.ok
        ⟨dMajor_ext (p2.ext.trans (p3.ext.trans (p4.ext.trans c5.ext))) _ _ hm,
          dExt_denoteCV c15.ext _ _ hcv⟩ k6
      have c16 := c15.trans c6
      obtain ⟨o2, s7, k7, z7⟩ := AM.bind_ok z6
      obtain ⟨p7, ho2⟩ := instPisWith_spec m.ds _ t0 _ s6 s7 o2 c6.ok.state
        ⟨denoteEList_ext_gr' (p2.ext.trans (p3.ext.trans (p4.ext.trans (c5.ext.trans c6.ext))))
          _ _ hmds, ht0⟩ k7
      have c17 := c16.trans (p7.toCore c6.ok)
      cases o2 with
      | none => exact absurd z7 (fun hc => AM.fail_ok hc)
      | some tyD =>
        obtain ⟨tyDP, htyD, htyDd⟩ := ho2
        dsimp only at z7
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z7
        refine ⟨c17, ⟨cvP, cA.2, kinds.map cfOf, tyDP, e0P.ty⟩, ?_, ?_⟩
        · simp only [dClassCtor, dExt_denoteCV c17.ext _ _ hcv, htyDd,
            denote_ext_gr' he0ty (p2.ext.trans (p3.ext.trans (p4.ext.trans (c5.ext.trans
              (c6.ext.trans p7.ext))))), Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        · refine FOk.bind FOk.unwrapOr (FOk.bind hsl ?_)
          dsimp only
          rw [hq]
          refine FOk.bind FOk.unwrapOr (FOk.bind hkinds (FOk.seq hagree ?_))
          rw [htyD]
          exact FOk.bind FOk.unwrapOr (FOk.pure _)

theorem classCtorsOf_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape) (formerTys : List Handle)
    (formerTysP : List Expr) (rd : Ind.ClassRead) (rdP : ConLeche.ClassRead)
    (ms : List Ind.TargetMajor) (MsP : List ConLeche.TargetMajor) (c : Nat)
    (hformer : ∀ t ∈ formerTysP, Expr.WScoped 0 t)
    (hMs : ∀ M ∈ MsP, MajOK M) :
    ∀ (cs : List (CValH × Nat)) (csP : List (ConstantVal × Nat)),
    CSpecF σ Pf env fe
      (fun st => dShape st p = some pP ∧ denoteEList st formerTys = some formerTysP ∧
        dClassRead st rd = some rdP ∧ ms.mapM (dMajor st) = some MsP ∧ dCtors st cs = some csP)
      (Ind.classCtorsOf .verified fe p formerTys rd ms c cs)
      (fun st r v => r.mapM (dClassCtor st) = some v)
      (ConLeche.classCtorsOf (pureOps .verified) env pP formerTysP rdP MsP c csP) := by
  intro cs
  induction cs with
  | nil =>
    intro csP s₀ s' r hok hpre hrun
    obtain ⟨-, -, -, -, hcs⟩ := hpre
    simp only [dCtors, List.mapM_nil, Option.pure_def, Option.some.injEq] at hcs
    subst hcs
    simp only [Ind.classCtorsOf] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, [], rfl, by simp only [ConLeche.classCtorsOf]; exact FOk.pure _⟩
  | cons cA cs ih =>
    intro csP s₀ s' r hok hpre hrun
    obtain ⟨hsh, hft, hrd, hms, hcs⟩ := hpre
    obtain ⟨cAP, csP', rfl, hcA, hcs'⟩ := mapM_option_cons_inv hcs
    simp only [Ind.classCtorsOf] at hrun
    obtain ⟨x, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨c1, xP, hx, hF1⟩ := classCtorOf_spec fe henv p pP formerTys formerTysP rd rdP ms
      MsP c cA cAP hformer hMs s₀ s1 x hok ⟨hsh, hft, hrd, hms, hcA⟩ k1
    obtain ⟨xs, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨c2, xsP, hxs, hF2⟩ := ih csP' s1 s2 xs c1.ok
      ⟨dShape_ext c1.ext _ _ hsh, denoteEList_ext_gr' c1.ext _ _ hft, dClassRead_ext c1.ext _ _ hrd,
        dMajor_ext.list c1.ext _ _ hms, dCtors_ext c1.ext _ _ hcs'⟩ k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨c1.trans c2, xP :: xsP, ?_, ?_⟩
    · simp only [List.mapM_cons, dClassCtor_ext c2.ext _ _ hx, hxs, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
    · simp only [ConLeche.classCtorsOf]
      exact FOk.bind hF1 (FOk.bind hF2 (FOk.pure _))

theorem classesCtors_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape) (formerTys : List Handle)
    (formerTysP : List Expr) (rd : Ind.ClassRead) (rdP : ConLeche.ClassRead)
    (ms : List Ind.TargetMajor) (MsP : List ConLeche.TargetMajor)
    (hformer : ∀ t ∈ formerTysP, Expr.WScoped 0 t)
    (hMs : ∀ M ∈ MsP, MajOK M) :
    ∀ (l : List Ind.TargetMajor) (lP : List ConLeche.TargetMajor) (c : Nat),
    CSpecF σ Pf env fe
      (fun st => dShape st p = some pP ∧ denoteEList st formerTys = some formerTysP ∧
        dClassRead st rd = some rdP ∧ ms.mapM (dMajor st) = some MsP ∧
        l.mapM (dMajor st) = some lP)
      (Ind.classesCtors .verified fe p formerTys rd ms c l)
      (fun st r v => r.mapM (fun xs => xs.mapM (dClassCtor st)) = some v)
      (ConLeche.classesCtors (pureOps .verified) env pP formerTysP rdP MsP c lP) := by
  intro l
  induction l with
  | nil =>
    intro lP c s₀ s' r hok hpre hrun
    obtain ⟨-, -, -, -, hl⟩ := hpre
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hl
    subst hl
    simp only [Ind.classesCtors] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, [], rfl, by simp only [ConLeche.classesCtors]; exact FOk.pure _⟩
  | cons m l ih =>
    intro lP c s₀ s' r hok hpre hrun
    obtain ⟨hsh, hft, hrd, hms, hl⟩ := hpre
    obtain ⟨mP, lP', rfl, hm, hl'⟩ := mapM_option_cons_inv hl
    have hmc := (dMajor_inv hm).2.2.2.2.2.1
    simp only [Ind.classesCtors] at hrun
    obtain ⟨xs, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨c1, xsP, hxs, hF1⟩ := classCtorsOf_spec fe henv p pP formerTys formerTysP rd rdP ms
      MsP c hformer hMs m.ctors mP.ctors s₀ s1 xs hok ⟨hsh, hft, hrd, hms, hmc⟩ k1
    obtain ⟨xss, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨c2, xssP, hxss, hF2⟩ := ih lP' (c + 1) s1 s2 xss c1.ok
      ⟨dShape_ext c1.ext _ _ hsh, denoteEList_ext_gr' c1.ext _ _ hft, dClassRead_ext c1.ext _ _ hrd,
        dMajor_ext.list c1.ext _ _ hms, dMajor_ext.list c1.ext _ _ hl'⟩ k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨c1.trans c2, xsP :: xssP, ?_, ?_⟩
    · simp only [List.mapM_cons, dClassCtor_ext.list c2.ext _ _ hxs, hxss, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
    · simp only [ConLeche.classesCtors]
      exact FOk.bind hF1 (FOk.bind hF2 (FOk.pure _))

theorem classMajorOf_shape {fe : FEnv} {p : ConLeche.BlockShape}
    {pfvs : List Expr} {mty : Expr}
    {M : ConLeche.TargetMajor}
    (h : FOk (ConLeche.targetMajorOf (pureOps .verified) fe p pfvs pfvs mty) M) :
    M.pfvs = pfvs ∧ (∀ t, M.member = some t → M.ds = pfvs.take p.nP) ∧
      (M.member = none → M.ds.length = M.nPc ∧
        ∀ x ∈ M.ds, x ∈ mty.getAppArgs ∧ x.bvarB = 0 ∧ x.fvarB ≤ p.nP) := by
  have hF := h
  obtain ⟨⟨R⟩, hpf⟩ := targetMajorOf_run hF
  refine ⟨hpf, ?_, ?_⟩
  · intro t ht
    cases R with
    | member => rfl
    | outside => exact nomatch ht
  · intro hn
    obtain ⟨-, -, -, -, -, hds, hl, hsc, -⟩ := R.outside_facts hn
    refine ⟨hl, fun x hx => ⟨?_, hsc x hx⟩⟩
    rw [hds] at hx
    exact List.mem_of_mem_take hx

theorem classMajors_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape)
    (pfvs : List Handle) (pfvsP : List Expr) (hpl : pfvsP.length = pP.nP)
    (hp : ∀ x ∈ pfvsP, Expr.WScoped pP.nP x) (h29 : pP.nP ≤ 2 ^ 29) :
    ∀ (keys : List Ind.ClassKey) (keysP : List ConLeche.ClassKey),
    (∀ key ∈ keysP, ∀ x ∈ key.ds, ∃ D, Expr.WScoped D x) →
    CSpecF σ Pf env fe
      (fun st => dShape st p = some pP ∧
        denoteEList st pfvs = some pfvsP ∧ keys.mapM (dClassKey st) = some keysP)
      (Ind.classMajors .verified fe p pfvs keys)
      (fun st r v => r.mapM (dMajor st) = some v ∧ ∀ M ∈ v, Cached.ClassMajScoped pP.nP M)
      (ConLeche.classMajors (pureOps .verified) (mkFEnv env) pP pfvsP keysP) := by
  intro keys
  induction keys with
  | nil =>
    intro keysP _ s₀ s' r hok hpre hrun
    obtain ⟨-, -, hks⟩ := hpre
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hks
    subst hks
    simp only [Ind.classMajors] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, [], ⟨rfl, (fun _ h => nomatch h)⟩, by
      simp only [ConLeche.classMajors]; exact FOk.pure _⟩
  | cons key keys ih =>
    intro keysP hsc s₀ s' r hok hpre hrun
    obtain ⟨hsh, hpf, hks⟩ := hpre
    obtain ⟨keyP, keysP', rfl, hkey, hks'⟩ := mapM_option_cons_inv hks
    simp only [dClassKey, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hkey
    obtain ⟨ind, hind, lvls, hlvls, ds, hds, rfl⟩ := hkey
    obtain ⟨-, -, hnP, -, -, -, -⟩ := dShape_inv hsh
    simp only [Ind.classMajors] at hrun
    obtain ⟨hd, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hhd⟩ := internConstE_run_gr' hok.state hind hlvls k1
    obtain ⟨mty, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hmty⟩ := mkAppN_run_gr' _ _ p1.ok hhd (denoteEList_ext_gr' p1.ext _ _ hds) k2
    have c12 := (p1.trans p2).toCore hok
    obtain ⟨m, s3, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨c3, MP, hm, hF1⟩ := targetMajorOf_spec fe henv p pP pfvs pfvs pfvsP pfvsP
      mty _ h29 s2 s3 m c12.ok
      ⟨dShape_ext c12.ext _ _ hsh,
        denoteEList_ext_gr' c12.ext _ _ hpf, denoteEList_ext_gr' c12.ext _ _ hpf, hmty⟩ k3
    obtain ⟨hMpf, hMmem, hMout⟩ := classMajorOf_shape hF1
    have hdsN : ConLeche.ClassOutParams pP.nP MP :=
      fun hn => ⟨(hMout hn).1, fun x hx => ((hMout hn).2 x hx).2⟩
    have hdsW : ∀ x ∈ MP.ds, Expr.WScoped pP.nP x := by
      intro x hx
      cases hmm : MP.member with
      | some t =>
        rw [hMmem t hmm] at hx
        exact hp x (List.mem_of_mem_take hx)
      | none =>
        obtain ⟨hxa, -, hfb⟩ := (hMout hmm).2 x hx
        rw [ConLeche.Expr.getAppArgs_mkAppN] at hxa
        simp only [ConLeche.Expr.getAppArgs, List.nil_append] at hxa
        obtain ⟨D, hD⟩ := hsc _ List.mem_cons_self x hxa
        exact ConLeche.WScoped.of_fvarsBelow hD (ConLeche.Expr.fvarB_le hfb)
    obtain ⟨u, s4, k4, z4⟩ := AM.bind_ok z3
    rw [hnP] at k4
    obtain ⟨c4, ⟨⟩, -, hF2⟩ := targetMajorPins_spec fe henv pP.nP m MP
      (fun _ => hdsW) s3 s4 u c3.ok hm k4
    have c14 := (c12.trans c3).trans c4
    obtain ⟨ms, s5, k5, z5⟩ := AM.bind_ok z4
    obtain ⟨c5, MsP, ⟨hms, hMsc⟩, hF3⟩ := ih keysP' (fun k hk' => hsc k (List.mem_cons_of_mem _ hk'))
      s4 s5 ms c4.ok ⟨dShape_ext c14.ext _ _ hsh,
        denoteEList_ext_gr' c14.ext _ _ hpf, dClassKey_ext.list c14.ext _ _ hks'⟩ k5
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z5
    refine ⟨c14.trans c5, MP :: MsP, ⟨?_, ?_⟩, ?_⟩
    · simp only [List.mapM_cons, dMajor_ext (c4.ext.trans c5.ext) _ _ hm, hms,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    · intro N hN
      rcases List.mem_cons.mp hN with rfl | hN
      · refine ⟨⟨?_, ?_⟩, hdsN, by rw [hMpf, hpl]⟩
        · rw [hMpf, hpl]; exact hp
        · rw [hMpf, hpl]; exact hdsW
      · exact hMsc N hN
    · simp only [ConLeche.classMajors]
      exact FOk.bind hF1 (FOk.seq hF2 (FOk.bind hF3 (FOk.pure _)))

namespace GR

theorem mapMLoop_cspecF {env : Env} {fe : EnvV} {α αP β βP : Type}
    (d : Store → α → Option αP) (hd : DExt d) (dR : Store → β → Option βP) (hdR : DExt dR)
    (Q : Store → Prop) (hQ : ∀ {st st' : Store}, Store.Ext st st' → Q st → Q st')
    (f : α → AM σ β) (g : αP → CheckM βP)
    (hf : ∀ a aP, CSpecF σ Pf env fe (fun st => Q st ∧ d st a = some aP) (f a)
      (fun st r v => dR st r = some v) (g aP)) :
    ∀ (l : List α) (lP : List αP) (acc : List β) (accP : List βP),
    CSpecF σ Pf env fe (fun st => Q st ∧ l.mapM (d st) = some lP ∧ acc.mapM (dR st) = some accP)
      (List.mapM.loop f l acc) (fun st r v => r.mapM (dR st) = some v)
      (List.mapM.loop g lP accP) := by
  intro l
  induction l with
  | nil =>
    intro lP acc accP s₀ s' r hok hpre hrun
    obtain ⟨-, hl, hacc⟩ := hpre
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hl
    subst hl
    simp only [List.mapM.loop] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, accP.reverse, mapM_option_reverse hacc, FOk.pure _⟩
  | cons a l ih =>
    intro lP acc accP s₀ s' r hok hpre hrun
    obtain ⟨hq, hl, hacc⟩ := hpre
    obtain ⟨aP, lP', rfl, ha, hl'⟩ := mapM_option_cons_inv hl
    simp only [List.mapM.loop] at hrun
    obtain ⟨b, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨c1, bP, hb, hF⟩ := hf a aP s₀ s1 b hok ⟨hq, ha⟩ k1
    obtain ⟨c2, v, hv, hG⟩ := ih lP' (b :: acc) (bP :: accP) s1 s' r c1.ok
      ⟨hQ c1.ext hq, hd.list c1.ext _ _ hl', by
        simp only [List.mapM_cons, hb, hdR.list c1.ext _ _ hacc, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def]⟩ z1
    exact ⟨c1.trans c2, v, hv, by simp only [List.mapM.loop]; exact FOk.bind hF hG⟩

theorem mapM_cspecF {env : Env} {fe : EnvV} {α αP β βP : Type}
    (d : Store → α → Option αP) (hd : DExt d) (dR : Store → β → Option βP) (hdR : DExt dR)
    (Q : Store → Prop) (hQ : ∀ {st st' : Store}, Store.Ext st st' → Q st → Q st')
    (f : α → AM σ β) (g : αP → CheckM βP)
    (hf : ∀ a aP, CSpecF σ Pf env fe (fun st => Q st ∧ d st a = some aP) (f a)
      (fun st r v => dR st r = some v) (g aP)) (l : List α) (lP : List αP) :
    CSpecF σ Pf env fe (fun st => Q st ∧ l.mapM (d st) = some lP)
      (l.mapM f) (fun st r v => r.mapM (dR st) = some v) (lP.mapM g) := by
  intro s₀ s' r hok hpre hrun
  exact mapMLoop_cspecF d hd dR hdR Q hQ f g hf l lP [] [] s₀ s' r hok
    ⟨hpre.1, hpre.2, rfl⟩ hrun

end GR

theorem classesNfs_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape) (formerTys : List Handle)
    (formerTysP : List Expr) (tbl : List Ind.NestCtorNf) (tblP : List ConLeche.NestCtorNf)
    (hformer : ∀ t ∈ formerTysP, Expr.WScoped 0 t) :
    ∀ (ms : List Ind.TargetMajor) (MsP : List ConLeche.TargetMajor),
    (∀ M ∈ MsP, MajOK M) →
    CSpecF σ Pf env fe
      (fun st => dShape st p = some pP ∧ denoteEList st formerTys = some formerTysP ∧
        tbl.mapM (dCtorNf st) = some tblP ∧ ms.mapM (dMajor st) = some MsP)
      (Ind.classesNfs .verified fe p formerTys tbl ms)
      (fun st r v => r.mapM (dMajor st) = some v ∧ ∀ M ∈ v, MajOK M)
      (ConLeche.classesNfs (pureOps .verified) env pP formerTysP tblP MsP) := by
  intro ms
  induction ms with
  | nil =>
    intro MsP _ s₀ s' r hok hpre hrun
    obtain ⟨-, -, -, hms⟩ := hpre
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hms
    subst hms
    simp only [Ind.classesNfs] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, [], ⟨rfl, (fun _ h => nomatch h)⟩, by
      simp only [ConLeche.classesNfs]; exact FOk.pure _⟩
  | cons m ms ih =>
    intro MsP hsc s₀ s' r hok hpre hrun
    obtain ⟨hsh, hft, htbl, hms⟩ := hpre
    obtain ⟨MP, MsP', rfl, hm, hms'⟩ := mapM_option_cons_inv hms
    obtain ⟨hind, hlvls, hds, hnPc, hnIdx, hctors, hmem, -, hpfvs⟩ := dMajor_inv hm
    obtain ⟨⟨hscp, hscd⟩, hsc29⟩ := hsc MP List.mem_cons_self
    simp only [Ind.classesNfs] at hrun
    obtain ⟨es, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨c1, esP, hes, hF1⟩ := targetMajorNfs_spec fe henv p pP formerTys m.pfvs formerTysP
      MP.pfvs m.lvls MP.lvls m.ds MP.ds m.ctors MP.ctors hformer hscp hsc29 tbl tblP s₀ s1 es hok
      ⟨hsh, hft, hpfvs, hlvls, hds, hctors, htbl⟩ k1
    obtain ⟨rest, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨c2, restP, ⟨hrest, hrsc⟩, hF2⟩ := ih MsP' (fun N hN => hsc N (List.mem_cons_of_mem _ hN))
      s1 s2 rest c1.ok ⟨dShape_ext c1.ext _ _ hsh, denoteEList_ext_gr' c1.ext _ _ hft,
        dCtorNf_ext.list c1.ext _ _ htbl, dMajor_ext.list c1.ext _ _ hms'⟩ k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    have c12 := c1.trans c2
    refine ⟨c12, { MP with nfs := esP } :: restP, ⟨?_, ?_⟩, ?_⟩
    · have hm2 : dMajor (IndCtx.store s') { m with nfs := es } = some { MP with nfs := esP } := by
        have h1 := denoteN_ext_gr' hind c12.ext
        have h2 := denoteLs_ext_gr' hlvls c12.ext
        have h3 := denoteEList_ext_gr' c12.ext _ _ hds
        have h4 := dCtors_ext c12.ext _ _ hctors
        have h5 := dCtorNf_ext.list c2.ext _ _ hes
        have h6 := denoteEList_ext_gr' c12.ext _ _ hpfvs
        simp only [dMajor, h1, h2, h3, h4, h5, h6, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, hnPc, hnIdx, hmem]
      simp only [List.mapM_cons, hm2, hrest, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
    · intro N hN
      rcases List.mem_cons.mp hN with rfl | hN
      · exact ⟨⟨hscp, hscd⟩, hsc29⟩
      · exact hrsc N hN
    · simp only [ConLeche.classesNfs]
      exact FOk.bind hF1 (FOk.bind hF2 (FOk.pure _))

theorem decCV_parts_grB' {st : Store} {cv : CValH} {v : ConstantVal} (h : st.decCV cv = some v) :
    st.decodeN cv.name = some v.name ∧ st.decNs cv.lps = some v.levelParams ∧
      st.decodeE cv.type = some v.type := by
  unfold Store.decCV at h
  cases h1 : st.decodeN cv.name <;> cases h2 : st.decNs cv.lps <;> cases h3 : st.decodeE cv.type <;>
    simp_all [bind, Option.bind, pure]
  cases h; exact ⟨rfl, rfl, rfl⟩

theorem decCI_cv_grB' {st : Store} {c : CInfoH} {C : ConstantInfo} (h : st.decCI c = some C) :
    st.decCV c.cv = some C.toConstantVal := by
  cases c with
  | axiomInfo v =>
    unfold Store.decCI at h
    cases h1 : st.decCV v <;> simp [h1, bind, pure] at h
    subst h; exact h1
  | defnInfo v x hn =>
    unfold Store.decCI at h
    cases h1 : st.decCV v <;> cases h2 : st.decodeE x <;> simp [h1, h2, bind, pure] at h
    subst h; exact h1
  | thmInfo v =>
    unfold Store.decCI at h
    cases h1 : st.decCV v <;> simp [h1, bind, pure] at h
    subst h; exact h1
  | indInfo v cs =>
    unfold Store.decCI at h
    cases h1 : st.decCV v <;> cases h2 : st.decCaps cs <;> simp [h1, h2, bind, pure] at h
    subst h; exact h1
  | ctorInfo v nP nF T =>
    unfold Store.decCI at h
    cases h1 : st.decCV v <;> cases h2 : st.decodeN T <;> simp [h1, h2, bind, pure] at h
    subst h; exact h1
  | recInfo v mI rP isK rs =>
    unfold Store.decCI at h
    cases h1 : st.decCV v <;> cases h2 : rs.mapM st.decRule <;> simp [h1, h2, bind, pure] at h
    subst h; exact h1

theorem denoteEList_ext_grB' {st st' : Store} (hx : Store.Ext st st') :
    ∀ {bs : List Handle} {xs : List Expr}, denoteEList st bs = some xs →
      denoteEList st' bs = some xs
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
        rw [decodeE_ext hx hb, denoteEList_ext_grB' hx hr]
        exact h

theorem denoteNList_ext_grB' {st st' : Store} (hx : Store.Ext st st') :
    ∀ {bs : List Handle} {xs : List ConLeche.Name}, denoteNList st bs = some xs →
      denoteNList st' bs = some xs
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
        rw [decodeN_ext hx hb, denoteNList_ext_grB' hx hr]
        exact h

theorem allM_E_pstep_grB' {f : Handle → AM σ Bool} {F : Expr → Bool} (Q : Store → Prop)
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
            (denoteEList_ext_grB' p1.ext hes) z1
          refine ⟨p1.trans p2, ?_⟩
          simp only [List.all_cons, ← hc, Bool.true_and, hb]

theorem decCI_name_grB' {st : Store} {c : CInfoH} {C : ConstantInfo} (h : st.decCI c = some C) :
    st.decodeN c.cv.name = some C.name :=
  (decCV_parts_grB' (decCI_cv_grB' h)).1

section BaseGRB

def exprTag_grB' : Expr → Ind.ETag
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

theorem getStore_run_grB' {s s' : σ} {st : Store}
    (h : (Ind.getStore : AM σ Store) s = .ok (st, s')) : st = IndCtx.store s ∧ s' = s := by
  have he : ((IndCtx.store s, s) : Store × σ) = (st, s') := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem view_run_grB' {s s' : σ} {h : Handle} {v : NodeE}
    (hrun : (Ind.view h : AM σ NodeE) s = .ok (v, s')) :
    s' = s ∧ (IndCtx.store s).viewE? h = some v := by
  unfold Ind.view at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_grB' hg
  subst s₁
  cases hw : (IndCtx.store s).viewE? h with
  | none => rw [hw] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hw] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

theorem failDanglingE_ok_grB' {α : Type} {r : α} {s s' : σ}
    (h : (Ind.failDanglingE : AM σ α) s = .ok (r, s')) : False :=
  AM.fail_ok h

theorem viewConst_run_grB' {s s' : σ} {h : Handle} {v : NodeE} {r : Option (Handle × Handle)}
    (hv : (IndCtx.store s).viewE? h = some v)
    (hrun : (Ind.viewConst h : AM σ (Option (Handle × Handle))) s = .ok (r, s')) :
    s' = s ∧ r = (match v with | .const n us => some (n, us) | _ => none) := by
  unfold Ind.viewConst at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_grB' hg
  subst s₁
  rw [hv] at hrun
  cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun) <;> exact ⟨rfl, rfl⟩

theorem viewApp_run_grB' {s s' : σ} {h : Handle} {v : NodeE} {r : Option (Handle × Handle)}
    (hv : (IndCtx.store s).viewE? h = some v)
    (hrun : (Ind.viewApp h : AM σ (Option (Handle × Handle))) s = .ok (r, s')) :
    s' = s ∧ r = (match v with | .app f a => some (f, a) | _ => none) := by
  unfold Ind.viewApp at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_grB' hg
  subst s₁
  rw [hv] at hrun
  cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun) <;> exact ⟨rfl, rfl⟩

theorem viewFVarIdx_run_grB' {s s' : σ} {h : Handle} {v : NodeE} {r : Option Nat}
    (hv : (IndCtx.store s).viewE? h = some v)
    (hrun : (Ind.viewFVarIdx h : AM σ (Option Nat)) s = .ok (r, s')) :
    s' = s ∧ r = (match v with | .fvar i _ => some i | _ => none) := by
  unfold Ind.viewFVarIdx at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_grB' hg
  subst s₁
  rw [hv] at hrun
  cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun) <;> exact ⟨rfl, rfl⟩

theorem viewBind_run_grB' {s s' : σ} {h : Handle} {v : NodeE} {r : Option (Handle × Handle)}
    (hv : (IndCtx.store s).viewE? h = some v)
    (hrun : (Ind.viewBind h : AM σ (Option (Handle × Handle))) s = .ok (r, s')) :
    s' = s ∧ r = (match v with
      | .lam t b => some (t, b)
      | .forallE t b => some (t, b)
      | _ => none) := by
  unfold Ind.viewBind at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_grB' hg
  subst s₁
  rw [hv] at hrun
  cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun) <;> exact ⟨rfl, rfl⟩

/-! ### The decode, inverted at a node -/

theorem denote_bvar_inv_grB' {st : Store} (hwf : st.WF) {h : Handle} {i : Nat} {e : Expr}
    (hw : st.viewE? h = some (.bvar i)) (he : st.decodeE h = some e) : e = .bvar i := by
  rw [decodeE_of_view hwf hw] at he; exact (Option.some.inj he).symm

theorem denote_fvar_inv_grB' {st : Store} (hwf : st.WF) {h : Handle} {k : Nat} {ty : Handle}
    {e : Expr} (hw : st.viewE? h = some (.fvar k ty)) (he : st.decodeE h = some e) :
    ∃ t, e = .fvar (Store.numIn st.ctx h k) t ∧ st.decodeE ty = some t := by
  rw [decodeE_of_view hwf hw] at he
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨t, ht, rfl⟩ := he; exact ⟨t, rfl, ht⟩

theorem denote_sort_inv_grB' {st : Store} (hwf : st.WF) {h : Handle} {u : Handle} {e : Expr}
    (hw : st.viewE? h = some (.sort u)) (he : st.decodeE h = some e) :
    ∃ l, e = .sort l ∧ st.decodeL u = some l := by
  rw [decodeE_of_view hwf hw] at he
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨l, hl, rfl⟩ := he; exact ⟨l, rfl, hl⟩

theorem denote_const_inv_grB' {st : Store} (hwf : st.WF) {h : Handle} {n us : Handle} {e : Expr}
    (hw : st.viewE? h = some (.const n us)) (he : st.decodeE h = some e) :
    ∃ nm ls, e = .const nm ls ∧ st.decodeN n = some nm ∧ st.decodeLs us = some ls := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt2_eq_some] at he
  obtain ⟨nm, ls, hn, hl, rfl⟩ := he; exact ⟨nm, ls, rfl, hn, hl⟩

/-- con-ron `denote_lit_inv`, at a natural-number literal node. -/
theorem denote_natLit_inv_grB' {st : Store} (hwf : st.WF) {h : Handle} {v : Nat} {e : Expr}
    (hw : st.viewE? h = some (.natLit v)) (he : st.decodeE h = some e) :
    e = .lit (.natVal v) := by
  rw [decodeE_of_view hwf hw] at he; exact (Option.some.inj he).symm

/-- con-ron `denote_lit_inv`, at a node over bytes (a string or a byte array literal). -/
theorem denote_strLit_inv_grB' {st : Store} (hwf : st.WF) {h : Handle} {x : Handle} {e : Expr}
    (hw : st.viewE? h = some (.strLit x)) (he : st.decodeE h = some e) :
    ∃ l, e = .lit l ∧ IsBytesLit x l := by
  obtain ⟨l, hl, rfl⟩ := decodeE_bytesLit hw he
  exact ⟨l, rfl, hl⟩

theorem denote_app_inv_grB' {st : Store} (hwf : st.WF) {h f a : Handle} {e : Expr}
    (hw : st.viewE? h = some (.app f a)) (he : st.decodeE h = some e) :
    ∃ ef ea, e = .app ef ea ∧ st.decodeE f = some ef ∧ st.decodeE a = some ea := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt2_eq_some] at he
  obtain ⟨x, y, hx, hy, rfl⟩ := he; exact ⟨x, y, rfl, hx, hy⟩

theorem denote_lam_inv_grB' {st : Store} (hwf : st.WF) {h ty b : Handle} {e : Expr}
    (hw : st.viewE? h = some (.lam ty b)) (he : st.decodeE h = some e) :
    ∃ et eb, e = .lam et eb ∧ st.decodeE ty = some et ∧ st.decodeE b = some eb := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt2_eq_some] at he
  obtain ⟨x, y, hx, hy, rfl⟩ := he; exact ⟨x, y, rfl, hx, hy⟩

theorem denote_forallE_inv_grB' {st : Store} (hwf : st.WF) {h ty b : Handle} {e : Expr}
    (hw : st.viewE? h = some (.forallE ty b)) (he : st.decodeE h = some e) :
    ∃ et eb, e = .forallE et eb ∧ st.decodeE ty = some et ∧ st.decodeE b = some eb := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt2_eq_some] at he
  obtain ⟨x, y, hx, hy, rfl⟩ := he; exact ⟨x, y, rfl, hx, hy⟩

theorem denote_letE_inv_grB' {st : Store} (hwf : st.WF) {h ty w b : Handle} {e : Expr}
    (hw : st.viewE? h = some (.letE ty w b)) (he : st.decodeE h = some e) :
    ∃ et ew eb, e = .letE et ew eb ∧ st.decodeE ty = some et ∧
      st.decodeE w = some ew ∧ st.decodeE b = some eb := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt3_eq_some] at he
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := he; exact ⟨x, y, z, rfl, hx, hy, hz⟩

theorem denote_proj_inv_grB' {st : Store} (hwf : st.WF) {h : Handle} {n : Handle} {i : Nat}
    {sub : Handle} {e : Expr} (hw : st.viewE? h = some (.proj n i sub))
    (he : st.decodeE h = some e) :
    ∃ nm es, e = .proj nm i es ∧ st.decodeN n = some nm ∧ st.decodeE sub = some es := by
  rw [decodeE_of_view hwf hw] at he
  simp only [opt2_eq_some] at he
  obtain ⟨x, y, hx, hy, rfl⟩ := he; exact ⟨x, y, rfl, hx, hy⟩

theorem viewE_of_decode_grB' {st : Store} {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    ∃ v, st.viewE? h = some v := by
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE.eq_def, hv] at hd; exact nomatch hd
  | some v => exact ⟨v, rfl⟩

theorem tagOf_run_grB' {s s' : σ} {h : Handle} {e : Expr} {t : Ind.ETag}
    (hwf : (IndCtx.store s).WF) (hd : (IndCtx.store s).decodeE h = some e)
    (hrun : (Ind.tagOf h : AM σ Ind.ETag) s = .ok (t, s')) : s' = s ∧ t = exprTag_grB' e := by
  obtain ⟨v, hv⟩ := viewE_of_decode_grB' hd
  unfold Ind.tagOf at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_grB' hg
  subst s₁
  rw [hv] at hrun
  cases v
  case bvar i =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; rw [denote_bvar_inv_grB' hwf hv hd]; exact ⟨rfl, rfl⟩
  case fvar k ty =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, rfl, _⟩ := denote_fvar_inv_grB' hwf hv hd; exact ⟨rfl, rfl⟩
  case sort u =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, rfl, _⟩ := denote_sort_inv_grB' hwf hv hd; exact ⟨rfl, rfl⟩
  case const n us =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, rfl, _, _⟩ := denote_const_inv_grB' hwf hv hd; exact ⟨rfl, rfl⟩
  case app f a =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, rfl, _, _⟩ := denote_app_inv_grB' hwf hv hd; exact ⟨rfl, rfl⟩
  case lam ty b =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, rfl, _, _⟩ := denote_lam_inv_grB' hwf hv hd; exact ⟨rfl, rfl⟩
  case forallE ty b =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, rfl, _, _⟩ := denote_forallE_inv_grB' hwf hv hd; exact ⟨rfl, rfl⟩
  case letE ty w b =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, _, rfl, _, _, _⟩ := denote_letE_inv_grB' hwf hv hd; exact ⟨rfl, rfl⟩
  case natLit k =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; rw [denote_natLit_inv_grB' hwf hv hd]; exact ⟨rfl, rfl⟩
  case strLit x =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, rfl, _⟩ := denote_strLit_inv_grB' hwf hv hd; exact ⟨rfl, rfl⟩
  case proj n i sub =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨_, _, rfl, _, _⟩ := denote_proj_inv_grB' hwf hv hd; exact ⟨rfl, rfl⟩

/-! ### The transports -/

theorem denote_ext_grB' {st st' : Store} {h : Handle} {e : Expr}
    (hd : st.decodeE h = some e) (hx : Store.Ext st st') : st'.decodeE h = some e :=
  decodeE_ext hx hd

theorem denoteN_ext_grB' {st st' : Store} {c : Handle} {x : ConLeche.Name}
    (hd : st.decodeN c = some x) (hx : Store.Ext st st') : st'.decodeN c = some x :=
  decodeN_ext hx hd

theorem denoteLs_ext_grB' {st st' : Store} {c : Handle} {us : List Level}
    (hd : st.decodeLs c = some us) (hx : Store.Ext st st') : st'.decodeLs c = some us :=
  decodeLs_ext hx hd

theorem denoteEList_extP_grB' {st st' : Store} (hx : Store.Ext st st') :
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
        rw [decodeE_ext hx hj, denoteEList_extP_grB' hx js ys hjs]
        exact h

theorem denoteNListE_ext_grB' {st st' : Store} (hx : Store.Ext st st')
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

theorem denoteNList_length_grB' {st : Store} :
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

theorem denoteEList_length_grB' {st : Store} :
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

theorem denoteEList_getElem?_grB' {st : Store} :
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

theorem denoteNList_getElem?_grB' {st : Store} :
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

theorem beq_handle_eq_grB' {st : Store} (hwf : st.WF) {c n : Handle} {nm y : ConLeche.Name}
    (hn : st.decodeN c = some nm) (hy : st.decodeN n = some y) : (c == n) = (nm == y) :=
  (beq_decodeN hwf hn hy).symm

theorem beq_lshandle_eq_grB' {st : Store} (hwf : st.WF) {a b : Handle} {x y : List Level}
    (ha : st.decodeLs a = some x) (hb : st.decodeLs b = some y) : (a == b) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl; rw [ha] at hb; exact Option.some.inj hb
  · rintro rfl; exact decodeLs_inj hwf ha hb

theorem beq_of_denoteEList_grB' {st : Store} (hwf : st.WF) :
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

theorem contains_handle_eq_grB' {st : Store} (hwf : st.WF) {n : Handle} {nm : ConLeche.Name}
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
        simp only [List.contains_cons, beq_handle_eq_grB' hwf hn ha, ih has]

theorem findIdx_handle_eq_grB' {st : Store} (hwf : st.WF) {n : Handle} {nm : ConLeche.Name}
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
        simp only [List.findIdx?_cons, beq_handle_eq_grB' hwf ha hn, ih has]

theorem mapM_option_snoc_grB' {α β : Type} {f : α → Option β} :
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

theorem dKey_ext_grB' {st st' : Store} (hx : Store.Ext st st') {k : Ind.NestKey}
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
  rw [decodeN_ext hx h1, decodeLs_ext hx h2, denoteEList_extP_grB' hx _ _ h3]
  exact h

theorem mapM_option_ext_grB' {α β : Type} {f g : α → Option β}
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
        rw [h x y hx, mapM_option_ext_grB' h xs zs hxs]
        exact hm

theorem dHole_ext_grB' {st st' : Store} (hx : Store.Ext st st') {k : Ind.NestHole}
    {y : ConLeche.NestHole} (h : dHole st k = some y) : dHole st' k = some y := by
  simp only [dHole, Option.map_eq_some_iff] at h ⊢
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, dKey_ext_grB' hx hq, rfl⟩

theorem dProg_ext_grB' {st st' : Store} (hx : Store.Ext st st') {prog : List Ind.NestHole}
    {y : List ConLeche.NestHole} (h : dProg st prog = some y) : dProg st' prog = some y := by
  simp only [dProg, Option.map_eq_some_iff] at h ⊢
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, mapM_option_ext_grB' (fun _ _ hd => dHole_ext_grB' hx hd) _ _ hq, rfl⟩

theorem dCtx_ext_grB' (find? : ConLeche.Name → Option ConstantInfo) {st st' : Store}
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
  rw [denoteNListE_ext_grB' hx _ _ h1, denoteNListE_ext_grB' hx _ _ h2, denoteEList_extP_grB' hx _ _ h3,
    decodeL_ext hx h4,
    show k.formers.mapM (Store.decCV st') = some f from
      mapM_option_ext_grB' (fun _ _ hd => decCV_ext hx hd) _ _ h6,
    decodeLs_ext hx h5]
  exact h

theorem intern_run_grB' {s s' : σ} {v : Node} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : (Ind.intern v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern v = some (h, IndCtx.store s') := by
  unfold Ind.intern at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_grB' hg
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

theorem internAppE_run_grB' {s s' : σ} {f a : Handle} {fP aP : Expr} {h : Handle}
    (hok : StateOK s) (hf : (IndCtx.store s).decodeE f = some fP)
    (ha : (IndCtx.store s).decodeE a = some aP)
    (hrun : (Ind.internAppE f a : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.app fP aP) := by
  obtain ⟨hs, hi⟩ := intern_run_grB' hok
    (by simp only [Store.KidsOK, hf, ha, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkApp_spec hok.wf hf ha hi).2.2⟩

theorem internLamE_run_grB' {s s' : σ} {ty b : Handle} {tyP bP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hb : (IndCtx.store s).decodeE b = some bP)
    (hrun : (Ind.internLamE ty b : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.lam tyP bP) := by
  obtain ⟨hs, hi⟩ := intern_run_grB' hok
    (by simp only [Store.KidsOK, ht, hb, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkLam_spec hok.wf ht hb hi).2.2⟩

theorem internForallEE_run_grB' {s s' : σ} {ty b : Handle} {tyP bP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hb : (IndCtx.store s).decodeE b = some bP)
    (hrun : (Ind.internForallEE ty b : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.forallE tyP bP) := by
  obtain ⟨hs, hi⟩ := intern_run_grB' hok
    (by simp only [Store.KidsOK, ht, hb, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkForallE_spec hok.wf ht hb hi).2.2⟩

theorem internLetEE_run_grB' {s s' : σ} {ty v b : Handle} {tyP vP bP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hv : (IndCtx.store s).decodeE v = some vP) (hb : (IndCtx.store s).decodeE b = some bP)
    (hrun : (Ind.internLetEE ty v b : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.letE tyP vP bP) := by
  obtain ⟨hs, hi⟩ := intern_run_grB' hok
    (by simp only [Store.KidsOK, ht, hv, hb, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkLetE_spec hok.wf ht hv hb hi).2.2⟩

theorem internProjE_run_grB' {s s' : σ} {n : Handle} {nm : ConLeche.Name} {i : Nat} {e : Handle}
    {eP : Expr} {h : Handle} (hok : StateOK s) (hn : (IndCtx.store s).decodeN n = some nm)
    (he : (IndCtx.store s).decodeE e = some eP)
    (hrun : (Ind.internProjE n i e : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.proj nm i eP) := by
  obtain ⟨hs, hi⟩ := intern_run_grB' hok
    (by simp only [Store.KidsOK, hn, he, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkProj_spec hok.wf hn he hi).2.2⟩

theorem internConstE_run_grB' {s s' : σ} {n : Handle} {nm : ConLeche.Name} {us : Handle}
    {usP : List Level} {h : Handle} (hok : StateOK s) (hn : (IndCtx.store s).decodeN n = some nm)
    (hus : (IndCtx.store s).decodeLs us = some usP)
    (hrun : (Ind.internConstE n us : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.const nm usP) := by
  obtain ⟨hs, hi⟩ := intern_run_grB' hok
    (by simp only [Store.KidsOK, hn, hus, Option.isSome_some, and_self]) hrun
  exact ⟨hs, (mkConst_spec hok.wf hn hus hi).2.2⟩

theorem internSortE_run_grB' {s s' : σ} {u : Handle} {uP : Level} {h : Handle}
    (hok : StateOK s) (hu : (IndCtx.store s).decodeL u = some uP)
    (hrun : (Ind.internSortE u : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.sort uP) := by
  obtain ⟨hs, hi⟩ := intern_run_grB' hok (by simp only [Store.KidsOK, hu, Option.isSome_some]) hrun
  exact ⟨hs, (mkSort_spec hok.wf hu hi).2.2⟩

theorem internFVarE_run_grB' {s s' : σ} {k : Nat} {ty : Handle} {tyP : Expr} {h : Handle}
    (hok : StateOK s) (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hrun : (Ind.internFVarE k ty : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.fvar k tyP) := by
  obtain ⟨hs, hi⟩ := intern_run_grB' hok (by simp only [Store.KidsOK, ht, Option.isSome_some]) (internFVarE_inv hrun).2
  exact ⟨hs, (mkFVar_spec hok.ctx hok.wf ht ((mkFVar_eq (internFVarE_inv hrun).1).trans hi)).2.2⟩

theorem zeroLevel_run_grB' {s s' : σ} {u : Handle} (hok : StateOK s)
    (hrun : (Ind.zeroLevel : AM σ Handle) s = .ok (u, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeL u = some .zero := by
  obtain ⟨hs, hi⟩ := intern_run_grB' hok (by simp only [Store.KidsOK]) hrun
  exact ⟨hs, (mkLZero_spec hok.wf hi).2.2⟩

theorem mkAppN_run_grB' : ∀ (args : List Handle) (argsP : List Expr) {s s' : σ}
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
        obtain ⟨hstep1, hg⟩ := internAppE_run_grB' hok hf ha h1
        obtain ⟨hstep2, hr⟩ := ih xs hstep1.ok hg (denoteEList_extP_grB' hstep1.ext _ _ has) h2
        exact ⟨hstep1.trans hstep2, hr⟩

theorem denoteL_ext_grB' {st st' : Store} {c : Handle} {u : Level}
    (hd : st.decodeL c = some u) (hx : Store.Ext st st') : st'.decodeL c = some u :=
  decodeL_ext hx hd

theorem denoteCV_ext_grB' {st st' : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) (hx : Store.Ext st st') : Store.decCV st' cv = some c :=
  decCV_ext hx h

theorem denoteNList_eq_decNs_grB' {st : Store} :
    ∀ hs : List Handle, denoteNList st hs = st.decNs hs
  | [] => rfl
  | a :: as => by
    simp only [denoteNList, Store.decNs, List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
    rw [← Store.decNs, ← denoteNList_eq_decNs_grB' as]
    cases st.decodeN a <;> cases denoteNList st as <;> rfl

theorem denoteEList_eq_mapM_grB' {st : Store} :
    ∀ hs : List Handle, denoteEList st hs = hs.mapM st.decodeE
  | [] => rfl
  | a :: as => by
    simp only [denoteEList, List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
    rw [← denoteEList_eq_mapM_grB' as]
    cases st.decodeE a <;> cases denoteEList st as <;> rfl

/-! ### List facts -/

theorem denoteEList_append_grB' {st : Store} :
    ∀ {xs ys : List Handle} {a b : List Expr},
      denoteEList st xs = some a → denoteEList st ys = some b →
      denoteEList st (xs ++ ys) = some (a ++ b) := by
  intro xs ys a b ha hb
  rw [denoteEList_eq_mapM_grB'] at ha hb ⊢
  rw [List.mapM_append, ha, hb]; rfl

theorem denoteEList_snoc_grB' {st : Store} {xs : List Handle} {a : Handle} {xsP : List Expr}
    {aP : Expr} (hxs : denoteEList st xs = some xsP) (ha : st.decodeE a = some aP) :
    denoteEList st (xs ++ [a]) = some (xsP ++ [aP]) :=
  denoteEList_append_grB' hxs (by simp only [denoteEList, ha])

theorem denoteEList_cons_grB' {st : Store} {x : Handle} {xs : List Handle} {xP : Expr}
    {xsP : List Expr} (hx : st.decodeE x = some xP) (hxs : denoteEList st xs = some xsP) :
    denoteEList st (x :: xs) = some (xP :: xsP) := by
  simp only [denoteEList, hx, hxs]

theorem denoteEList_take_grB' {st : Store} {xs : List Handle} {xsP : List Expr}
    (h : denoteEList st xs = some xsP) (n : Nat) :
    denoteEList st (xs.take n) = some (xsP.take n) := by
  rw [denoteEList_eq_mapM_grB'] at h ⊢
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

theorem denoteEList_drop_grB' {st : Store} {xs : List Handle} {xsP : List Expr}
    (h : denoteEList st xs = some xsP) (n : Nat) :
    denoteEList st (xs.drop n) = some (xsP.drop n) := by
  rw [denoteEList_eq_mapM_grB'] at h ⊢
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

theorem getAppFn_run_grB' : ∀ (fuel : Nat) {s s' : σ} {h r : Handle} {e : Expr}, StateOK s →
    (IndCtx.store s).decodeE h = some e → (Ind.getAppFn fuel h : AM σ Handle) s = .ok (r, s') →
    s' = s ∧ (IndCtx.store s).decodeE r = some e.getAppFn := by
  intro fuel
  induction fuel with
  | zero => intro s s' h r e _ _ hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro s s' h r e hok hd hrun
    rw [Ind.getAppFn] at hrun
    obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_run_grB' hok.wf hd h1
    cases e with
    | app ef ea =>
      obtain ⟨f, a, hv, -, -, hf, -⟩ := decodeE_app_inv hd
      rw [ite_eq_left (by rfl)] at h2
      obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, rfl⟩ := viewApp_run_grB' hv h3
      rw [Expr.getAppFn]
      exact ih hok hf h4
    | _ =>
      rw [ite_eq_right (by simp only [exprTag_grB']; decide)] at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨rfl, hd⟩

theorem getAppArgs_run_grB' : ∀ (fuel : Nat) {s s' : σ} {h : Handle} {r : List Handle} {e : Expr},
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
    obtain ⟨rfl, rfl⟩ := tagOf_run_grB' hok.wf hd h1
    cases e with
    | app ef ea =>
      obtain ⟨f, a, hv, -, -, hf, ha⟩ := decodeE_app_inv hd
      rw [ite_eq_left (by rfl)] at h2
      obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, rfl⟩ := viewApp_run_grB' hv h3
      obtain ⟨as, s₃, h5, h6⟩ := AM.bind_ok h4
      obtain ⟨rfl, has⟩ := ih hok hf h5
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
      exact ⟨rfl, denoteEList_snoc_grB' has ha⟩
    | _ =>
      rw [ite_eq_right (by simp only [exprTag_grB']; decide)] at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨rfl, rfl⟩

theorem stripPis_run_grB' : ∀ (k : Nat) {s s' : σ} {h : Handle} {e : Expr}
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
    obtain ⟨rfl, rfl⟩ := tagOf_run_grB' hok.wf hd h1
    cases e with
    | forallE et eb =>
      obtain ⟨ty, b, hv, -, -, -, hb⟩ := decodeE_forallE_inv hd
      rw [ite_eq_left (by rfl)] at h2
      obtain ⟨ob, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, rfl⟩ := viewBind_run_grB' hv h3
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
      rw [ite_eq_right (by simp only [exprTag_grB']; decide)] at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨rfl, fun _ => rfl, fun bs rest hc => (nomatch hc)⟩

end BaseGRB

section FindGRB

variable {env : Env} {fe : EnvV}

theorem mapM_isSome_of_mem_grB' {α β : Type} {f : α → Option β} :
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
        · exact mapM_isSome_of_mem_grB' hl hx'

theorem findV_decCI_isSome_grB' {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env)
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
        exact mapM_isSome_of_mem_grB' ho (List.mem_of_find?_eq_some hc')
      · simp only [EnvT.decode] at hb
        cases hcs : V.base.consts.toList.mapM st.decCI with
        | none => simp [hcs] at hb
        | some cs =>
          unfold EnvT.findH at hf
          split at hf
          · exact mapM_isSome_of_mem_grB' hcs (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf))
          · simp at hf

theorem find?_apply_grB' {fe : EnvV} {n : Handle} (s : σ) :
    (fe.find? n : AM σ (Option CInfoH)) s = .ok (EnvV.findV (IndCtx.store s) fe n, s) := rfl

theorem find?_run_grB' {fe : EnvV} {n : Handle} {s s' : σ} {r : Option CInfoH}
    (h : (fe.find? n : AM σ (Option CInfoH)) s = .ok (r, s')) :
    s' = s ∧ r = EnvV.findV (IndCtx.store s) fe n := by
  rw [find?_apply_grB'] at h
  have he := Except.ok.inj h
  exact ⟨(congrArg Prod.snd he).symm, (congrArg Prod.fst he).symm⟩

theorem find_none_grB' {st : Store} {env : Env} {fe : EnvV} (hie : EnvOKV st fe env) {n : Handle}
    {nP : ConLeche.Name} (hn : Store.decodeN st n = some nP)
    (hf : EnvV.findV st fe n = none) : env.find? nP = none := by
  have h1 := hie.find n nP hn
  rw [hf] at h1
  exact h1.symm

theorem find_some_grB' {st : Store} {env : Env} {fe : EnvV} (hie : EnvOKV st fe env) {n : Handle}
    {nP : ConLeche.Name} (hn : Store.decodeN st n = some nP) {ci : CInfoH}
    (hf : EnvV.findV st fe n = some ci) :
    ∃ c, Store.decCI st ci = some c ∧ env.find? nP = some c := by
  have h1 := hie.find n nP hn
  rw [hf, Option.bind_some] at h1
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (findV_decCI_isSome_grB' hie hf)
  exact ⟨c, hc, by rw [← h1, hc]⟩

theorem decCV_inv_grB' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) :
    st.decodeN cv.name = some c.name ∧ denoteNList st cv.lps = some c.levelParams ∧
      st.decodeE cv.type = some c.type := by
  simp only [Store.decCV] at h
  rw [← denoteNList_eq_decNs_grB'] at h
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

theorem denoteCV_type_grB' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) : st.decodeE cv.type = some c.type :=
  (decCV_inv_grB' h).2.2

theorem decCI_ctorInfo_inv_grB' {st : Store} {cv : CValH} {nP nF : Nat} {T : Handle}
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

theorem decCI_not_ind_grB' {st : Store} {ci : CInfoH} {c : ConstantInfo}
    (h : Store.decCI st ci = some c) (hci : ∀ v k, ci ≠ .indInfo v k) :
    ∀ v k, c ≠ .indInfo v k := by
  intro v k hc
  subst hc
  cases ci with
  | indInfo cv caps => exact hci cv caps rfl
  | _ =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, reduceCtorEq, and_false, exists_false] at h

theorem decCI_not_ctor_grB' {st : Store} {ci : CInfoH} {c : ConstantInfo}
    (h : Store.decCI st ci = some c) (hci : ∀ v a b t, ci ≠ .ctorInfo v a b t) :
    ∀ v a b t, c ≠ .ctorInfo v a b t := by
  intro v a b t hc
  subst hc
  cases ci with
  | ctorInfo cv a' b' t' => exact hci cv a' b' t' rfl
  | _ =>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, reduceCtorEq, and_false, exists_false] at h

end FindGRB

section CoreRunsGRB

theorem PStep.of_grows_grB' {s : σ} {st' : Store} (hok : StateOK s) (hwf' : st'.WF)
    (hg : Kept.Grows (IndCtx.store s) st') : PStep s (IndCtx.setStore s st') := by
  have e := (hI (σ := σ)).store_set s st'
  refine ⟨⟨?_, ?_⟩, ?_, fun P env V hk => (hI (σ := σ)).grow hk hg hwf'⟩
  · rw [e]; exact hwf'
  · rw [e]; exact hg.ext.ctx.trans hok.ctx
  · rw [e]; exact hg.ext

theorem runStoreW_run_grB' {α : Type} {f : Store → Option (α × Store)} {s s' : σ} {a : α}
    (hrun : (runStoreW f : AM σ α) s = .ok (a, s')) :
    ∃ st', f (IndCtx.store s) = some (a, st') ∧ s' = IndCtx.setStore s st' := by
  unfold runStoreW at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_run_grB' h1
  cases hf : f (IndCtx.store s₁) with
  | none => rw [hf] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨a', st'⟩ := p
    rw [hf] at h2
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
    have e3 := AM.modify_ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨st', rfl, e3⟩

theorem instantiate1Fast_run_grB' {fuel : Nat} {s s' : σ} {e v r : Handle} {E V : Expr} {d : Nat}
    (hok : StateOK s) (he : Store.decodeE (IndCtx.store s) e = some E)
    (hv : Store.decodeE (IndCtx.store s) v = some V)
    (hrun : (instantiate1Fast fuel e v d : AM σ Handle) s = .ok (r, s')) :
    PStep s s' ∧ Store.decodeE (IndCtx.store s') r = some (E.instantiate1 V d) := by
  unfold instantiate1Fast at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run_grB' hrun
  obtain ⟨hwf', hg, hr⟩ := inst1W_spec hok.wf he hv hf
  refine ⟨PStep.of_grows_grB' hok hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hr

theorem abstract1Fast_run_grB' {fuel : Nat} {s s' : σ} {e r : Handle} {E : Expr} {d k : Nat}
    (hok : StateOK s) (he : Store.decodeE (IndCtx.store s) e = some E)
    (hrun : (abstract1Fast fuel e d k : AM σ Handle) s = .ok (r, s')) :
    PStep s s' ∧ Store.decodeE (IndCtx.store s') r = some (E.abstract1 d k) := by
  unfold abstract1Fast at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run_grB' hrun
  obtain ⟨hwf', hg, hr⟩ := abs1W_spec hok.ctx hok.wf he hf
  refine ⟨PStep.of_grows_grB' hok hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hr

/-- con-ron `internName`, as a run. -/
theorem internName_run_grB' : ∀ (n : ConLeche.Name) {s s' : σ} {h : Handle}, StateOK s →
    (internName n : AM σ Handle) s = .ok (h, s') →
    PStep s s' ∧ (IndCtx.store s').decodeN h = some n
  | .anonymous, s, s', h, hok, hrun => by
    unfold internName at hrun
    obtain ⟨p, hi⟩ := intern_run_grB' (v := .n .anonymous) hok trivial hrun
    exact ⟨p, (mkNAnon_spec hok.wf hi).2.2⟩
  | .str pre x, s, s', h, hok, hrun => by
    unfold internName at hrun
    obtain ⟨ph, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hp⟩ := internName_run_grB' pre hok k1
    obtain ⟨sh, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hi2⟩ := intern_run_grB' (v := .s x) p1.ok trivial k2
    have hs := (internS_spec p1.ok.wf hi2).2.2
    have hp2 := decodeN_ext p2.ext hp
    obtain ⟨p3, hi3⟩ := intern_run_grB' (v := .n (.str ph sh)) p2.ok
      (by simp only [Store.KidsOK, hp2, hs, Option.isSome_some, and_self]) z2
    exact ⟨p1.trans (p2.trans p3), (mkNStr_spec p2.ok.wf hp2 hs hi3).2.2⟩
  | .num pre k, s, s', h, hok, hrun => by
    unfold internName at hrun
    obtain ⟨ph, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hp⟩ := internName_run_grB' pre hok k1
    obtain ⟨p3, hi3⟩ := intern_run_grB' (v := .n (.num ph k)) p1.ok
      (by simp only [Store.KidsOK, hp, Option.isSome_some]) z1
    exact ⟨p1.trans p3, (mkNNum_spec p1.ok.wf hp hi3).2.2⟩

/-- Shim's `internLevel`, as a run. -/
theorem internLevel_run_grB' : ∀ (u : Level) {s s' : σ} {h : Handle}, StateOK s →
    (internLevel u : AM σ Handle) s = .ok (h, s') →
    PStep s s' ∧ (IndCtx.store s').decodeL h = some u
  | .zero, s, s', h, hok, hrun => by
    unfold internLevel at hrun
    obtain ⟨p, hi⟩ := intern_run_grB' (v := .l .zero) hok trivial hrun
    exact ⟨p, (mkLZero_spec hok.wf hi).2.2⟩
  | .succ u, s, s', h, hok, hrun => by
    unfold internLevel at hrun
    obtain ⟨a, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, ha⟩ := internLevel_run_grB' u hok k1
    obtain ⟨p2, hi⟩ := intern_run_grB' (v := .l (.succ a)) p1.ok
      (by simp only [Store.KidsOK, ha, Option.isSome_some]) z1
    exact ⟨p1.trans p2, (mkLSucc_spec p1.ok.wf ha hi).2.2⟩
  | .max u v, s, s', h, hok, hrun => by
    unfold internLevel at hrun
    obtain ⟨a, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, ha⟩ := internLevel_run_grB' u hok k1
    obtain ⟨b, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hb⟩ := internLevel_run_grB' v p1.ok k2
    have ha2 := decodeL_ext p2.ext ha
    obtain ⟨p3, hi⟩ := intern_run_grB' (v := .l (.max a b)) p2.ok
      (by simp only [Store.KidsOK, ha2, hb, Option.isSome_some, and_self]) z2
    exact ⟨p1.trans (p2.trans p3), (mkLMax_spec p2.ok.wf ha2 hb hi).2.2⟩
  | .imax u v, s, s', h, hok, hrun => by
    unfold internLevel at hrun
    obtain ⟨a, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, ha⟩ := internLevel_run_grB' u hok k1
    obtain ⟨b, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hb⟩ := internLevel_run_grB' v p1.ok k2
    have ha2 := decodeL_ext p2.ext ha
    obtain ⟨p3, hi⟩ := intern_run_grB' (v := .l (.imax a b)) p2.ok
      (by simp only [Store.KidsOK, ha2, hb, Option.isSome_some, and_self]) z2
    exact ⟨p1.trans (p2.trans p3), (mkLIMax_spec p2.ok.wf ha2 hb hi).2.2⟩
  | .param n, s, s', h, hok, hrun => by
    unfold internLevel at hrun
    obtain ⟨a, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, ha⟩ := internName_run_grB' n hok k1
    obtain ⟨p2, hi⟩ := intern_run_grB' (v := .l (.param a)) p1.ok
      (by simp only [Store.KidsOK, ha, Option.isSome_some]) z1
    exact ⟨p1.trans p2, (mkLParam_spec p1.ok.wf ha hi).2.2⟩

theorem internLevelList_run_grB' : ∀ (us : List Level) {s s' : σ} {hs : List Handle}, StateOK s →
    (us.mapM internLevel : AM σ (List Handle)) s = .ok (hs, s') →
    PStep s s' ∧ (IndCtx.store s').decodeLList hs = some us
  | [], s, s', hs, hok, hrun => by
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | u :: us, s, s', hs, hok, hrun => by
    simp only [List.mapM_cons] at hrun
    obtain ⟨a, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, ha⟩ := internLevel_run_grB' u hok k1
    obtain ⟨as, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, has⟩ := internLevelList_run_grB' us p1.ok k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1.trans p2, ?_⟩
    simp only [Store.decodeLList, decodeL_ext p2.ext ha, has, opt2]

/-- Shim's `internLevels`, as a run. -/
theorem internLevels_run_grB' {us : List Level} {s s' : σ} {h : Handle} (hok : StateOK s)
    (hrun : (internLevels us : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeLs h = some us := by
  unfold internLevels at hrun
  obtain ⟨hs, s₁, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hd⟩ := internLevelList_run_grB' us hok k1
  have hk : (IndCtx.store s₁).KidsOK (.ls hs) := by
    have h0 := decodeLList_isSome (IndCtx.store s₁) hs
    rw [hd] at h0
    exact List.all_eq_true.mp h0.symm
  obtain ⟨p2, hi⟩ := intern_run_grB' (v := .ls hs) p1.ok hk z1
  exact ⟨p1.trans p2, (internLs_spec p1.ok.wf hd hi).2.2⟩

/-! ### The read-backs, as runs: read-only -/

theorem readNameM_run_grB' {s s' : σ} {h : Handle} {n : ConLeche.Name}
    (hrun : (readNameM h : AM σ ConLeche.Name) s = .ok (n, s')) :
    s' = s ∧ (IndCtx.store s).decodeN h = some n := by
  unfold readNameM at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_grB' h1
  subst s₁
  cases hd : (IndCtx.store s).decodeN h with
  | none => rw [hd] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some v => rw [hd] at h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, rfl⟩

theorem readLevelsM_run_grB' {s s' : σ} {h : Handle} {us : List Level}
    (hrun : (readLevelsM h : AM σ (List Level)) s = .ok (us, s')) :
    s' = s ∧ (IndCtx.store s).decodeLs h = some us := by
  unfold readLevelsM at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_grB' h1
  subst s₁
  cases hd : (IndCtx.store s).decodeLs h with
  | none => rw [hd] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some v => rw [hd] at h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, rfl⟩

theorem readExprM_run_grB' {s s' : σ} {h : Handle} {e : Expr}
    (hrun : (readExprM h : AM σ Expr) s = .ok (e, s')) :
    s' = s ∧ (IndCtx.store s).decodeE h = some e := by
  unfold readExprM at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_grB' h1
  subst s₁
  cases hd : (IndCtx.store s).decodeE h with
  | none => rw [hd] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some v => rw [hd] at h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, rfl⟩

theorem readNamesM_run_grB' : ∀ (ks : List Handle) {s s' : σ} {r : List ConLeche.Name},
    (ks.mapM readNameM : AM σ (List ConLeche.Name)) s = .ok (r, s') →
    s' = s ∧ denoteNList (IndCtx.store s) ks = some r
  | [], s, s', r, hrun => by
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩
  | k :: ks, s, s', r, hrun => by
    simp only [List.mapM_cons] at hrun
    obtain ⟨a, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨hs1, ha⟩ := readNameM_run_grB' k1
    subst s₁
    obtain ⟨as, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨hs2, has⟩ := readNamesM_run_grB' ks k2
    subst s₂
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    exact ⟨rfl, by simp only [denoteNList, ha, has]⟩

/-- con-ron `instLPFast_cstep` (at the pure grade): the model's `instLPFast` reads the names, the
levels and the term back and interns con-leche's `instantiateLevelParams`. -/
theorem instLPFast_run_grB' {fuel : Nat} {ks : List Handle} {us e : Handle} {s s' : σ}
    {r : Handle} {ksP : List ConLeche.Name} {usP : List Level} {eP : Expr} (hok : StateOK s)
    (hks : denoteNList (IndCtx.store s) ks = some ksP)
    (hus : (IndCtx.store s).decodeLs us = some usP) (he : (IndCtx.store s).decodeE e = some eP)
    (hrun : (instLPFast fuel ks us e : AM σ Handle) s = .ok (r, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE r = some (eP.instantiateLevelParams ksP usP) := by
  exact instLPFast_run_nt hok hks hus he hrun

theorem instLPFast_cstep_grB' {P env : Env} {fe : EnvV} {fuel : Nat} {ks : List Handle}
    {us e : Handle} {s s' : σ} {r : Handle} {ksP : List ConLeche.Name} {usP : List Level}
    {eP : Expr} (hok : CheckOK P env fe s)
    (hks : denoteNList (IndCtx.store s) ks = some ksP)
    (hus : (IndCtx.store s).decodeLs us = some usP) (he : (IndCtx.store s).decodeE e = some eP)
    (hrun : (instLPFast fuel ks us e : AM σ Handle) s = .ok (r, s')) :
    CoreStep P env fe s s' ∧
      (IndCtx.store s').decodeE r = some (eP.instantiateLevelParams ksP usP) := by
  obtain ⟨p, h⟩ := instLPFast_run_grB' hok.state hks hus he hrun
  exact ⟨p.toCore hok, h⟩

theorem CheckOK.of_kok_grB' {P env : Env} {fe : EnvV} {s s' : σ} (hok : CheckOK P env fe s)
    (hk : KOK P env fe s') (hx : (IndCtx.store s).Ext (IndCtx.store s')) :
    CoreStep P env fe s s' :=
  ⟨⟨⟨(hI (σ := σ)).wf hk, (hI (σ := σ)).ctx hk⟩, hk, hok.ext⟩, hx⟩

theorem whnf_crun_grB' {P env : Env} {fe : EnvV} (henv : EnvWF env) {s s' : σ} {d : Nat}
    {mode : CheckMode} {fuel : Nat} {h r : Handle} {e : Expr} (hok : CheckOK P env fe s)
    (hd : (IndCtx.store s).decodeE h = some e) (hws : Expr.WScoped d e)
    (hrun : (Ind.whnf mode fe fuel d h : AM σ Handle) s = .ok (r, s')) :
    CoreStep P env fe s s' ∧ ∃ v, (IndCtx.store s').decodeE r = some v ∧ Expr.WScoped d v ∧
      FOk ((pureOps .verified).whnf env d e) v := by
  obtain ⟨hk, hx, v, hv, hwv, hF⟩ := (hI (σ := σ)).whnf henv hok.kok hd hws hrun
  exact ⟨hok.of_kok_grB' hk hx, v, hv, hwv, hF⟩

theorem infer_crun_grB' {P env : Env} {fe : EnvV} (henv : EnvWF env) {s s' : σ} {d : Nat}
    {mode : CheckMode} {fuel : Nat} {h r : Handle} {e : Expr} (hok : CheckOK P env fe s)
    (hd : (IndCtx.store s).decodeE h = some e) (hws : Expr.WScoped d e)
    (hrun : (Ind.inferTypeCore mode fe fuel d h : AM σ Handle) s = .ok (r, s')) :
    CoreStep P env fe s s' ∧ ∃ v, (IndCtx.store s').decodeE r = some v ∧ Expr.WScoped d v ∧
      FOk ((pureOps .verified).inferType env d e) v := by
  obtain ⟨hk, hx, v, hv, hwv, hF⟩ := (hI (σ := σ)).infer henv hok.kok hd hws hrun
  exact ⟨hok.of_kok_grB' hk hx, v, hv, hwv, hF⟩

theorem ensureSort_crun_grB' {P env : Env} {fe : EnvV} (henv : EnvWF env) {s s' : σ} {d : Nat}
    {mode : CheckMode} {fuel : Nat} {h r : Handle} {e : Expr} (hok : CheckOK P env fe s)
    (hd : (IndCtx.store s).decodeE h = some e) (hws : Expr.WScoped d e)
    (hrun : (Ind.ensureSortCore mode fe fuel d h : AM σ Handle) s = .ok (r, s')) :
    CoreStep P env fe s s' ∧ ∃ u, (IndCtx.store s').decodeL r = some u ∧
      FOk ((pureOps .verified).ensureSort env d e) u := by
  obtain ⟨hk, hx, u, hu, hF⟩ := (hI (σ := σ)).ensureSort henv hok.kok hd hws hrun
  exact ⟨hok.of_kok_grB' hk hx, u, hu, hF⟩

theorem defeq_crun_grB' {P env : Env} {fe : EnvV} (henv : EnvWF env) {s s' : σ} {d : Nat}
    {mode : CheckMode} {fuel : Nat} {a b : Handle} {ea eb : Expr} {x : Bool}
    (hok : CheckOK P env fe s)
    (ha : (IndCtx.store s).decodeE a = some ea) (hb : (IndCtx.store s).decodeE b = some eb)
    (hwa : Expr.WScoped d ea) (hwb : Expr.WScoped d eb)
    (hrun : (Ind.isDefEqCore mode fe fuel d a b : AM σ Bool) s = .ok (x, s')) :
    CoreStep P env fe s s' ∧ FOk ((pureOps .verified).isDefEq env d ea eb) x := by
  obtain ⟨hk, hx, hF⟩ := (hI (σ := σ)).defeq henv hok.kok ha hb hwa hwb hrun
  exact ⟨hok.of_kok_grB' hk hx, hF⟩

theorem lvlEq?_crun_grB' {P env : Env} {fe : EnvV} {s s' : σ} {u v : Handle} {lu lv : Level}
    {r : Option Bool} (hok : CheckOK P env fe s)
    (hu : (IndCtx.store s).decodeL u = some lu) (hv : (IndCtx.store s).decodeL v = some lv)
    (hrun : (Ind.lvlEq? u v : AM σ (Option Bool)) s = .ok (r, s')) :
    CoreStep P env fe s s' ∧ r = some (Level.isEquiv lu lv) := by
  obtain ⟨hk, hx, hr⟩ := (hI (σ := σ)).isEquivL hok.kok hu hv hrun
  exact ⟨hok.of_kok_grB' hk hx, hr⟩

/-! ### `piResult`, `formerResSort`, `formerDefHeaded` (con-ron `Core.formerDefHeaded_spec`) -/

theorem piResult_run_grB' : ∀ (fuel : Nat) {s s' : σ} {h r : Handle} {e : Expr}, StateOK s →
    (IndCtx.store s).decodeE h = some e → (Ind.piResult fuel h : AM σ Handle) s = .ok (r, s') →
    s' = s ∧ (IndCtx.store s).decodeE r = some e.piResult := by
  intro fuel
  induction fuel with
  | zero => intro s s' h r e _ _ hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro s s' h r e hok hd hrun
    rw [Ind.piResult] at hrun
    obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_run_grB' hok.wf hd h1
    cases e with
    | forallE et eb =>
      obtain ⟨ty, b, hv, -, -, -, hb⟩ := decodeE_forallE_inv hd
      rw [ite_eq_left (by rfl)] at h2
      obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨rfl, rfl⟩ := viewBind_run_grB' hv h3
      rw [Expr.piResult]
      exact ih hok hb h4
    | _ =>
      rw [ite_eq_right (by simp only [exprTag_grB']; decide)] at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨rfl, hd⟩

theorem formerResSortSh_run_grB' {s s' : σ} {h : Handle} {e : Expr}
    {r : Option Handle} (hok : StateOK s) (hd : (IndCtx.store s).decodeE h = some e)
    (hrun : (Ind.formerResSortSh h : AM σ (Option Handle)) s = .ok (r, s')) :
    s' = s ∧ (r.isSome = (ConLeche.formerResSort e).isSome) ∧
      ∀ u, r = some u → ∃ l, ConLeche.formerResSort e = some l ∧
        (IndCtx.store s).decodeL u = some l := by
  unfold Ind.formerResSortSh at hrun
  obtain ⟨pr, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hpr⟩ := piResult_run_grB' _ hok hd h1
  subst s₁
  obtain ⟨t, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨hs2, rfl⟩ := tagOf_run_grB' hok.wf hpr h3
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
    rw [ite_eq_right (by simp only [exprTag_grB']; decide)] at h4
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨rfl, rfl, fun u hu => nomatch hu⟩

theorem formerDefHeaded_run_grB' {s s' : σ} {cv : CValH} {cvP : ConstantVal} {r : Bool}
    (hok : StateOK s) (hcv : Store.decCV (IndCtx.store s) cv = some cvP)
    (hrun : (Ind.formerDefHeaded cv : AM σ Bool) s = .ok (r, s')) :
    s' = s ∧ r = ConLeche.formerDefHeaded cvP := by
  obtain ⟨-, -, hty⟩ := decCV_inv_grB' hcv
  unfold Ind.formerDefHeaded at hrun
  obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hsome, -⟩ := formerResSortSh_run_grB' hok hty h1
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

end CoreRunsGRB

theorem ovl_find_bind_grB' {st : Store} (hwf : st.WF) {n : Handle} {N : ConLeche.Name}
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
    | false => exact ovl_find_bind_grB' hwf hN hcs

theorem EnvOKV.of_base_grB' {st : Store} {V : EnvV} {P env : Env} (hwf : st.WF)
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
    have hov := ovl_find_bind_grB' hwf hN hos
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

/-- **`EnvOKV` along a store's growth**, given the core's invariant at the new state at a view of
the same table (the model's name words may move; the table's `EnvOK` pins its lookups). -/
theorem EnvOKV.mono_kok_grB' {st : Store} {s' : σ} {fe : EnvV} {env : Env} (h : EnvOKV st fe env)
    (hok : StateOK s') (hx : Store.Ext st (IndCtx.store s'))
    {P env₀ : Env} {fe₀ : EnvV} (hk : KOK P env₀ fe₀ s') (hb : fe₀.base = fe.base) :
    EnvOKV (IndCtx.store s') fe env :=
  EnvOKV.of_base_grB' hok.wf (hb ▸ (hI (σ := σ)).base hk) (EnvV.decode_ext hx h.decode)
    (fun k => decodeN_ext hx (h.wk k))

/-- The rule-less recursors consed onto an extension of the prefix, each fresh in the prefix, keep
the extension (`Kept.EnvExtT` across a cons of a fresh constant). -/
theorem EnvExt.cons_grB' {P env : Env} (h : Kept.EnvExtT P env) {c : ConstantInfo}
    (hc : P.find? c.name = none) : Kept.EnvExtT P ⟨c :: env.consts, env.tables⟩ := by
  refine ⟨fun n ci hf => ?_, fun T hT => ?_, h.facts⟩
  · have h1 := h.find n ci hf
    rw [Env.find?_cons]
    split
    · next heq => rw [heq, hf] at hc; exact nomatch hc
    · exact h1
  · have hne : ¬ c.name = T := fun heq => by rw [heq] at hc; rw [hc] at hT; exact nomatch hT
    have hfT : Env.find? ⟨c :: env.consts, env.tables⟩ T = env.find? T := by
      rw [Env.find?_cons, if_neg hne]
    rw [← h.table T hT]
    unfold Env.findTable?
    rw [hfT]

theorem envExt_consBlockRecsBare_grB' (pP : ConLeche.BlockShape) {P : Env} :
    ∀ (m : Nat) (L : List (ConstantVal × Nat)) (env : Env),
      Kept.EnvExtT P env → (∀ t ∈ L, P.find? t.1.name = none) →
      Kept.EnvExtT P (consBlockRecsBare pP m L env)
  | _, [], env, h, _ => by simp only [consBlockRecsBare]; exact h
  | m, (cv, k) :: rest, env, h, hf => by
    simp only [consBlockRecsBare]
    exact envExt_consBlockRecsBare_grB' pP (m + 1) rest _
      (EnvExt.cons_grB' h (c := .recInfo cv (pP.majorIdxAt m) (pP.rulePrefixAt m) false [])
        (hf (cv, k) List.mem_cons_self))
      (fun t ht => hf t (List.mem_cons_of_mem _ ht))

theorem classFeR_go_base_grB' (p : Ind.BlockShape) :
    ∀ (m : Nat) (l : List (CValH × Nat)) (fe : EnvV) (prevs : List (Handle × Option CInfoH)),
      (Ind.classFeR.go p m l fe prevs).1.base = fe.base
  | _, [], fe, prevs => rfl
  | m, (cv, _) :: rest, fe, prevs => by
    simp only [Ind.classFeR.go]
    exact classFeR_go_base_grB' p (m + 1) rest _ _

section SIGRB

theorem getStore_bind_siB' {α : Type} (f : Store → AM σ α) (s : σ) :
    ((Ind.getStore : AM σ Store) >>= f) s = f (IndCtx.store s) s := rfl

theorem view_run_siB' {s s' : σ} {h : Handle} {v : NodeE}
    (hrun : Ind.view h s = .ok (v, s')) : s' = s ∧ (IndCtx.store s).viewE? h = some v := by
  unfold Ind.view at hrun
  rw [getStore_bind_siB'] at hrun
  cases hw : (IndCtx.store s).viewE? h with
  | none => rw [hw] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some w =>
    rw [hw] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

/-- con-ron `fvarTypeD_run`, on our model. -/
theorem fvarTypeD_run_siB' {s₀ s' : σ} {h r : Handle} {hP : Expr}
    (hok : StateOK s₀) (hd : Store.decodeE (IndCtx.store s₀) h = some hP)
    (hrun : Ind.fvarTypeD h s₀ = .ok (r, s')) :
    s' = s₀ ∧ Store.decodeE (IndCtx.store s₀) r = some hP.fvarTypeD := by
  unfold Ind.fvarTypeD at hrun
  obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
  unfold Ind.tagOf at k1
  rw [getStore_bind_siB'] at k1
  have hdv := fun {w : NodeE} (hw : (IndCtx.store s₀).viewE? h = some w) =>
    ConLecheX86.Link.decodeE_of_view hok.wf hw
  cases hw : (IndCtx.store s₀).viewE? h with
  | none => rw [hw] at k1; exact absurd k1 (fun h => AM.fail_ok h)
  | some w =>
    rw [hw] at k1
    have hd' := hdv hw
    rw [hd] at hd'
    cases w <;> dsimp only at hd'
    case fvar i ty =>
      obtain ⟨rfl, hs1⟩ := AM.pure_ok k1
      rw [hs1, ite_eq_left (by decide)] at z1
      obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
      unfold Ind.viewFVarTy at k2
      rw [getStore_bind_siB', hw] at k2
      obtain ⟨rfl, hs2⟩ := AM.pure_ok k2
      rw [hs2] at z2
      obtain ⟨rfl, hs3⟩ := AM.pure_ok z2
      refine ⟨hs3, ?_⟩
      cases hT : Store.decodeE (IndCtx.store s₀) r with
      | none => rw [hT] at hd'; exact nomatch hd'
      | some T =>
        rw [hT] at hd'
        simp only [Option.map_some, Option.some.injEq] at hd'
        subst hd'
        rfl
    all_goals
      obtain ⟨rfl, hs1⟩ := AM.pure_ok k1
      rw [hs1, ite_eq_right (by decide)] at z1
      obtain ⟨rfl, hs2⟩ := AM.pure_ok z1
      refine ⟨hs2, ?_⟩
      rw [hd]
      cases hP with
      | fvar idx T =>
        obtain ⟨_, ty', -, hv', -⟩ := ConLecheX86.Link.decodeE_fvar_inv hd
        rw [hw] at hv'; exact nomatch hv'
      | _ => rfl

/-! ### The list denotations -/

/-- con-ron `denoteEList_ext`. -/
theorem denoteEList_ext_siB' {st st' : Store} (hx : Store.Ext st st') :
    ∀ (hs : List Handle) (es : List Expr), denoteEList st hs = some es → denoteEList st' hs = some es
  | [], es, h => h
  | a :: hs, es, h => by
    simp only [denoteEList] at h ⊢
    cases ha : Store.decodeE st a with
    | none => rw [ha] at h; exact nomatch h
    | some x =>
      cases hr : denoteEList st hs with
      | none => rw [ha, hr] at h; exact nomatch h
      | some xs =>
        rw [ha, hr] at h
        rw [ConLecheX86.Link.decodeE_ext hx ha, denoteEList_ext_siB' hx hs xs hr]
        exact h

/-- con-ron `ExprOps.denoteEList_getElem?`. -/
theorem denoteEList_getElem?_siB' {st : Store} :
    ∀ (hs : List Handle) (es : List Expr), denoteEList st hs = some es →
      ∀ (j : Nat) (a : Handle), hs[j]? = some a → ∃ aP, es[j]? = some aP ∧ st.decodeE a = some aP
  | [], _, _, j, a, h => by simp at h
  | b :: hs, es, hd, j, a, h => by
    simp only [denoteEList] at hd
    cases hb : Store.decodeE st b with
    | none => rw [hb] at hd; exact nomatch hd
    | some x =>
      cases hr : denoteEList st hs with
      | none => rw [hb, hr] at hd; exact nomatch hd
      | some xs =>
        rw [hb, hr] at hd
        obtain rfl := (Option.some.inj hd).symm
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢
          subst h; exact ⟨x, rfl, hb⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at h ⊢
          exact denoteEList_getElem?_siB' hs xs hr j a h

/-- con-ron `denoteEList_length`. -/
theorem denoteEList_length_siB' {st : Store} :
    ∀ (hs : List Handle) (es : List Expr), denoteEList st hs = some es → es.length = hs.length
  | [], es, h => by simp only [denoteEList, Option.some.injEq] at h; subst h; rfl
  | b :: hs, es, hd => by
    simp only [denoteEList] at hd
    cases hb : Store.decodeE st b with
    | none => rw [hb] at hd; exact nomatch hd
    | some x =>
      cases hr : denoteEList st hs with
      | none => rw [hb, hr] at hd; exact nomatch hd
      | some xs =>
        rw [hb, hr] at hd
        obtain rfl := (Option.some.inj hd).symm
        simp only [List.length_cons, denoteEList_length_siB' hs xs hr]

/-! ### Interning a name that is already in the store -/

/-- An intern of a node the store already holds answers its handle and leaves the store as it was. -/
theorem intern_found_siB' {s s' : σ} {v : Node} {h r : Handle}
    (hok : StateOK s) (hn : (IndCtx.store s).node? h = some v)
    (hrun : Ind.intern v s = .ok (r, s')) :
    r = h ∧ PStep s s' ∧ IndCtx.store s' = IndCtx.store s := by
  have hidx : (IndCtx.store s).index[v]? = some h := (hok.wf.index v h).mpr hn
  have hi : (IndCtx.store s).intern v = some (h, IndCtx.store s) := by
    unfold Store.intern; rw [hidx]
  unfold Ind.intern at hrun
  rw [getStore_bind_siB', hi] at hrun
  obtain ⟨u, s1, k1, z1⟩ := AM.bind_ok hrun
  unfold Ind.setStore at k1
  have hs1 : s1 = IndCtx.setStore s (IndCtx.store s) := AM.modify_ok k1
  obtain ⟨rfl, hs2⟩ := AM.pure_ok z1
  subst hs2 hs1
  have hst : IndCtx.store (IndCtx.setStore s (IndCtx.store s)) = IndCtx.store s :=
    (hI (σ := σ)).store_set _ _
  refine ⟨rfl, ⟨⟨by rw [hst]; exact hok.wf, by rw [hst]; exact hok.ctx⟩, by rw [hst]; exact Store.Ext.refl _,
    fun P env V hk => ?_⟩, hst⟩
  exact (hI (σ := σ)).grow hk (Kept.Grows.refl _) hok.wf

/-- `internName` at a name the store already holds (every well-known name, `WkOK`): its handle, and
the store as it was. -/
theorem internName_found_siB' : ∀ (n : Name) {s s' : σ} {h r : Handle},
    StateOK s → (IndCtx.store s).decodeN h = some n →
    Ind.internName n s = .ok (r, s') → r = h ∧ PStep s s' ∧ IndCtx.store s' = IndCtx.store s
  | .anonymous, s, s', h, r, hok, hd, hrun => by
    have hv := ConLecheX86.Link.decodeN_inv hd
    rw [Ind.internName] at hrun
    exact intern_found_siB' hok (ConLecheX86.Link.node?_of_viewN hv) hrun
  | .str pre x, s, s', h, r, hok, hd, hrun => by
    obtain ⟨ph, xh, hv, -, -, hp, hx⟩ := ConLecheX86.Link.decodeN_inv hd
    rw [Ind.internName] at hrun
    obtain ⟨p, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨hpe, p1, e1⟩ := internName_found_siB' pre hok hp k1
    obtain ⟨sh, s2, k2, z2⟩ := AM.bind_ok z1
    have hx1 : (IndCtx.store s1).viewS? xh = some x := by rw [e1]; exact hx
    obtain ⟨hse, p2, e2⟩ := intern_found_siB' p1.ok (ConLecheX86.Link.node?_of_viewS hx1) k2
    have hv2 : (IndCtx.store s2).viewN? h = some (.str p sh) := by rw [e2, e1, hpe, hse]; exact hv
    obtain ⟨rfl, p3, e3⟩ := intern_found_siB' p2.ok (ConLecheX86.Link.node?_of_viewN hv2) z2
    exact ⟨rfl, p1.trans (p2.trans p3), by rw [e3, e2, e1]⟩
  | .num pre k, s, s', h, r, hok, hd, hrun => by
    obtain ⟨ph, hv, -, hp⟩ := ConLecheX86.Link.decodeN_inv hd
    rw [Ind.internName] at hrun
    obtain ⟨p, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨hpe, p1, e1⟩ := internName_found_siB' pre hok hp k1
    have hv2 : (IndCtx.store s1).viewN? h = some (.num p k) := by rw [e1, hpe]; exact hv
    obtain ⟨rfl, p3, e3⟩ := intern_found_siB' p1.ok (ConLecheX86.Link.node?_of_viewN hv2) z1
    exact ⟨rfl, p1.trans p3, by rw [e3, e1]⟩

/-- An expression node's decode, by the node's kind (M1's `decodeE_of_view`, taken apart). -/
theorem decodeE_view_siB' {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} {e : Expr}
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

/-- con-ron `ExprOps.hasFvarFast_spec`, in run form: M1's header bit (`hasFV_spec`). -/
theorem hasFvarFast_run_siB' {fuel : Nat} {s s' : σ} {e : Handle} {eP : Expr} {b : Bool}
    (hok : StateOK s) (hd : (IndCtx.store s).decodeE e = some eP)
    (hrun : Ind.hasFvarFast fuel e s = .ok (b, s')) : s' = s ∧ b = eP.hasFvar := by
  unfold Ind.hasFvarFast at hrun
  rw [getStore_bind_siB'] at hrun
  cases hv : (IndCtx.store s).viewE? e with
  | none => rw [hv] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some w =>
    rw [hv] at hrun
    obtain ⟨hb, hs⟩ := AM.pure_ok hrun
    exact ⟨hs, by rw [hb]; exact ConLecheX86.Link.hasFV_spec hok.wf hd⟩

/-- A walk's memo: every entry is the walk's value `F` on the term its handle decodes to. -/
def MemoOK_siB' {β : Type} (F : Expr → β) (st : Store) (memo : Std.HashMap Handle β) : Prop :=
  ∀ h r, memo[h]? = some r → ∃ e, st.decodeE h = some e ∧ r = F e

theorem MemoOK_siB'.empty {β : Type} (F : Expr → β) (st : Store) : MemoOK_siB' F st ∅ := by
  intro h r hr; simp at hr

theorem MemoOK_siB'.insert {β : Type} {F : Expr → β} {st : Store} {memo : Std.HashMap Handle β}
    {h : Handle} {e : Expr} {r : β} (hm : MemoOK_siB' F st memo) (hd : st.decodeE h = some e)
    (hr : r = F e) : MemoOK_siB' F st (memo.insert h r) := by
  intro x y hx
  rw [Std.HashMap.getElem?_insert] at hx
  split at hx
  · rename_i hhx
    have : h = x := by simpa using hhx
    subst this
    exact ⟨e, hd, by rw [← hr]; exact (Option.some.inj hx).symm⟩
  · exact hm x y hx

theorem MemoOK_siB'.hit {β : Type} {F : Expr → β} {st : Store} {memo : Std.HashMap Handle β}
    {h : Handle} {e : Expr} {r : β} (hm : MemoOK_siB' F st memo) (hd : st.decodeE h = some e)
    (hh : memo[h]? = some r) : r = F e := by
  obtain ⟨e', hd', hr⟩ := hm h r hh
  rw [hd] at hd'; obtain rfl := Option.some.inj hd'
  exact hr

/-- con-ron's `bvarBoundMemo` walk (`bvarBoundGoSh`), in run form: the exact `Expr.bvarBound`. -/
theorem bvarBoundGoSh_run_siB' {s : σ} (hok : StateOK s) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Nat) (h : Handle) (e : Expr) (s' : σ) (r : Nat)
      (memo' : Std.HashMap Handle Nat),
      MemoOK_siB' Expr.bvarBound (IndCtx.store s) memo → (IndCtx.store s).decodeE h = some e →
      Ind.bvarBoundGoSh memo fuel h s = .ok ((r, memo'), s') →
      s' = s ∧ r = e.bvarBound ∧ MemoOK_siB' Expr.bvarBound (IndCtx.store s) memo'
  | 0, memo, h, e, s', r, memo', _, _, hrun => by
    simp only [Ind.bvarBoundGoSh] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | fuel + 1, memo, h, e, s', r, memo', hm, hd, hrun => by
    simp only [Ind.bvarBoundGoSh] at hrun
    cases hmh : memo[h]? with
    | some r0 =>
      rw [hmh] at hrun
      obtain ⟨hr, hs⟩ := AM.pure_ok hrun
      have hr0 := MemoOK_siB'.hit hm hd hmh
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨hs, hr0, hm⟩
    | none =>
      rw [hmh] at hrun
      obtain ⟨v, s0, kv, zv⟩ := AM.bind_ok hrun
      obtain ⟨hs0, hv⟩ := view_run_siB' kv
      rw [hs0] at zv
      have hsh := decodeE_view_siB' hok.wf hv hd
      have fin : ∀ (X : AM σ (Nat × Std.HashMap Handle Nat)),
          (∀ p s1, X s = .ok (p, s1) → s1 = s ∧ p.1 = e.bvarBound ∧ MemoOK_siB' Expr.bvarBound (IndCtx.store s) p.2) →
          (X >>= fun p => pure (p.1, p.2.insert h p.1)) s = .ok ((r, memo'), s') →
          s' = s ∧ r = e.bvarBound ∧ MemoOK_siB' Expr.bvarBound (IndCtx.store s) memo' := by
        intro X hX hrun'
        obtain ⟨p, s1, k1, z1⟩ := AM.bind_ok hrun'
        obtain ⟨hs1, hp1, hmp⟩ := hX p s1 k1
        rw [hs1] at z1
        obtain ⟨hr, hs⟩ := AM.pure_ok z1
        simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨hs, hp1, MemoOK_siB'.insert hmp hd hp1⟩
      cases v <;> dsimp only at hsh zv
      case bvar i =>
        refine fin _ (fun p s1 zv => ?_) zv
        subst hsh; obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case fvar idx ty =>
        refine fin _ (fun p s1 zv => ?_) zv
        obtain ⟨T, -, rfl⟩ := hsh; obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case sort u =>
        refine fin _ (fun p s1 zv => ?_) zv
        obtain ⟨T, -, rfl⟩ := hsh; obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case const n us =>
        refine fin _ (fun p s1 zv => ?_) zv
        obtain ⟨N, U, -, -, rfl⟩ := hsh; obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case natLit n =>
        refine fin _ (fun p s1 zv => ?_) zv
        subst hsh; obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case strLit x =>
        refine fin _ (fun p s1 zv => ?_) zv
        obtain ⟨T, -, rfl⟩ := hsh; obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case app f a =>
        obtain ⟨F, A, hF, hA, rfl⟩ := hsh
        obtain ⟨⟨rf, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hrf, hm1⟩ := bvarBoundGoSh_run_siB' hok fuel memo f F t1 rf m1 hm hF g1
        rw [ht1] at y1
        obtain ⟨⟨ra, m2⟩, t2, g2, y2⟩ := AM.bind_ok y1
        obtain ⟨ht2, hra, hm2⟩ := bvarBoundGoSh_run_siB' hok fuel m1 a A t2 ra m2 hm1 hA g2
        rw [ht2] at y2
        refine fin _ (fun p s1 y3 => ?_) y2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok y3
        exact ⟨rfl, by simp only [Expr.bvarBound, hrf, hra], hm2⟩
      case lam ty b =>
        obtain ⟨F, A, hF, hA, rfl⟩ := hsh
        obtain ⟨⟨rf, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hrf, hm1⟩ := bvarBoundGoSh_run_siB' hok fuel memo ty F t1 rf m1 hm hF g1
        rw [ht1] at y1
        obtain ⟨⟨ra, m2⟩, t2, g2, y2⟩ := AM.bind_ok y1
        obtain ⟨ht2, hra, hm2⟩ := bvarBoundGoSh_run_siB' hok fuel m1 b A t2 ra m2 hm1 hA g2
        rw [ht2] at y2
        refine fin _ (fun p s1 y3 => ?_) y2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok y3
        exact ⟨rfl, by simp only [Expr.bvarBound, hrf, hra], hm2⟩
      case forallE ty b =>
        obtain ⟨F, A, hF, hA, rfl⟩ := hsh
        obtain ⟨⟨rf, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hrf, hm1⟩ := bvarBoundGoSh_run_siB' hok fuel memo ty F t1 rf m1 hm hF g1
        rw [ht1] at y1
        obtain ⟨⟨ra, m2⟩, t2, g2, y2⟩ := AM.bind_ok y1
        obtain ⟨ht2, hra, hm2⟩ := bvarBoundGoSh_run_siB' hok fuel m1 b A t2 ra m2 hm1 hA g2
        rw [ht2] at y2
        refine fin _ (fun p s1 y3 => ?_) y2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok y3
        exact ⟨rfl, by simp only [Expr.bvarBound, hrf, hra], hm2⟩
      case letE ty w b =>
        obtain ⟨T, W, B, hT, hW, hB, rfl⟩ := hsh
        obtain ⟨⟨rt, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hrt, hm1⟩ := bvarBoundGoSh_run_siB' hok fuel memo ty T t1 rt m1 hm hT g1
        rw [ht1] at y1
        obtain ⟨⟨rv, m2⟩, t2, g2, y2⟩ := AM.bind_ok y1
        obtain ⟨ht2, hrv, hm2⟩ := bvarBoundGoSh_run_siB' hok fuel m1 w W t2 rv m2 hm1 hW g2
        rw [ht2] at y2
        obtain ⟨⟨rb, m3⟩, t3, g3, y3⟩ := AM.bind_ok y2
        obtain ⟨ht3, hrb, hm3⟩ := bvarBoundGoSh_run_siB' hok fuel m2 b B t3 rb m3 hm2 hB g3
        rw [ht3] at y3
        refine fin _ (fun p s1 y4 => ?_) y3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok y4
        exact ⟨rfl, by simp only [Expr.bvarBound, hrt, hrv, hrb], hm3⟩
      case proj sn i x =>
        obtain ⟨N, X, -, hX, rfl⟩ := hsh
        refine fin _ (fun p s1 zv => ?_) zv
        obtain ⟨ht1, hrx, hm1⟩ := bvarBoundGoSh_run_siB' hok fuel memo x X s1 p.1 p.2 hm hX zv
        exact ⟨ht1, by rw [hrx]; rfl, hm1⟩

/-- con-ron `bvarB` in run form: M1's header field, or the walk on the saturated branch; both are
`Expr.bvarBound` (`lbr_spec`). -/
theorem bvarB_run_siB' {fuel : Nat} {s s' : σ} {e : Handle} {eP : Expr} {r : Nat}
    (hok : StateOK s) (hd : (IndCtx.store s).decodeE e = some eP)
    (hrun : Ind.bvarB fuel e s = .ok (r, s')) : s' = s ∧ r = eP.bvarBound := by
  unfold Ind.bvarB at hrun
  rw [getStore_bind_siB'] at hrun
  cases hv : (IndCtx.store s).viewE? e with
  | none => rw [hv] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some w =>
    rw [hv] at hrun
    dsimp only at hrun
    obtain ⟨-, hlt⟩ := ConLecheX86.Link.lbr_spec hok.wf hd
    by_cases hsat : ((IndCtx.store s).lbr e == satLbr) = true
    · rw [ite_eq_left hsat] at hrun
      obtain ⟨⟨r0, m⟩, s1, k1, z1⟩ := AM.bind_ok hrun
      obtain ⟨hs1, hr0, -⟩ :=
        bvarBoundGoSh_run_siB' hok fuel ∅ e eP s1 r0 m (MemoOK_siB'.empty _ _) hd k1
      rw [hs1] at z1
      obtain ⟨hr, hs⟩ := AM.pure_ok z1
      exact ⟨hs, by rw [hr]; exact hr0⟩
    · rw [ite_eq_right hsat] at hrun
      obtain ⟨hr, hs⟩ := AM.pure_ok hrun
      have hne : (IndCtx.store s).lbr e ≠ satLbr := by simpa using hsat
      have hle := (ConLecheX86.Link.lbr_spec hok.wf hd).1
      exact ⟨hs, by rw [hr]; exact hlt (by omega)⟩

/-- con-ron `ExprOps.looseBVarsBoundedFast_spec`, in run form. -/
theorem looseBVarsBoundedFast_run_siB' {fuel k : Nat} {s s' : σ} {e : Handle} {eP : Expr} {b : Bool}
    (hok : StateOK s) (hd : (IndCtx.store s).decodeE e = some eP)
    (hrun : Ind.looseBVarsBoundedFast fuel k e s = .ok (b, s')) :
    s' = s ∧ b = eP.looseBVarsBounded k := by
  unfold Ind.looseBVarsBoundedFast at hrun
  obtain ⟨r, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hr⟩ := bvarB_run_siB' hok hd k1
  rw [hs1] at z1
  obtain ⟨hb, hs⟩ := AM.pure_ok z1
  refine ⟨hs, ?_⟩
  rw [hb, hr, Bool.eq_iff_iff, decide_eq_true_iff, Expr.looseBVarsBounded_iff]

theorem readNameM_run_siB' {s s' : σ} {h : Handle} {n : Name}
    (hrun : Ind.readNameM h s = .ok (n, s')) : s' = s ∧ (IndCtx.store s).decodeN h = some n := by
  unfold Ind.readNameM at hrun
  rw [getStore_bind_siB'] at hrun
  cases hv : (IndCtx.store s).decodeN h with
  | none => rw [hv] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, hs⟩ := AM.pure_ok hrun
    exact ⟨hs, rfl⟩

theorem readLevelM_run_siB' {s s' : σ} {h : Handle} {u : Level}
    (hrun : Ind.readLevelM h s = .ok (u, s')) : s' = s ∧ (IndCtx.store s).decodeL h = some u := by
  unfold Ind.readLevelM at hrun
  rw [getStore_bind_siB'] at hrun
  cases hv : (IndCtx.store s).decodeL h with
  | none => rw [hv] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, hs⟩ := AM.pure_ok hrun
    exact ⟨hs, rfl⟩

theorem readLevelsM_run_siB' {s s' : σ} {h : Handle} {us : List Level}
    (hrun : Ind.readLevelsM h s = .ok (us, s')) :
    s' = s ∧ (IndCtx.store s).decodeLs h = some us := by
  unfold Ind.readLevelsM at hrun
  rw [getStore_bind_siB'] at hrun
  cases hv : (IndCtx.store s).decodeLs h with
  | none => rw [hv] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, hs⟩ := AM.pure_ok hrun
    exact ⟨hs, rfl⟩

/-- The level parameters read back, name by name. -/
theorem readNames_run_siB' {s : σ} :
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
        obtain ⟨hs1, hn⟩ := readNameM_run_siB' k1
        rw [hs1] at z1
        obtain ⟨ns, s2, k2, z2⟩ := AM.bind_ok z1
        obtain ⟨hs2, hns⟩ := readNames_run_siB' lps xs s2 ns hr k2
        rw [hs2] at z2
        obtain ⟨hk, hs⟩ := AM.pure_ok z2
        rw [ha] at hn
        obtain rfl := Option.some.inj hn
        exact ⟨hs, by rw [hk, hns]⟩

theorem alpdGoSh_run_siB' {s : σ} (hok : StateOK s) (ps : List Name) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Bool) (h : Handle) (e : Expr) (s' : σ) (r : Bool)
      (memo' : Std.HashMap Handle Bool),
      MemoOK_siB' (Expr.allLevelParamsDefined ps) (IndCtx.store s) memo →
      (IndCtx.store s).decodeE h = some e →
      Ind.allLevelParamsDefinedGoSh ps memo fuel h s = .ok ((r, memo'), s') →
      s' = s ∧ r = e.allLevelParamsDefined ps ∧
        MemoOK_siB' (Expr.allLevelParamsDefined ps) (IndCtx.store s) memo'
  | 0, memo, h, e, s', r, memo', _, _, hrun => by
    simp only [Ind.allLevelParamsDefinedGoSh] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | fuel + 1, memo, h, e, s', r, memo', hm, hd, hrun => by
    rw [Ind.allLevelParamsDefinedGoSh] at hrun
    cases hmh : memo[h]? with
    | some r0 =>
      rw [hmh] at hrun
      obtain ⟨hr, hs⟩ := AM.pure_ok hrun
      have hr0 := MemoOK_siB'.hit hm hd hmh
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨hs, hr0, hm⟩
    | none =>
      rw [hmh] at hrun
      obtain ⟨v, s0, kv, zv⟩ := AM.bind_ok hrun
      obtain ⟨hs0, hv⟩ := view_run_siB' kv
      rw [hs0] at zv
      have hsh := decodeE_view_siB' hok.wf hv hd
      have fin : ∀ (X : AM σ (Bool × Std.HashMap Handle Bool)),
          (∀ p s1, X s = .ok (p, s1) → s1 = s ∧ p.1 = e.allLevelParamsDefined ps ∧
            MemoOK_siB' (Expr.allLevelParamsDefined ps) (IndCtx.store s) p.2) →
          (X >>= fun p => pure (p.1, p.2.insert h p.1)) s = .ok ((r, memo'), s') →
          s' = s ∧ r = e.allLevelParamsDefined ps ∧
            MemoOK_siB' (Expr.allLevelParamsDefined ps) (IndCtx.store s) memo' := by
        intro X hX hrun'
        obtain ⟨p, s1, k1, z1⟩ := AM.bind_ok hrun'
        obtain ⟨hs1, hp1, hmp⟩ := hX p s1 k1
        rw [hs1] at z1
        obtain ⟨hr, hs⟩ := AM.pure_ok z1
        simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨hs, hp1, MemoOK_siB'.insert hmp hd hp1⟩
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
        obtain ⟨ht1, hl⟩ := readLevelM_run_siB' g1
        rw [hU] at hl; obtain rfl := Option.some.inj hl
        rw [ht1] at y1
        refine fin _ (fun p s1 zv => ?_) y1
        obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case const n us =>
        obtain ⟨N, Us, -, hUs, rfl⟩ := hsh
        obtain ⟨l, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hl⟩ := readLevelsM_run_siB' g1
        rw [hUs] at hl; obtain rfl := Option.some.inj hl
        rw [ht1] at y1
        refine fin _ (fun p s1 zv => ?_) y1
        obtain ⟨rfl, rfl⟩ := AM.pure_ok zv; exact ⟨rfl, rfl, hm⟩
      case fvar idx ty =>
        obtain ⟨T, hT, rfl⟩ := hsh
        refine fin _ (fun p s1 zv => ?_) zv
        obtain ⟨ht1, hrx, hm1⟩ := alpdGoSh_run_siB' hok ps fuel memo ty T s1 p.1 p.2 hm hT zv
        exact ⟨ht1, by rw [hrx]; rfl, hm1⟩
      case proj sn i x =>
        obtain ⟨N, X, -, hX, rfl⟩ := hsh
        refine fin _ (fun p s1 zv => ?_) zv
        obtain ⟨ht1, hrx, hm1⟩ := alpdGoSh_run_siB' hok ps fuel memo x X s1 p.1 p.2 hm hX zv
        exact ⟨ht1, by rw [hrx]; rfl, hm1⟩
      case app f a =>
        obtain ⟨F, A, hF, hA, rfl⟩ := hsh
        obtain ⟨⟨b1, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hb1, hm1⟩ := alpdGoSh_run_siB' hok ps fuel memo f F t1 b1 m1 hm hF g1
        rw [ht1] at y1
        dsimp only at y1
        cases b1
        · rw [ite_eq_right (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨rfl, rfl⟩ := AM.pure_ok y2
          exact ⟨rfl, by simp only [Expr.allLevelParamsDefined, ← hb1, Bool.false_and], hm1⟩
        · rw [ite_eq_left (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨ht2, hb2, hm2⟩ := alpdGoSh_run_siB' hok ps fuel m1 a A s1 p.1 p.2 hm1 hA y2
          exact ⟨ht2, by simp only [Expr.allLevelParamsDefined, ← hb1, hb2, Bool.true_and], hm2⟩
      case lam ty b =>
        obtain ⟨F, A, hF, hA, rfl⟩ := hsh
        obtain ⟨⟨b1, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hb1, hm1⟩ := alpdGoSh_run_siB' hok ps fuel memo ty F t1 b1 m1 hm hF g1
        rw [ht1] at y1
        dsimp only at y1
        cases b1
        · rw [ite_eq_left (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨rfl, rfl⟩ := AM.pure_ok y2
          exact ⟨rfl, by simp only [Expr.allLevelParamsDefined, ← hb1, Bool.false_and], hm1⟩
        · rw [ite_eq_right (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨ht2, hb2, hm2⟩ := alpdGoSh_run_siB' hok ps fuel m1 b A s1 p.1 p.2 hm1 hA y2
          exact ⟨ht2, by simp only [Expr.allLevelParamsDefined, ← hb1, hb2, Bool.true_and], hm2⟩
      case forallE ty b =>
        obtain ⟨F, A, hF, hA, rfl⟩ := hsh
        obtain ⟨⟨b1, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hb1, hm1⟩ := alpdGoSh_run_siB' hok ps fuel memo ty F t1 b1 m1 hm hF g1
        rw [ht1] at y1
        dsimp only at y1
        cases b1
        · rw [ite_eq_left (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨rfl, rfl⟩ := AM.pure_ok y2
          exact ⟨rfl, by simp only [Expr.allLevelParamsDefined, ← hb1, Bool.false_and], hm1⟩
        · rw [ite_eq_right (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨ht2, hb2, hm2⟩ := alpdGoSh_run_siB' hok ps fuel m1 b A s1 p.1 p.2 hm1 hA y2
          exact ⟨ht2, by simp only [Expr.allLevelParamsDefined, ← hb1, hb2, Bool.true_and], hm2⟩
      case letE ty w b =>
        obtain ⟨T, W, B, hT, hW, hB, rfl⟩ := hsh
        obtain ⟨⟨b1, m1⟩, t1, g1, y1⟩ := AM.bind_ok zv
        obtain ⟨ht1, hb1, hm1⟩ := alpdGoSh_run_siB' hok ps fuel memo ty T t1 b1 m1 hm hT g1
        rw [ht1] at y1
        dsimp only at y1
        cases b1
        · rw [ite_eq_left (by decide)] at y1
          refine fin _ (fun p s1 y2 => ?_) y1
          obtain ⟨rfl, rfl⟩ := AM.pure_ok y2
          exact ⟨rfl, by simp only [Expr.allLevelParamsDefined, ← hb1, Bool.false_and], hm1⟩
        · rw [ite_eq_right (by decide)] at y1
          obtain ⟨⟨b2, m2⟩, t2, g2, y2⟩ := AM.bind_ok y1
          obtain ⟨ht2, hb2, hm2⟩ := alpdGoSh_run_siB' hok ps fuel m1 w W t2 b2 m2 hm1 hW g2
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
            obtain ⟨ht3, hb3, hm3⟩ := alpdGoSh_run_siB' hok ps fuel m2 b B s1 p.1 p.2 hm2 hB y3
            exact ⟨ht3, by simp only [Expr.allLevelParamsDefined, ← hb1, ← hb2, hb3,
              Bool.true_and], hm3⟩

/-- con-ron `allLevelParamsDefined_run`: one memoized walk at the parameters read back. -/
theorem allLevelParamsDefined_run_siB' {s s' : σ} {lps : List Handle} {lpsP : List Name}
    {e : Handle} {eP : Expr} {b : Bool} (hok : StateOK s)
    (hl : denoteNList (IndCtx.store s) lps = some lpsP) (hd : (IndCtx.store s).decodeE e = some eP)
    (hrun : Ind.allLevelParamsDefined lps e s = .ok (b, s')) :
    s' = s ∧ b = eP.allLevelParamsDefined lpsP := by
  unfold Ind.allLevelParamsDefined at hrun
  obtain ⟨ks, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨hs1, rfl⟩ := readNames_run_siB' lps lpsP s1 ks hl k1
  rw [hs1] at z1
  obtain ⟨⟨r0, m⟩, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨hs2, hr0, -⟩ := alpdGoSh_run_siB' hok ks coreWalkFuel ∅ e eP s2 r0 m
    (MemoOK_siB'.empty _ _) hd k2
  rw [hs2] at z2
  obtain ⟨hb, hs⟩ := AM.pure_ok z2
  exact ⟨hs, by rw [hb]; exact hr0⟩

/-! ### The environment view's lookups (con-ron `IFEnvOK.find_isSome`, `IFEnvOK.findTable_isSome`) -/

/-- A record the view finds decodes (M4a `NamesLink.findV_decCI_isSome`, not in this file's imports). -/
theorem findV_decCI_isSome_siB' {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env)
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
        exact ConLecheX86.Link.EnvGrow.mapM_some_isSome ho (List.mem_of_find?_eq_some hc')
      · simp only [EnvT.decode] at hb
        cases hcs : V.base.consts.toList.mapM st.decCI with
        | none => simp [hcs] at hb
        | some cs =>
          unfold EnvT.findH at hf
          split at hf
          · exact ConLecheX86.Link.EnvGrow.mapM_some_isSome hcs
              (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf))
          · simp at hf

/-- **The view's lookup is found exactly where con-leche's `find?` is** (M4a
`NamesLink.findV_isSome_iff`). -/
theorem findV_isSome_iff_siB' {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env)
    {h : Handle} {N : Name} (hd : st.decodeN h = some N) :
    (V.findV st h).isSome = (env.find? N).isSome := by
  rw [← hV.find h N hd]
  cases hf : V.findV st h with
  | none => rfl
  | some c =>
    have hc := findV_decCI_isSome_siB' hV hf
    simp only [Option.isSome_some, Option.bind_some]
    exact hc.symm

theorem mapM_all_false_siB' {α β : Type} {f : α → Option β} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, f a = some b → p a = q b) :
    ∀ (l : List α) (l' : List β), l.mapM f = some l' →
      ((∀ x ∈ l, p x = false) ↔ (∀ y ∈ l', q y = false))
  | [], l', h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp only [ha, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        have ih := mapM_all_false_siB' hpq l bs hl
        simp only [List.mem_cons, forall_eq_or_imp, hpq a b ha, ih]

/-- **The view's table lookup is absent exactly where con-leche's `findTable?` is** (the scan's name
compare is the handle compare, M1's `beq_decodeN`). -/
theorem findTableV_isNone_siB' {st : Store} (hwf : st.WF) {V : EnvV} {env : Env}
    (hV : EnvOKV st V env) {T : Handle} {TN : Name} (hT : st.decodeN T = some TN) :
    (V.findTableV st T).isNone = (env.findTable? TN).isNone := by
  unfold EnvV.findTableV Env.findTable?
  rw [findV_isSome_iff_siB' hV hT]
  by_cases hf : (env.find? TN).isSome = true
  · rw [ite_eq_left hf, ite_eq_left hf]
    have hd := hV.decode
    simp only [EnvV.decode, EnvT.decode] at hd
    cases hcs : V.base.consts.toList.mapM st.decCI with
    | none => simp [hcs] at hd
    | some cs =>
    cases hts : V.base.tables.toList.mapM st.decPT with
    | none => simp [hcs, hts] at hd
    | some ts =>
    cases hos : V.ovl.mapM st.decCI with
    | none => simp [hcs, hts, hos] at hd
    | some os =>
    simp only [hcs, hts, hos, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq] at hd
    subst hd
    have hpq : ∀ (a : ProjTableH) (b : ProjTable), st.decPT a = some b →
        (a.structName == T) = (b.structName == TN) := by
      intro a b hab
      obtain ⟨sn, lps, c, bs, rfl, hsn, -, -⟩ := denoteProjTable_inv hab
      exact (ConLecheX86.Link.beq_decodeN hwf hsn hT).symm
    have key := mapM_all_false_siB' hpq _ _ hts
    rw [Bool.eq_iff_iff, Option.isNone_iff_eq_none, Option.isNone_iff_eq_none, List.find?_eq_none,
      List.find?_eq_none]
    simp only [List.mem_reverse, Bool.not_eq_true]
    exact key
  · rw [ite_eq_right hf, ite_eq_right hf]; rfl

/-- con-ron `IFEnv.find?` in run form: the view's lookup at the state's store. -/
theorem find_run_siB' {st : Store} {s s' : σ} {fe : EnvV} {env : Env} {n : Handle} {N : Name}
    {x : Option CInfoH} (hV : EnvOKV st fe env) (hs : IndCtx.store s = st)
    (hn : st.decodeN n = some N)
    (hrun : (fe.find? n : AM σ (Option CInfoH)) s = .ok (x, s')) :
    s' = s ∧ x.isSome = (env.find? N).isSome := by
  unfold EnvV.find? at hrun
  rw [getStore_bind_siB'] at hrun
  obtain ⟨hx, hs'⟩ := AM.pure_ok hrun
  refine ⟨hs', ?_⟩
  rw [hx, hs]
  exact findV_isSome_iff_siB' hV hn

/-- con-ron `IFEnv.findTable?` in run form. -/
theorem findTable_run_siB' {s s' : σ} {fe : EnvV} {T : Handle} {x : Option ProjTableH}
    (hrun : (fe.findTable? T : AM σ (Option ProjTableH)) s = .ok (x, s')) :
    s' = s ∧ x = fe.findTableV (IndCtx.store s) T := by
  unfold EnvV.findTable? at hrun
  rw [getStore_bind_siB'] at hrun
  obtain ⟨hx, hs'⟩ := AM.pure_ok hrun
  exact ⟨hs', hx⟩

/-- A well-known name interned: it is already in the store (`EnvOKV.wk`), so the intern answers its
handle and the store stays. -/
theorem internWk_siB' {st : Store} {s s' : σ} {fe : EnvV} {env : Env} (k : WkN) {r : Handle}
    (hwf : st.WF) (hctx : st.ctx = []) (hV : EnvOKV st fe env) (hs : IndCtx.store s = st)
    (hrun : Ind.internName k.name s = .ok (r, s')) :
    PStep s s' ∧ IndCtx.store s' = st ∧ st.decodeN r = some k.name := by
  have hok : StateOK s := ⟨hs ▸ hwf, hs ▸ hctx⟩
  have hk : (IndCtx.store s).decodeN (fe.wk.get k) = some k.name := hs ▸ hV.wk k
  obtain ⟨rfl, p, e⟩ := internName_found_siB' k.name hok hk hrun
  exact ⟨p, e.trans hs, hV.wk k⟩

theorem constsResolveFFast_run_siB' {fe : EnvV} {env : Env} {s s' : σ} {e : Handle} {eP : Expr}
    {b : Bool} (hok : StateOK s) (hV : EnvOKV (IndCtx.store s) fe env)
    (hd : (IndCtx.store s).decodeE e = some eP)
    (hrun : Ind.constsResolveFFast fe e s = .ok (b, s')) :
    PStep s s' ∧ IndCtx.store s' = IndCtx.store s ∧ b = resolves env eP :=
  constsResolveFFast_run_si' hok hV hd hrun

/-- con-ron `allM_E_ckQ`, on our model: a body that keeps the
store, run over a list that denotes. -/
theorem allM_E_siB' {st : Store} (hwf : st.WF) (hctx : st.ctx = []) {f : Handle → AM σ Bool} {F : Expr → Bool}
    (hf : ∀ (e : Handle) (eP : Expr) (s₀ s' : σ) (x : Bool), IndCtx.store s₀ = st →
      st.decodeE e = some eP → f e s₀ = .ok (x, s') →
      PStep s₀ s' ∧ IndCtx.store s' = st ∧ x = F eP) :
    ∀ (es : List Handle) (esP : List Expr) (s₀ s' : σ) (x : Bool),
      IndCtx.store s₀ = st → denoteEList st es = some esP →
      es.allM f s₀ = .ok (x, s') → PStep s₀ s' ∧ IndCtx.store s' = st ∧ x = esP.all F
  | [], esP, s₀, s', x, hs, h, hrun => by
    simp only [denoteEList, Option.some.injEq] at h
    subst h
    rw [List.allM_nil] at hrun
    obtain ⟨rfl, hs'⟩ := AM.pure_ok hrun
    subst hs'
    exact ⟨PStep.refl ⟨hs ▸ hwf, hs ▸ hctx⟩, hs, rfl⟩
  | e :: es, esP, s₀, s', x, hs, h, hrun => by
    simp only [denoteEList] at h
    cases he : Store.decodeE st e with
    | none => rw [he] at h; exact nomatch h
    | some eP =>
    cases hr : denoteEList st es with
    | none => rw [he, hr] at h; exact nomatch h
    | some rest =>
    rw [he, hr] at h
    obtain rfl := (Option.some.inj h).symm
    rw [List.allM_cons] at hrun
    obtain ⟨c, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, e1, hc⟩ := hf e eP s₀ s1 c hs he k1
    cases c with
    | false =>
      rw [ite_eq_right (by decide)] at z1
      obtain ⟨rfl, hs'⟩ := AM.pure_ok z1
      subst hs'
      exact ⟨p1, e1, by simp only [List.all_cons, ← hc, Bool.false_and]⟩
    | true =>
      rw [ite_eq_left (by decide)] at z1
      obtain ⟨p2, e2, hx⟩ := allM_E_siB' hwf hctx hf es rest s1 s' x e1 hr z1
      exact ⟨p1.trans p2, e2, by simp only [List.all_cons, ← hc, Bool.true_and, hx]⟩

end SIGRB

namespace SRBgrB

open ConLecheX86.Link

theorem mapM_option_cons_inv_srB' {α β : Type} {f : α → Option β} {x : α} {xs : List α}
    {ys : List β} (h : (x :: xs).mapM f = some ys) :
    ∃ y ys', ys = y :: ys' ∧ f x = some y ∧ xs.mapM f = some ys' := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨y, hy, ys', hys, rfl⟩ := h
  exact ⟨y, ys', rfl, hy, hys⟩

theorem mapM_option_nil_inv_srB' {α β : Type} {f : α → Option β} {ys : List β}
    (h : ([] : List α).mapM f = some ys) : ys = [] := by
  simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
  exact h.symm

theorem failDanglingE_ok_srB' {α : Type} {r : α} {s s' : σ}
    (h : (failDanglingE : AM σ α) s = .ok (r, s')) : False :=
  AM.fail_ok h

theorem getStore_run_srB' {s s' : σ} {st : Store}
    (h : (getStore : AM σ Store) s = .ok (st, s')) : st = IndCtx.store s ∧ s' = s := by
  have e : (getStore : AM σ Store) s = .ok (IndCtx.store s, s) := rfl
  rw [e] at h
  have he := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem getStore_bind_srB' {α : Type} (f : Store → AM σ α) (s : σ) :
    ((getStore : AM σ Store) >>= f) s = f (IndCtx.store s) s := rfl

def nodeTag_srB' : NodeE → ETag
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

theorem tagOf_run_srB' {s s' : σ} {h : Handle} {t : ETag}
    (hrun : tagOf h s = .ok (t, s')) :
    s' = s ∧ ∃ v, (IndCtx.store s).viewE? h = some v ∧ t = nodeTag_srB' v := by
  unfold tagOf at hrun
  rw [getStore_bind_srB'] at hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => rw [hv] at hrun; exact absurd hrun (fun hc => failDanglingE_ok_srB' hc)
  | some v =>
    rw [hv] at hrun
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, _, rfl, rfl⟩)

theorem view_run_srB' {s s' : σ} {h : Handle} {v : NodeE}
    (hrun : view h s = .ok (v, s')) : s' = s ∧ (IndCtx.store s).viewE? h = some v := by
  unfold view at hrun
  rw [getStore_bind_srB'] at hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => rw [hv] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

theorem viewApp_run_srB' {s s' : σ} {h : Handle} {r : Option (Handle × Handle)}
    (hrun : viewApp h s = .ok (r, s')) :
    s' = s ∧ ∀ f a, (IndCtx.store s).viewE? h = some (.app f a) → r = some (f, a) := by
  unfold viewApp at hrun
  rw [getStore_bind_srB'] at hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, fun _ _ hh => nomatch hh⟩
  | some v =>
    rw [hv] at hrun
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; refine ⟨rfl, ?_⟩; intro f a hh; simp_all)

theorem viewBind_run_srB' {s s' : σ} {h : Handle} {r : Option (Handle × Handle)}
    (hrun : viewBind h s = .ok (r, s')) :
    s' = s ∧ (∀ ty b, (IndCtx.store s).viewE? h = some (.forallE ty b) → r = some (ty, b)) ∧
      (∀ ty b, (IndCtx.store s).viewE? h = some (.lam ty b) → r = some (ty, b)) := by
  unfold viewBind at hrun
  rw [getStore_bind_srB'] at hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, (fun _ _ hh => nomatch hh), (fun _ _ hh => nomatch hh)⟩
  | some v =>
    rw [hv] at hrun
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; refine ⟨rfl, ?_, ?_⟩) <;>
      (intro ty b hh; simp_all)

theorem viewConst_run_srB' {s s' : σ} {h : Handle} {r : Option (Handle × Handle)}
    (hrun : viewConst h s = .ok (r, s')) :
    s' = s ∧ ∀ n us, (IndCtx.store s).viewE? h = some (.const n us) → r = some (n, us) := by
  unfold viewConst at hrun
  rw [getStore_bind_srB'] at hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, fun _ _ hh => nomatch hh⟩
  | some v =>
    rw [hv] at hrun
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; refine ⟨rfl, ?_⟩; intro n us hh; simp_all)

theorem viewFVarTy_run_srB' {s s' : σ} {h : Handle} {r : Option Handle}
    (hrun : viewFVarTy h s = .ok (r, s')) :
    s' = s ∧ ∀ i ty, (IndCtx.store s).viewE? h = some (.fvar i ty) → r = some ty := by
  unfold viewFVarTy at hrun
  rw [getStore_bind_srB'] at hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, fun _ _ hh => nomatch hh⟩
  | some v =>
    rw [hv] at hrun
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; refine ⟨rfl, ?_⟩; intro i ty hh; simp_all)

theorem viewLs_run_srB' {s s' : σ} {h : Handle} {r : List Handle}
    (hrun : viewLs h s = .ok (r, s')) : s' = s ∧ (IndCtx.store s).viewLs? h = some r := by
  unfold viewLs at hrun
  rw [getStore_bind_srB'] at hrun
  cases hv : (IndCtx.store s).viewLs? h with
  | none => rw [hv] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

theorem readLevelM_run_srB' {s s' : σ} {h : Handle} {u : Level}
    (hrun : readLevelM h s = .ok (u, s')) : s' = s ∧ (IndCtx.store s).decodeL h = some u := by
  unfold readLevelM at hrun
  rw [getStore_bind_srB'] at hrun
  cases hv : (IndCtx.store s).decodeL h with
  | none => rw [hv] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

theorem readLevelsM_run_srB' {s s' : σ} {h : Handle} {us : List Level}
    (hrun : readLevelsM h s = .ok (us, s')) : s' = s ∧ (IndCtx.store s).decodeLs h = some us := by
  unfold readLevelsM at hrun
  rw [getStore_bind_srB'] at hrun
  cases hv : (IndCtx.store s).decodeLs h with
  | none => rw [hv] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

theorem readNameM_run_srB' {s s' : σ} {h : Handle} {n : Name}
    (hrun : readNameM h s = .ok (n, s')) : s' = s ∧ (IndCtx.store s).decodeN h = some n := by
  unfold readNameM at hrun
  rw [getStore_bind_srB'] at hrun
  cases hv : (IndCtx.store s).decodeN h with
  | none => rw [hv] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hv] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩

theorem readLevelM_pstep_srB' {s s' : σ} {h : Handle} {u : Level}
    (hok : StateOK s) (hrun : readLevelM h s = .ok (u, s')) : PStep s s' := by
  obtain ⟨rfl, -⟩ := readLevelM_run_srB' hrun
  exact PStep.refl hok

theorem find?_run_srB' {fe : EnvV} {s s' : σ} {n : Handle} {r : Option CInfoH}
    (hrun : (fe.find? n : AM σ (Option CInfoH)) s = .ok (r, s')) :
    s' = s ∧ r = EnvV.findV (IndCtx.store s) fe n := by
  have e : (fe.find? n : AM σ (Option CInfoH)) s = .ok (EnvV.findV (IndCtx.store s) fe n, s) := rfl
  rw [e] at hrun
  have he := Except.ok.inj hrun
  exact ⟨(congrArg Prod.snd he).symm, (congrArg Prod.fst he).symm⟩

theorem findTable?_run_srB' {fe : EnvV} {s s' : σ} {n : Handle} {r : Option ProjTableH}
    (hrun : (fe.findTable? n : AM σ (Option ProjTableH)) s = .ok (r, s')) :
    s' = s ∧ r = EnvV.findTableV (IndCtx.store s) fe n := by
  have e : (fe.findTable? n : AM σ (Option ProjTableH)) s =
      .ok (EnvV.findTableV (IndCtx.store s) fe n, s) := rfl
  rw [e] at hrun
  have he := Except.ok.inj hrun
  exact ⟨(congrArg Prod.snd he).symm, (congrArg Prod.fst he).symm⟩

theorem PStep.of_grows_srB' {s : σ} {st' : Store} (hok : StateOK s) (hwf' : st'.WF)
    (hg : Kept.Grows (IndCtx.store s) st') : PStep s (IndCtx.setStore s st') := by
  have e := (hI (σ := σ)).store_set s st'
  refine ⟨⟨?_, ?_⟩, ?_, fun P env V hk => (hI (σ := σ)).grow hk hg hwf'⟩
  · rw [e]; exact hwf'
  · rw [e]; exact hg.ext.ctx.trans hok.ctx
  · rw [e]; exact hg.ext

theorem runStoreW_run_srB' {α : Type} {f : Store → Option (α × Store)} {s s' : σ} {a : α}
    (hrun : (runStoreW f : AM σ α) s = .ok (a, s')) :
    ∃ st', f (IndCtx.store s) = some (a, st') ∧ s' = IndCtx.setStore s st' := by
  unfold runStoreW at hrun
  rw [getStore_bind_srB'] at hrun
  cases hf : f (IndCtx.store s) with
  | none => rw [hf] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨a', st'⟩ := p
    rw [hf] at hrun
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok hrun
    have e3 := AM.modify_ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨st', rfl, e3⟩

theorem intern_run_srB' {v : Node} {s s' : σ} {h : Handle}
    (hrun : (intern v : AM σ Handle) s = .ok (h, s')) :
    ∃ st', (IndCtx.store s).intern v = some (h, st') ∧ s' = IndCtx.setStore s st' := by
  unfold intern at hrun
  rw [getStore_bind_srB'] at hrun
  cases hf : (IndCtx.store s).intern v with
  | none => rw [hf] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨a', st'⟩ := p
    rw [hf] at hrun
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok hrun
    have e3 := AM.modify_ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨st', rfl, e3⟩

theorem intern_grow_srB' {v : Node} {s s' : σ} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v)
    (hrun : (intern v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Kept.Grows (IndCtx.store s) (IndCtx.store s') ∧
      (IndCtx.store s).intern v = some (h, IndCtx.store s') := by
  obtain ⟨st', hi, rfl⟩ := intern_run_srB' hrun
  have hwf' := (intern_spec hok.wf hk hi).1
  have hg := Kept.intern_grows hok.wf hk hi
  have e := (hI (σ := σ)).store_set s st'
  exact ⟨PStep.of_grows_srB' hok hwf' hg, by rw [e]; exact hg, by rw [e]; exact hi⟩

/-! ### Decodes: transport, inversion, comparison -/

theorem denote_ext_srB' {st st' : Store} {h : Handle} {e : Expr}
    (hd : st.decodeE h = some e) (hx : Store.Ext st st') : st'.decodeE h = some e :=
  decodeE_ext hx hd

theorem denoteEList_ext_srB' {st st' : Store} (hx : Store.Ext st st') :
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
        rw [decodeE_ext hx hb, denoteEList_ext_srB' hx bs ys hr]
        exact h

theorem denoteNList_ext_srB' {st st' : Store} (hx : Store.Ext st st') :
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
        rw [decodeN_ext hx hb, denoteNList_ext_srB' hx bs ys hr]
        exact h

theorem denoteRules_ext_srB' {st st' : Store} (hx : Store.Ext st st') :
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
        rw [decRule_ext hx hb, denoteRules_ext_srB' hx bs ys hr]
        exact h

theorem denoteLList_eq_srB' (st : Store) : ∀ hs : List Handle, denoteLList st hs = st.decodeLList hs
  | [] => rfl
  | h :: hs => by
    simp only [denoteLList, Store.decodeLList, denoteLList_eq_srB' st hs]
    cases st.decodeL h <;> cases st.decodeLList hs <;> rfl

theorem denoteLList_inj_srB' {st : Store} (hwf : st.WF) {as bs : List Handle} {xs : List Level}
    (ha : denoteLList st as = some xs) (hb : denoteLList st bs = some xs) : as = bs := by
  rw [denoteLList_eq_srB'] at ha hb
  exact decodeLList_inj hwf ha hb

theorem denoteLs_of_view_srB' {st : Store} {u : Handle} {v : List Handle} {ls : List Level}
    (hv : st.viewLs? u = some v) (hd : st.decodeLs u = some ls) : denoteLList st v = some ls := by
  obtain ⟨hs, hv', -, hl⟩ := decodeLs_inv hd
  rw [hv] at hv'
  obtain rfl := Option.some.inj hv'
  rw [denoteLList_eq_srB']; exact hl

theorem denote_const_inv_srB' {st : Store} (hwf : st.WF) {h n us : Handle} {e : Expr}
    (hw : st.viewE? h = some (.const n us)) (he : st.decodeE h = some e) :
    ∃ nm ls, e = .const nm ls ∧ st.decodeN n = some nm ∧ st.decodeLs us = some ls := by
  rw [decodeE_of_view hwf hw] at he
  obtain ⟨nm, ls, hn, hl, rfl⟩ := opt2_eq_some.mp he
  exact ⟨nm, ls, rfl, hn, hl⟩

theorem denote_forallE_inv_srB' {st : Store} (hwf : st.WF) {h ty b : Handle} {hP : Expr}
    (hv : st.viewE? h = some (.forallE ty b)) (hd : st.decodeE h = some hP) :
    ∃ dP bP, hP = .forallE dP bP ∧ st.decodeE ty = some dP ∧ st.decodeE b = some bP := by
  rw [decodeE_of_view hwf hv] at hd
  obtain ⟨x, y, hx, hy, hxy⟩ := opt2_eq_some.mp hd
  exact ⟨x, y, hxy.symm, hx, hy⟩

theorem nodeTag_of_decode_srB' {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} {e : Expr}
    (hv : st.viewE? h = some v) (hd : st.decodeE h = some e) : nodeTag_srB' v = exprTag e := by
  have hb : ∀ w, v = .strLit w → nodeTag_srB' v = exprTag e := by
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

theorem tagOf_decode_srB' {s s' : σ} {h : Handle} {t : ETag} {e : Expr} (hok : StateOK s)
    (hd : (IndCtx.store s).decodeE h = some e) (hrun : tagOf h s = .ok (t, s')) :
    s' = s ∧ t = exprTag e := by
  obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_srB' hrun
  exact ⟨rfl, nodeTag_of_decode_srB' hok.wf hv hd⟩

theorem denoteEList_append_srB' {st : Store} :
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
        simp only [List.cons_append, denoteEList, hx, denoteEList_append_srB' hr hb]

theorem beq_of_denoteE_srB' {st : Store} (hwf : st.WF) {i j : Handle} {x y : Expr}
    (hi : st.decodeE i = some x) (hj : st.decodeE j = some y) : (i == j) = (x == y) :=
  (beq_decodeE hwf hi hj).symm

theorem beq_of_denoteEList_srB' {st : Store} (hwf : st.WF) :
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
        obtain ⟨_, _, hc, -, -⟩ := mapM_option_cons_inv_srB' hb
        exact absurd hc (List.cons_ne_nil _ _).symm
    | cons a as ih =>
      cases bs with
      | nil =>
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hb
        subst hb
        obtain ⟨_, _, hc, -, -⟩ := mapM_option_cons_inv_srB' ha
        exact absurd hc (List.cons_ne_nil _ _).symm
      | cons b bs =>
        obtain ⟨y, ys, rfl, hy, hys⟩ := mapM_option_cons_inv_srB' ha
        obtain ⟨y', ys', he, hy', hys'⟩ := mapM_option_cons_inv_srB' hb
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        rw [decodeE_inj hwf hy hy', ih hys hys']

theorem denoteEList_getElem?_srB' {st : Store} :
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
          simpa using denoteEList_getElem?_srB' has j

theorem denoteOpen_some_srB' {st : Store} {fvs : List Handle} {e : Handle}
    {xs : List Expr} {x : Expr} (h1 : denoteEList st fvs = some xs)
    (h2 : st.decodeE e = some x) : denoteOpen st (some (fvs, e)) = some (some (xs, x)) := by
  simp [denoteOpen, h1, h2]

theorem denoteOpen_some_inv_srB' {st : Store} {fvs : List Handle} {e : Handle}
    {o : Option (List Expr × Expr)} (h : denoteOpen st (some (fvs, e)) = some o) :
    ∃ xs x, o = some (xs, x) ∧ denoteEList st fvs = some xs ∧ st.decodeE e = some x := by
  simp only [denoteOpen, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨xs, h1, x, h2, rfl⟩ := h
  exact ⟨xs, x, rfl, h1, h2⟩

theorem denoteRule_inv_srB' {st : Store} {rl : RecRuleH} {R : RecRule}
    (h : st.decRule rl = some R) :
    st.decodeN rl.ctor = some R.ctor ∧ st.decFire rl.fire = some R.fire ∧
      st.decodeE rl.rhs = some R.rhs ∧ rl.nfields = R.nfields := by
  unfold Store.decRule at h
  cases hc : st.decodeN rl.ctor <;> cases hf : st.decFire rl.fire <;>
    cases hr : st.decodeE rl.rhs <;> simp [hc, hf, hr, bind, pure] at h
  subst h
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem denoteCV_inv_srB' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : st.decCV cv = some c) :
    st.decodeN cv.name = some c.name ∧ denoteNList st cv.levelParams = some c.levelParams ∧
      st.decodeE cv.type = some c.type := by
  unfold Store.decCV Store.decNs at h
  cases hc : st.decodeN cv.name <;> cases hl : cv.lps.mapM st.decodeN <;>
    cases hr : st.decodeE cv.type <;> simp [hc, hl, hr, bind, pure] at h
  subst h
  refine ⟨rfl, ?_, rfl⟩
  rw [denoteNList_eq_mapM]; exact hl

theorem denoteCV_type_srB' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : st.decCV cv = some c) : st.decodeE cv.type = some c.type := (denoteCV_inv_srB' h).2.2

theorem denoteCV_name_srB' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : st.decCV cv = some c) : st.decodeN cv.name = some c.name := (denoteCV_inv_srB' h).1

theorem beq_handle_eq_srB' {st : Store} (hwf : st.WF) {c n : Handle} {nm y : Name}
    (hn : st.decodeN c = some nm) (hy : st.decodeN n = some y) : (c == n) = (nm == y) :=
  (beq_decodeN hwf hn hy).symm

/-! ### The spine and telescope readers, in run form -/

theorem getAppFn_run_srB' : ∀ (fuel : Nat) {s₀ s' : σ} {h r : Handle} {hP : Expr},
    StateOK s₀ → (IndCtx.store s₀).decodeE h = some hP →
    getAppFn fuel h s₀ = .ok (r, s') → s' = s₀ ∧ (IndCtx.store s₀).decodeE r = some hP.getAppFn
  | 0, _, _, _, _, _, _, _, hrun => by
    simp only [getAppFn] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | fuel + 1, s₀, s', h, r, hP, hok, hd, hrun => by
    simp only [getAppFn] at hrun
    obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_decode_srB' hok hd k1
    cases hP
    case app fP aP =>
      simp only [exprTag, beq_self_eq_true, ↓reduceIte] at z1
      obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨rfl, ho⟩ := viewApp_run_srB' k2
      obtain ⟨f, a, hv, -, -, hf, -⟩ := decodeE_app_inv hd
      rw [ho f a hv] at z2
      obtain ⟨rfl, hr⟩ := getAppFn_run_srB' fuel hok hf z2
      exact ⟨rfl, by simpa only [Expr.getAppFn] using hr⟩
    all_goals
      simp only [exprTag] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      exact ⟨rfl, by simpa only [Expr.getAppFn] using hd⟩

theorem getAppArgs_run_srB' : ∀ (fuel : Nat) {s₀ s' : σ} {h : Handle} {rs : List Handle}
    {hP : Expr}, StateOK s₀ → (IndCtx.store s₀).decodeE h = some hP →
    getAppArgs fuel h s₀ = .ok (rs, s') →
    s' = s₀ ∧ denoteEList (IndCtx.store s₀) rs = some hP.getAppArgs
  | 0, _, _, _, _, _, _, _, hrun => by
    simp only [getAppArgs] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | fuel + 1, s₀, s', h, rs, hP, hok, hd, hrun => by
    simp only [getAppArgs] at hrun
    obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := tagOf_decode_srB' hok hd k1
    cases hP
    case app fP aP =>
      simp only [exprTag, beq_self_eq_true, ↓reduceIte] at z1
      obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨rfl, ho⟩ := viewApp_run_srB' k2
      obtain ⟨f, a, hv, -, -, hf, ha⟩ := decodeE_app_inv hd
      rw [ho f a hv] at z2
      obtain ⟨as, s3, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨rfl, has⟩ := getAppArgs_run_srB' fuel hok hf k3
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
      refine ⟨rfl, ?_⟩
      simp only [Expr.getAppArgs]
      exact denoteEList_append_srB' has (by simp [denoteEList, ha])
    all_goals
      simp only [exprTag] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      exact ⟨rfl, by simp only [Expr.getAppArgs]; rfl⟩

theorem stripPis_pstep_srB' : ∀ (k : Nat) {s₀ s' : σ} {c : Handle} {cP : Expr}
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
    obtain ⟨rfl, rfl⟩ := tagOf_decode_srB' hok hd k1
    cases cP
    case forallE dP bP =>
      simp only [exprTag, beq_self_eq_true, ↓reduceIte] at z1
      obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨rfl, ho, -⟩ := viewBind_run_srB' k2
      obtain ⟨ty, b, hv, -, -, hty, hb⟩ := decodeE_forallE_inv hd
      rw [ho ty b hv] at z2
      obtain ⟨o2, s3, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨rfl, ho2⟩ := stripPis_pstep_srB' k hok hb k3
      simp only [Expr.stripPis]
      cases o2 with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
        have : Expr.stripPis k bP = none := (Option.some.inj ho2).symm
        exact ⟨rfl, by simp [denoteOpen, this]⟩
      | some q =>
        obtain ⟨bs, e⟩ := q
        obtain ⟨xs, x, hx, h1, h2⟩ := denoteOpen_some_inv_srB' ho2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
        refine ⟨rfl, ?_⟩
        rw [hx]
        simp [denoteOpen, denoteEList, hty, h1, h2]
    all_goals
      simp only [exprTag] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      exact ⟨rfl, rfl⟩

theorem stripPis_none_srB' {st : Store} {k : Nat} {cP : Expr}
    (h : denoteOpen st none = some (Expr.stripPis k cP)) :
    Expr.stripPis k cP = none := (Option.some.inj h).symm

theorem stripLams_pstep_srB' : ∀ (k : Nat) {s₀ s' : σ} {c : Handle} {cP : Expr}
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
    obtain ⟨rfl, rfl⟩ := tagOf_decode_srB' hok hd k1
    cases cP
    case lam dP bP =>
      simp only [exprTag, beq_self_eq_true, ↓reduceIte] at z1
      obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨rfl, -, ho⟩ := viewBind_run_srB' k2
      obtain ⟨ty, b, hv, -, -, hty, hb⟩ := decodeE_lam_inv hd
      rw [ho ty b hv] at z2
      obtain ⟨o2, s3, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨rfl, ho2⟩ := stripLams_pstep_srB' k hok hb k3
      simp only [Expr.stripLams]
      cases o2 with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
        have : Expr.stripLams k bP = none := (Option.some.inj ho2).symm
        exact ⟨rfl, by simp [denoteOpen, this]⟩
      | some q =>
        obtain ⟨bs, e⟩ := q
        obtain ⟨xs, x, hx, h1, h2⟩ := denoteOpen_some_inv_srB' ho2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
        refine ⟨rfl, ?_⟩
        rw [hx]
        simp [denoteOpen, denoteEList, hty, h1, h2]
    all_goals
      simp only [exprTag] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      exact ⟨rfl, rfl⟩

end SRBgrB

theorem ReadOK.pstep_grB' {env : Env} {fe : EnvV} {s s' : σ} (h : ReadOK Pf env fe s)
    (p : PStep s s') : ReadOK Pf env fe s' := by
  have hk' := p.kok Pf env fe h.kok
  exact ⟨p.ok, (hI (σ := σ)).view hk', h.ext, hk'⟩

theorem nameNodup_spec_grB' {st : Store} (hwf : st.WF) :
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
        simp only [Ind.nameNodup, ConLeche.Name.nodup, contains_handle_eq_grB' hwf h1 h2,
          nameNodup_spec_grB' hwf as ys h2]

section LitShapeGRB

theorem lps_nil_grB' {st : Store} {cv : CValH} {l : List ConLeche.Name}
    (hl : cv.levelParams.isEmpty = true) (h : denoteNList st cv.lps = some l) : l = [] := by
  simp only [CValH.levelParams, List.isEmpty_iff] at hl
  rw [hl] at h
  simp only [denoteNList, Option.some.injEq] at h
  exact h.symm

theorem lps_single_grB' {st : Store} {cv : CValH} {p : Handle} {l : List ConLeche.Name}
    (hl : cv.levelParams = [p]) (h : denoteNList st cv.lps = some l) :
    ∃ pn, l = [pn] ∧ st.decodeN p = some pn := by
  simp only [CValH.levelParams] at hl
  rw [hl] at h
  cases hp : st.decodeN p with
  | none => simp [denoteNList, hp] at h
  | some pn =>
    simp [denoteNList, hp] at h
    exact ⟨pn, h.symm, rfl⟩

theorem decode_of_eq_grB' {st : Store} {a b : Handle} {x y : Expr}
    (ha : st.decodeE a = some x) (hb : st.decodeE b = some y) (h : a = b) : x = y := by
  subst h; rw [ha] at hb; exact Option.some.inj hb

theorem decodeLs_of_eq_grB' {st : Store} {a b : Handle} {x y : List Level}
    (ha : st.decodeLs a = some x) (hb : st.decodeLs b = some y) (h : a = b) : x = y := by
  subst h; rw [ha] at hb; exact Option.some.inj hb

theorem decodeN_of_eq_grB' {st : Store} {a b : Handle} {x y : ConLeche.Name}
    (ha : st.decodeN a = some x) (hb : st.decodeN b = some y) (h : a = b) : x = y := by
  subst h; rw [ha] at hb; exact Option.some.inj hb

theorem lnodeSucc_run_grB' {s s' : σ} {u h : Handle} {lu : Level} (hok : StateOK s)
    (hu : (IndCtx.store s).decodeL u = some lu)
    (hrun : (Ind.internLNode (.succ u) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeL h = some (.succ lu) := by
  obtain ⟨p, hi⟩ := intern_run_grB' (v := .l (.succ u)) hok
    (by simp only [Store.KidsOK, hu, Option.isSome_some]) hrun
  exact ⟨p, (mkLSucc_spec hok.wf hu hi).2.2⟩

theorem lnodeParam_run_grB' {s s' : σ} {n h : Handle} {nn : ConLeche.Name} (hok : StateOK s)
    (hn : (IndCtx.store s).decodeN n = some nn)
    (hrun : (Ind.internLNode (.param n) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeL h = some (.param nn) := by
  obtain ⟨p, hi⟩ := intern_run_grB' (v := .l (.param n)) hok
    (by simp only [Store.KidsOK, hn, Option.isSome_some]) hrun
  exact ⟨p, (mkLParam_spec hok.wf hn hi).2.2⟩

theorem lsNode_run_grB' {s s' : σ} {hs : List Handle} {lus : List Level} {h : Handle}
    (hok : StateOK s) (hd : (IndCtx.store s).decodeLList hs = some lus)
    (hrun : (Ind.internLsNode hs : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeLs h = some lus := by
  have hk : (IndCtx.store s).KidsOK (.ls hs) := by
    have h0 := decodeLList_isSome (IndCtx.store s) hs
    rw [hd] at h0
    exact List.all_eq_true.mp h0.symm
  obtain ⟨p, hi⟩ := intern_run_grB' (v := .ls hs) hok hk hrun
  exact ⟨p, (internLs_spec hok.wf hd hi).2.2⟩

theorem lsNode1_run_grB' {s s' : σ} {u h : Handle} {lu : Level}
    (hok : StateOK s) (hu : (IndCtx.store s).decodeL u = some lu)
    (hrun : (Ind.internLsNode [u] : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeLs h = some [lu] :=
  lsNode_run_grB' hok (by simp only [Store.decodeLList, hu, opt2]) hrun

theorem bvarE_run_grB' {s s' : σ} {i : Nat} {h : Handle} (hok : StateOK s)
    (hrun : (Ind.internE (.bvar i) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.bvar i) := by
  obtain ⟨p, hi⟩ := intern_run_grB' (v := .e (.bvar i)) hok trivial hrun
  exact ⟨p, (mkBVar_spec hok.wf hi).2.2⟩

theorem sortOneSh_run_grB' {s s' : σ} {h : Handle} (hok : StateOK s)
    (hrun : (Ind.sortOneSh : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.sort (.succ .zero)) := by
  unfold Ind.sortOneSh at hrun
  obtain ⟨z, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hz⟩ := zeroLevel_run_grB' hok k1
  obtain ⟨u, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨p2, hu⟩ := lnodeSucc_run_grB' p1.ok hz k2
  obtain ⟨p3, hr⟩ := internSortE_run_grB' p2.ok hu z2
  exact ⟨p1.trans (p2.trans p3), hr⟩

/-- con-ron `constE`, as a run: a level-monomorphic constant. -/
theorem constESh_run_grB' {s s' : σ} {n h : Handle} {nm : ConLeche.Name} (hok : StateOK s)
    (hn : (IndCtx.store s).decodeN n = some nm)
    (hrun : (Ind.constESh n : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.const nm []) := by
  unfold Ind.constESh at hrun
  obtain ⟨us, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hus⟩ := lsNode_run_grB' (hs := []) (lus := []) hok rfl k1
  obtain ⟨p2, hr⟩ := internConstE_run_grB' p1.ok (decodeN_ext p1.ext hn) hus z1
  exact ⟨p1.trans p2, hr⟩

theorem natIndOkSh_run_grB' {s s' : σ} {cv : CValH} {cP : ConstantVal} {caps : IndCapsH}
    {capsP : IndCaps} {b : Bool} (hok : StateOK s) (hcv : (IndCtx.store s).decCV cv = some cP)
    (hrun : (Ind.natIndOkSh (some (.indInfo cv caps)) : AM σ Bool) s = .ok (b, s')) :
    PStep s s' ∧ (b = true → ConLeche.natIndOk (some (.indInfo cP capsP)) = true) := by
  obtain ⟨-, hlps, hty⟩ := decCV_inv_grB' hcv
  simp only [Ind.natIndOkSh] at hrun
  obtain ⟨h1, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hs1⟩ := sortOneSh_run_grB' hok k1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
  refine ⟨p1, fun hb => ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  have hlP := lps_nil_grB' hb.1 hlps
  have htP := decode_of_eq_grB' (decodeE_ext p1.ext hty) hs1 hb.2
  simp [ConLeche.natIndOk, hlP, htP]

theorem natZeroOkSh_run_grB' {s s' : σ} {cv : CValH} {cP : ConstantVal} {a b' : Nat} {i : Handle}
    {iP : ConLeche.Name} {b : Bool} (hok : StateOK s) (hcv : (IndCtx.store s).decCV cv = some cP)
    (hrun : (Ind.natZeroOkSh (some (.ctorInfo cv a b' i)) : AM σ Bool) s = .ok (b, s')) :
    PStep s s' ∧ (b = true → ConLeche.natZeroOk (some (.ctorInfo cP a b' iP)) = true) := by
  obtain ⟨-, hlps, hty⟩ := decCV_inv_grB' hcv
  simp only [Ind.natZeroOkSh] at hrun
  obtain ⟨nt, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hnt⟩ := internName_run_grB' ConLeche.natName hok k1
  obtain ⟨nc, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨p2, hnc⟩ := constESh_run_grB' p1.ok hnt k2
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
  refine ⟨p1.trans p2, fun hb => ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  have hlP := lps_nil_grB' hb.1 hlps
  have htP := decode_of_eq_grB' (decodeE_ext (p1.trans p2).ext hty) hnc hb.2
  simp [ConLeche.natZeroOk, hlP, htP]

theorem natSuccOkSh_run_grB' {s s' : σ} {cv : CValH} {cP : ConstantVal} {a b' : Nat} {i : Handle}
    {iP : ConLeche.Name} {b : Bool} (hok : StateOK s) (hcv : (IndCtx.store s).decCV cv = some cP)
    (hrun : (Ind.natSuccOkSh (some (.ctorInfo cv a b' i)) : AM σ Bool) s = .ok (b, s')) :
    PStep s s' ∧ (b = true → ConLeche.natSuccOk (some (.ctorInfo cP a b' iP)) = true) := by
  obtain ⟨-, hlps, hty⟩ := decCV_inv_grB' hcv
  simp only [Ind.natSuccOkSh] at hrun
  rcases AM.ite_ok hrun with ⟨-, z⟩ | ⟨hl, z⟩
  · obtain ⟨rfl, rfl⟩ := AM.pure_ok z
    exact ⟨PStep.refl hok, fun h => by simp at h⟩
  · have hl' : cv.levelParams.isEmpty = true := by simpa using hl
    have hlP := lps_nil_grB' hl' hlps
    obtain ⟨nt, s1, k1, z1⟩ := AM.bind_ok z
    obtain ⟨p1, hnt⟩ := internName_run_grB' ConLeche.natName hok k1
    obtain ⟨nc, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hnc⟩ := constESh_run_grB' p1.ok hnt k2
    have p12 := p1.trans p2
    have hty2 := decodeE_ext p12.ext hty
    obtain ⟨t, s3, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨rfl, -⟩ := tagOf_run_grB' p12.ok.wf hty2 k3
    rcases AM.ite_ok z3 with ⟨-, z4⟩ | ⟨-, z4⟩
    · obtain ⟨v, s4, k4, z5⟩ := AM.bind_ok z4
      obtain ⟨rfl, hv⟩ := view_run_grB' k4
      cases v
      case forallE dom body =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z5
        refine ⟨p12, fun hb => ?_⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        obtain ⟨et, eb, he, hd1, hd2⟩ := denote_forallE_inv_grB' p12.ok.wf hv hty2
        have h1 := decode_of_eq_grB' hd1 hnc hb.1
        have h2 := decode_of_eq_grB' hd2 hnc hb.2
        simp [ConLeche.natSuccOk, hlP, he, h1, h2]
      all_goals (obtain ⟨rfl, rfl⟩ := AM.pure_ok z5; exact ⟨p12, fun h => by simp at h⟩)
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok z4
      exact ⟨p12, fun h => by simp at h⟩

theorem stringTyOkSh_run_grB' {s s' : σ} {cv : CValH} {cP : ConstantVal} {b : Bool}
    (hok : StateOK s) (hcv : (IndCtx.store s).decCV cv = some cP)
    (hrun : (Ind.stringTyOkSh (some (.axiomInfo cv)) : AM σ Bool) s = .ok (b, s')) :
    PStep s s' ∧ (b = true → ConLeche.stringTyOk (some (.axiomInfo cP)) = true) := by
  obtain ⟨-, hlps, hty⟩ := decCV_inv_grB' hcv
  simp only [Ind.stringTyOkSh, CInfoH.toConstantVal, CInfoH.cv] at hrun
  obtain ⟨h1, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hs1⟩ := sortOneSh_run_grB' hok k1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
  refine ⟨p1, fun hb => ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  have hlP := lps_nil_grB' hb.1 hlps
  have htP := decode_of_eq_grB' (decodeE_ext p1.ext hty) hs1 hb.2
  simp [ConLeche.stringTyOk, ConstantInfo.toConstantVal, hlP, htP]

theorem listTyOkSh_run_grB' {s s' : σ} {cv : CValH} {cP : ConstantVal} {b : Bool}
    (hok : StateOK s) (hcv : (IndCtx.store s).decCV cv = some cP)
    (hrun : (Ind.listTyOkSh (some (.axiomInfo cv)) : AM σ Bool) s = .ok (b, s')) :
    PStep s s' ∧ (b = true → ConLeche.listTyOk (some (.axiomInfo cP)) = true) := by
  obtain ⟨-, hlps, hty⟩ := decCV_inv_grB' hcv
  simp only [Ind.listTyOkSh, CInfoH.toConstantVal, CInfoH.cv] at hrun
  rcases hp0 : cv.levelParams with _ | ⟨p, _ | ⟨q, rest⟩⟩
  case nil =>
    rw [hp0] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, fun h => by simp at h⟩
  case cons.cons =>
    rw [hp0] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, fun h => by simp at h⟩
  case cons.nil =>
    rw [hp0] at hrun
    have hp := hp0
    obtain ⟨pn, hlP, hpn⟩ := lps_single_grB' hp hlps
    obtain ⟨pl, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hpl⟩ := lnodeParam_run_grB' hok hpn k1
    obtain ⟨sp, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hsp⟩ := lnodeSucc_run_grB' p1.ok hpl k2
    obtain ⟨so, s3, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨p3, hso⟩ := internSortE_run_grB' p2.ok hsp k3
    have p13 := p1.trans (p2.trans p3)
    have hty3 := decodeE_ext p13.ext hty
    obtain ⟨t, s4, k4, z4⟩ := AM.bind_ok z3
    obtain ⟨rfl, -⟩ := tagOf_run_grB' p13.ok.wf hty3 k4
    rcases AM.ite_ok z4 with ⟨-, z5⟩ | ⟨-, z5⟩
    · obtain ⟨v, s5, k5, z6⟩ := AM.bind_ok z5
      obtain ⟨rfl, hv⟩ := view_run_grB' k5
      cases v
      case forallE d bd =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z6
        refine ⟨p13, fun hb => ?_⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        obtain ⟨et, eb, he, hd1, hd2⟩ := denote_forallE_inv_grB' p13.ok.wf hv hty3
        have h1 := decode_of_eq_grB' hd1 hso hb.1
        have h2 := decode_of_eq_grB' hd2 hso hb.2
        simp [ConLeche.listTyOk, ConstantInfo.toConstantVal, hlP, he, h1, h2]
      all_goals (obtain ⟨rfl, rfl⟩ := AM.pure_ok z6; exact ⟨p13, fun h => by simp at h⟩)
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok z5
      exact ⟨p13, fun h => by simp at h⟩

theorem listNilTyOkSh_run_grB' {s s' : σ} {cv : CValH} {cP : ConstantVal} {b : Bool}
    (hok : StateOK s) (hcv : (IndCtx.store s).decCV cv = some cP)
    (hrun : (Ind.listNilTyOkSh (some (.axiomInfo cv)) : AM σ Bool) s = .ok (b, s')) :
    PStep s s' ∧ (b = true → ConLeche.listNilTyOk (some (.axiomInfo cP)) = true) := by
  obtain ⟨-, hlps, hty⟩ := decCV_inv_grB' hcv
  simp only [Ind.listNilTyOkSh, CInfoH.toConstantVal, CInfoH.cv] at hrun
  rcases hp0 : cv.levelParams with _ | ⟨p, _ | ⟨q, rest⟩⟩
  case nil =>
    rw [hp0] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, fun h => by simp at h⟩
  case cons.cons =>
    rw [hp0] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, fun h => by simp at h⟩
  case cons.nil =>
    rw [hp0] at hrun
    have hp := hp0
    obtain ⟨pn, hlP, hpn⟩ := lps_single_grB' hp hlps
    obtain ⟨pl, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hpl⟩ := lnodeParam_run_grB' hok hpn k1
    obtain ⟨sp, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hsp⟩ := lnodeSucc_run_grB' p1.ok hpl k2
    obtain ⟨so, s3, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨p3, hso⟩ := internSortE_run_grB' p2.ok hsp k3
    obtain ⟨ps, s4, k4, z4⟩ := AM.bind_ok z3
    obtain ⟨p4, hps⟩ := lsNode1_run_grB' p3.ok (decodeL_ext (p2.ext.trans p3.ext) hpl) k4
    obtain ⟨li, s5, k5, z5⟩ := AM.bind_ok z4
    obtain ⟨p5, hli⟩ := internName_run_grB' ConLeche.listName p4.ok k5
    have p15 := p1.trans (p2.trans (p3.trans (p4.trans p5)))
    have hso5 := decodeE_ext (p4.trans p5).ext hso
    have hps5 := decodeLs_ext p5.ext hps
    have hty5 := decodeE_ext p15.ext hty
    have hwf := p15.ok.wf
    have fin : ∀ {x : Bool}, x = false →
        PStep s s5 ∧ (x = true → ConLeche.listNilTyOk (some (.axiomInfo cP)) = true) :=
      fun hx => ⟨p15, fun h => by rw [hx] at h; exact absurd h Bool.false_ne_true⟩
    obtain ⟨t, s6, k6, z6⟩ := AM.bind_ok z5
    obtain ⟨rfl, -⟩ := tagOf_run_grB' hwf hty5 k6
    rcases AM.ite_ok z6 with ⟨-, z7⟩ | ⟨-, z7⟩
    · obtain ⟨v, s7, k7, z8⟩ := AM.bind_ok z7
      obtain ⟨rfl, hv⟩ := view_run_grB' k7
      cases v
      case forallE d bd =>
        obtain ⟨et, eb, he, hd1, hd2⟩ := denote_forallE_inv_grB' hwf hv hty5
        dsimp only at z8
        rcases AM.ite_ok z8 with ⟨-, z9⟩ | ⟨hdne, z9⟩
        · obtain ⟨rfl, rfl⟩ := AM.pure_ok z9; exact fin rfl
        · have hds : d = so := by simpa using hdne
          have h1 := decode_of_eq_grB' hd1 hso5 hds
          obtain ⟨t2, s8, k8, z10⟩ := AM.bind_ok z9
          obtain ⟨rfl, -⟩ := tagOf_run_grB' hwf hd2 k8
          rcases AM.ite_ok z10 with ⟨-, z11⟩ | ⟨-, z11⟩
          · obtain ⟨v2, s9, k9, z12⟩ := AM.bind_ok z11
            obtain ⟨rfl, hv2⟩ := view_run_grB' k9
            cases v2
            case app f a =>
              obtain ⟨ef, ea, heb, hf, ha⟩ := denote_app_inv_grB' hwf hv2 hd2
              dsimp only at z12
              obtain ⟨t3, s10, k10, z13⟩ := AM.bind_ok z12
              obtain ⟨rfl, -⟩ := tagOf_run_grB' hwf hf k10
              rcases AM.ite_ok z13 with ⟨-, z14⟩ | ⟨-, z14⟩
              · obtain ⟨v3, s11, k11, z15⟩ := AM.bind_ok z14
                obtain ⟨rfl, hv3⟩ := view_run_grB' k11
                cases v3
                case const l1 us1 =>
                  obtain ⟨nm, ls, hef, hl1, hus1⟩ := denote_const_inv_grB' hwf hv3 hf
                  dsimp only at z15
                  obtain ⟨t4, s12, k12, z16⟩ := AM.bind_ok z15
                  obtain ⟨rfl, -⟩ := tagOf_run_grB' hwf ha k12
                  rcases AM.ite_ok z16 with ⟨-, z17⟩ | ⟨-, z17⟩
                  · obtain ⟨v4, s13, k13, z18⟩ := AM.bind_ok z17
                    obtain ⟨rfl, hv4⟩ := view_run_grB' k13
                    cases v4
                    case bvar j =>
                      have hea := denote_bvar_inv_grB' hwf hv4 ha
                      cases j
                      case zero =>
                        obtain ⟨rfl, rfl⟩ := AM.pure_ok z18
                        refine ⟨p15, fun hb => ?_⟩
                        simp only [Bool.and_eq_true, beq_iff_eq] at hb
                        have h3 := decodeN_of_eq_grB' hl1 hli hb.1
                        have h4 := decodeLs_of_eq_grB' hus1 hps5 hb.2
                        simp [ConLeche.listNilTyOk, ConstantInfo.toConstantVal, hlP, he, h1, heb,
                          hef, hea, h3, h4]
                      case succ j =>
                        obtain ⟨rfl, rfl⟩ := AM.pure_ok z18; exact fin rfl
                    all_goals ((try dsimp only at z18); obtain ⟨rfl, rfl⟩ := AM.pure_ok z18; exact fin rfl)
                  · obtain ⟨rfl, rfl⟩ := AM.pure_ok z17; exact fin rfl
                all_goals ((try dsimp only at z15); obtain ⟨rfl, rfl⟩ := AM.pure_ok z15; exact fin rfl)
              · obtain ⟨rfl, rfl⟩ := AM.pure_ok z14; exact fin rfl
            all_goals ((try dsimp only at z12); obtain ⟨rfl, rfl⟩ := AM.pure_ok z12; exact fin rfl)
          · obtain ⟨rfl, rfl⟩ := AM.pure_ok z11; exact fin rfl
      all_goals ((try dsimp only at z8); obtain ⟨rfl, rfl⟩ := AM.pure_ok z8; exact fin rfl)
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok z7; exact fin rfl

end LitShapeGRB

section LitShapeGRB2

theorem listConsTyOkSh_run_grB' {s s' : σ} {cv : CValH} {cP : ConstantVal} {b : Bool}
    (hok : StateOK s) (hcv : (IndCtx.store s).decCV cv = some cP)
    (hrun : (Ind.listConsTyOkSh (some (.axiomInfo cv)) : AM σ Bool) s = .ok (b, s')) :
    PStep s s' ∧ (b = true → ConLeche.listConsTyOk (some (.axiomInfo cP)) = true) := by
  obtain ⟨-, hlps, hty⟩ := decCV_inv_grB' hcv
  simp only [Ind.listConsTyOkSh, CInfoH.toConstantVal, CInfoH.cv] at hrun
  rcases hp0 : cv.levelParams with _ | ⟨p, _ | ⟨q, rest⟩⟩
  case nil =>
    rw [hp0] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, fun h => by simp at h⟩
  case cons.cons =>
    rw [hp0] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, fun h => by simp at h⟩
  case cons.nil =>
    rw [hp0] at hrun
    obtain ⟨pn, hlP, hpn⟩ := lps_single_grB' hp0 hlps
    obtain ⟨pl, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hpl⟩ := lnodeParam_run_grB' hok hpn k1
    obtain ⟨sp, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hsp⟩ := lnodeSucc_run_grB' p1.ok hpl k2
    obtain ⟨so, s3, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨p3, hso⟩ := internSortE_run_grB' p2.ok hsp k3
    obtain ⟨ps, s4, k4, z4⟩ := AM.bind_ok z3
    obtain ⟨p4, hps⟩ := lsNode1_run_grB' p3.ok (decodeL_ext (p2.ext.trans p3.ext) hpl) k4
    obtain ⟨li, s5, k5, z5⟩ := AM.bind_ok z4
    obtain ⟨p5, hli⟩ := internName_run_grB' ConLeche.listName p4.ok k5
    obtain ⟨b0, s6, k6, z6⟩ := AM.bind_ok z5
    obtain ⟨p6, hb0⟩ := bvarE_run_grB' p5.ok k6
    obtain ⟨b1, s7, k7, z7⟩ := AM.bind_ok z6
    obtain ⟨p7, hb1⟩ := bvarE_run_grB' p6.ok k7
    obtain ⟨b2, s8, k8, z8⟩ := AM.bind_ok z7
    obtain ⟨p8, hb2⟩ := bvarE_run_grB' p7.ok k8
    obtain ⟨l1, s9, k9, z9⟩ := AM.bind_ok z8
    obtain ⟨p9, hl1⟩ := internConstE_run_grB' p8.ok
      (decodeN_ext (p6.ext.trans (p7.ext.trans p8.ext)) hli)
      (decodeLs_ext (p5.ext.trans (p6.ext.trans (p7.ext.trans p8.ext))) hps) k9
    obtain ⟨dom3, s10, k10, z10⟩ := AM.bind_ok z9
    obtain ⟨p10, hdom3⟩ := internAppE_run_grB' p9.ok hl1
      (decodeE_ext (p8.ext.trans p9.ext) hb1) k10
    obtain ⟨cod3, s11, k11, z11⟩ := AM.bind_ok z10
    obtain ⟨p11, hcod3⟩ := internAppE_run_grB' p10.ok (decodeE_ext p10.ext hl1)
      (decodeE_ext (p9.ext.trans p10.ext) hb2) k11
    have p111 := p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans (p7.trans (p8.trans
      (p9.trans (p10.trans p11)))))))))
    have hx411 := p4.trans (p5.trans (p6.trans (p7.trans (p8.trans (p9.trans (p10.trans p11))))))
    have hso' := decodeE_ext hx411.ext hso
    have hb0' := decodeE_ext (p7.trans (p8.trans (p9.trans (p10.trans p11)))).ext hb0
    have hdom3' := decodeE_ext p11.ext hdom3
    have hty' := decodeE_ext p111.ext hty
    have hwf := p111.ok.wf
    have fin : ∀ {x : Bool}, x = false →
        PStep s s11 ∧ (x = true → ConLeche.listConsTyOk (some (.axiomInfo cP)) = true) :=
      fun hx => ⟨p111, fun h => by rw [hx] at h; exact absurd h Bool.false_ne_true⟩
    obtain ⟨t, s12, k12, z12⟩ := AM.bind_ok z11
    obtain ⟨rfl, -⟩ := tagOf_run_grB' hwf hty' k12
    rcases AM.ite_ok z12 with ⟨-, z13⟩ | ⟨-, z13⟩
    · obtain ⟨v, s13, k13, z14⟩ := AM.bind_ok z13
      obtain ⟨rfl, hv⟩ := view_run_grB' k13
      cases v
      case forallE d1 r1 =>
        obtain ⟨e1, f1, he, hd1, hr1⟩ := denote_forallE_inv_grB' hwf hv hty'
        dsimp only at z14
        rcases AM.ite_ok z14 with ⟨-, z15⟩ | ⟨hne1, z15⟩
        · obtain ⟨rfl, rfl⟩ := AM.pure_ok z15; exact fin rfl
        · have hq1 : d1 = so := by simpa using hne1
          have h1 := decode_of_eq_grB' hd1 hso' hq1
          obtain ⟨t2, s14, k14, z16⟩ := AM.bind_ok z15
          obtain ⟨rfl, -⟩ := tagOf_run_grB' hwf hr1 k14
          rcases AM.ite_ok z16 with ⟨-, z17⟩ | ⟨-, z17⟩
          · obtain ⟨v2, s15, k15, z18⟩ := AM.bind_ok z17
            obtain ⟨rfl, hv2⟩ := view_run_grB' k15
            cases v2
            case forallE d2 r2 =>
              obtain ⟨e2, f2, hf1, hd2, hr2⟩ := denote_forallE_inv_grB' hwf hv2 hr1
              dsimp only at z18
              rcases AM.ite_ok z18 with ⟨-, z19⟩ | ⟨hne2, z19⟩
              · obtain ⟨rfl, rfl⟩ := AM.pure_ok z19; exact fin rfl
              · have hq2 : d2 = b0 := by simpa using hne2
                have h2 := decode_of_eq_grB' hd2 hb0' hq2
                obtain ⟨t3, s16, k16, z20⟩ := AM.bind_ok z19
                obtain ⟨rfl, -⟩ := tagOf_run_grB' hwf hr2 k16
                rcases AM.ite_ok z20 with ⟨-, z21⟩ | ⟨-, z21⟩
                · obtain ⟨v3, s17, k17, z22⟩ := AM.bind_ok z21
                  obtain ⟨rfl, hv3⟩ := view_run_grB' k17
                  cases v3
                  case forallE d3 c3 =>
                    obtain ⟨e3, f3, hf2, hd3, hc3⟩ := denote_forallE_inv_grB' hwf hv3 hr2
                    obtain ⟨rfl, rfl⟩ := AM.pure_ok z22
                    refine ⟨p111, fun hb => ?_⟩
                    simp only [Bool.and_eq_true, beq_iff_eq] at hb
                    have h3 := decode_of_eq_grB' hd3 hdom3' hb.1
                    have h4 := decode_of_eq_grB' hc3 hcod3 hb.2
                    simp [ConLeche.listConsTyOk, ConstantInfo.toConstantVal, hlP, he, h1, hf1, h2,
                      hf2, h3, h4]
                  all_goals ((try dsimp only at z22); obtain ⟨rfl, rfl⟩ := AM.pure_ok z22; exact fin rfl)
                · obtain ⟨rfl, rfl⟩ := AM.pure_ok z21; exact fin rfl
            all_goals ((try dsimp only at z18); obtain ⟨rfl, rfl⟩ := AM.pure_ok z18; exact fin rfl)
          · obtain ⟨rfl, rfl⟩ := AM.pure_ok z17; exact fin rfl
      all_goals ((try dsimp only at z14); obtain ⟨rfl, rfl⟩ := AM.pure_ok z14; exact fin rfl)
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok z13; exact fin rfl

theorem stringOfByteArrayTyOkSh_run_grB' {s s' : σ} {cv : CValH} {cP : ConstantVal} {b : Bool}
    (hok : StateOK s) (hcv : (IndCtx.store s).decCV cv = some cP)
    (hrun : (Ind.stringOfByteArrayTyOkSh (some (.axiomInfo cv)) : AM σ Bool) s = .ok (b, s')) :
    PStep s s' ∧ (b = true → ConLeche.stringOfByteArrayTyOk (some (.axiomInfo cP)) = true) := by
  obtain ⟨-, hlps, hty⟩ := decCV_inv_grB' hcv
  simp only [Ind.stringOfByteArrayTyOkSh, CInfoH.toConstantVal, CInfoH.cv] at hrun
  obtain ⟨a1, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, n1⟩ := internName_run_grB' ConLeche.byteArrayName hok k1
  obtain ⟨a2, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨p2, e1⟩ := constESh_run_grB' p1.ok n1 k2
  obtain ⟨a3, s3, k3, z3⟩ := AM.bind_ok z2
  obtain ⟨p3, n2⟩ := internName_run_grB' ConLeche.byteArrayIsValidUTF8Name p2.ok k3
  obtain ⟨a4, s4, k4, z4⟩ := AM.bind_ok z3
  obtain ⟨p4, e2⟩ := constESh_run_grB' p3.ok n2 k4
  obtain ⟨a5, s5, k5, z5⟩ := AM.bind_ok z4
  obtain ⟨p5, e3⟩ := bvarE_run_grB' p4.ok k5
  obtain ⟨a6, s6, k6, z6⟩ := AM.bind_ok z5
  obtain ⟨p6, e4⟩ := internAppE_run_grB' p5.ok (decodeE_ext p5.ext e2) e3 k6
  obtain ⟨a7, s7, k7, z7⟩ := AM.bind_ok z6
  obtain ⟨p7, n3⟩ := internName_run_grB' ConLeche.stringName p6.ok k7
  obtain ⟨a8, s8, k8, z8⟩ := AM.bind_ok z7
  obtain ⟨p8, e5⟩ := constESh_run_grB' p7.ok n3 k8
  obtain ⟨a9, s9, k9, z9⟩ := AM.bind_ok z8
  obtain ⟨p9, e6⟩ := internForallEE_run_grB' p8.ok (decodeE_ext (p7.trans p8).ext e4) e5 k9
  obtain ⟨a10, s10, k10, z10⟩ := AM.bind_ok z9
  obtain ⟨p10, e7⟩ :=
    internForallEE_run_grB' p9.ok (decodeE_ext ((((((p3.trans p4).trans p5).trans p6).trans p7).trans p8).trans
    p9).ext e1) e6 k10
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z10
  have pA := (((((((((p1.trans p2).trans p3).trans p4).trans p5).trans p6).trans p7).trans p8).trans p9).trans p10)
  refine ⟨pA, fun hb => ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  have hlP := lps_nil_grB' hb.1 hlps
  have htP := decode_of_eq_grB' (decodeE_ext pA.ext hty) e7 hb.2
  simp [ConLeche.stringOfByteArrayTyOk, ConstantInfo.toConstantVal, hlP, htP]

theorem byteArrayTyOkSh_run_grB' {s s' : σ} {cv : CValH} {cP : ConstantVal} {b : Bool}
    (hok : StateOK s) (hcv : (IndCtx.store s).decCV cv = some cP)
    (hrun : (Ind.byteArrayTyOkSh (some (.axiomInfo cv)) : AM σ Bool) s = .ok (b, s')) :
    PStep s s' ∧ (b = true → ConLeche.byteArrayTyOk (some (.axiomInfo cP)) = true) := by
  obtain ⟨-, hlps, hty⟩ := decCV_inv_grB' hcv
  simp only [Ind.byteArrayTyOkSh, CInfoH.toConstantVal, CInfoH.cv] at hrun
  obtain ⟨h1, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hs1⟩ := sortOneSh_run_grB' hok k1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
  refine ⟨p1, fun hb => ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  have hlP := lps_nil_grB' hb.1 hlps
  have htP := decode_of_eq_grB' (decodeE_ext p1.ext hty) hs1 hb.2
  simp [ConLeche.byteArrayTyOk, ConstantInfo.toConstantVal, hlP, htP]

theorem uint8TyOkSh_run_grB' {s s' : σ} {cv : CValH} {cP : ConstantVal} {b : Bool}
    (hok : StateOK s) (hcv : (IndCtx.store s).decCV cv = some cP)
    (hrun : (Ind.uint8TyOkSh (some (.axiomInfo cv)) : AM σ Bool) s = .ok (b, s')) :
    PStep s s' ∧ (b = true → ConLeche.uint8TyOk (some (.axiomInfo cP)) = true) := by
  obtain ⟨-, hlps, hty⟩ := decCV_inv_grB' hcv
  simp only [Ind.uint8TyOkSh, CInfoH.toConstantVal, CInfoH.cv] at hrun
  obtain ⟨h1, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hs1⟩ := sortOneSh_run_grB' hok k1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
  refine ⟨p1, fun hb => ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  have hlP := lps_nil_grB' hb.1 hlps
  have htP := decode_of_eq_grB' (decodeE_ext p1.ext hty) hs1 hb.2
  simp [ConLeche.uint8TyOk, ConstantInfo.toConstantVal, hlP, htP]

theorem byteArrayMkTyOkSh_run_grB' {s s' : σ} {cv : CValH} {cP : ConstantVal} {b : Bool}
    (hok : StateOK s) (hcv : (IndCtx.store s).decCV cv = some cP)
    (hrun : (Ind.byteArrayMkTyOkSh (some (.axiomInfo cv)) : AM σ Bool) s = .ok (b, s')) :
    PStep s s' ∧ (b = true → ConLeche.byteArrayMkTyOk (some (.axiomInfo cP)) = true) := by
  obtain ⟨-, hlps, hty⟩ := decCV_inv_grB' hcv
  simp only [Ind.byteArrayMkTyOkSh, CInfoH.toConstantVal, CInfoH.cv] at hrun
  obtain ⟨a1, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, l1⟩ := zeroLevel_run_grB' hok k1
  obtain ⟨a2, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨p2, l2⟩ := lsNode1_run_grB' p1.ok l1 k2
  obtain ⟨a3, s3, k3, z3⟩ := AM.bind_ok z2
  obtain ⟨p3, n1⟩ := internName_run_grB' ConLeche.arrayName p2.ok k3
  obtain ⟨a4, s4, k4, z4⟩ := AM.bind_ok z3
  obtain ⟨p4, e1⟩ := internConstE_run_grB' p3.ok n1 (decodeLs_ext p3.ext l2) k4
  obtain ⟨a5, s5, k5, z5⟩ := AM.bind_ok z4
  obtain ⟨p5, n2⟩ := internName_run_grB' ConLeche.uint8Name p4.ok k5
  obtain ⟨a6, s6, k6, z6⟩ := AM.bind_ok z5
  obtain ⟨p6, e2⟩ := constESh_run_grB' p5.ok n2 k6
  obtain ⟨a7, s7, k7, z7⟩ := AM.bind_ok z6
  obtain ⟨p7, e3⟩ := internAppE_run_grB' p6.ok (decodeE_ext (p5.trans p6).ext e1) e2 k7
  obtain ⟨a8, s8, k8, z8⟩ := AM.bind_ok z7
  obtain ⟨p8, n3⟩ := internName_run_grB' ConLeche.byteArrayName p7.ok k8
  obtain ⟨a9, s9, k9, z9⟩ := AM.bind_ok z8
  obtain ⟨p9, e4⟩ := constESh_run_grB' p8.ok n3 k9
  obtain ⟨a10, s10, k10, z10⟩ := AM.bind_ok z9
  obtain ⟨p10, e5⟩ := internForallEE_run_grB' p9.ok (decodeE_ext (p8.trans p9).ext e3) e4 k10
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z10
  have pA := (((((((((p1.trans p2).trans p3).trans p4).trans p5).trans p6).trans p7).trans p8).trans p9).trans p10)
  refine ⟨pA, fun hb => ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  have hlP := lps_nil_grB' hb.1 hlps
  have htP := decode_of_eq_grB' (decodeE_ext pA.ext hty) e5 hb.2
  simp [ConLeche.byteArrayMkTyOk, ConstantInfo.toConstantVal, hlP, htP]

theorem uint8OfNatTyOkSh_run_grB' {s s' : σ} {cv : CValH} {cP : ConstantVal} {b : Bool}
    (hok : StateOK s) (hcv : (IndCtx.store s).decCV cv = some cP)
    (hrun : (Ind.uint8OfNatTyOkSh (some (.axiomInfo cv)) : AM σ Bool) s = .ok (b, s')) :
    PStep s s' ∧ (b = true → ConLeche.uint8OfNatTyOk (some (.axiomInfo cP)) = true) := by
  obtain ⟨-, hlps, hty⟩ := decCV_inv_grB' hcv
  simp only [Ind.uint8OfNatTyOkSh, CInfoH.toConstantVal, CInfoH.cv] at hrun
  obtain ⟨a1, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, n1⟩ := internName_run_grB' ConLeche.natName hok k1
  obtain ⟨a2, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨p2, e1⟩ := constESh_run_grB' p1.ok n1 k2
  obtain ⟨a3, s3, k3, z3⟩ := AM.bind_ok z2
  obtain ⟨p3, n2⟩ := internName_run_grB' ConLeche.uint8Name p2.ok k3
  obtain ⟨a4, s4, k4, z4⟩ := AM.bind_ok z3
  obtain ⟨p4, e2⟩ := constESh_run_grB' p3.ok n2 k4
  obtain ⟨a5, s5, k5, z5⟩ := AM.bind_ok z4
  obtain ⟨p5, e3⟩ := internForallEE_run_grB' p4.ok (decodeE_ext (p3.trans p4).ext e1) e2 k5
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z5
  have pA := ((((p1.trans p2).trans p3).trans p4).trans p5)
  refine ⟨pA, fun hb => ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  have hlP := lps_nil_grB' hb.1 hlps
  have htP := decode_of_eq_grB' (decodeE_ext pA.ext hty) e3 hb.2
  simp [ConLeche.uint8OfNatTyOk, ConstantInfo.toConstantVal, hlP, htP]

theorem arrayMkTyOkSh_run_grB' {s s' : σ} {cv : CValH} {cP : ConstantVal} {b : Bool}
    (hok : StateOK s) (hcv : (IndCtx.store s).decCV cv = some cP)
    (hrun : (Ind.arrayMkTyOkSh (some (.axiomInfo cv)) : AM σ Bool) s = .ok (b, s')) :
    PStep s s' ∧ (b = true → ConLeche.arrayMkTyOk (some (.axiomInfo cP)) = true) := by
  obtain ⟨-, hlps, hty⟩ := decCV_inv_grB' hcv
  simp only [Ind.arrayMkTyOkSh, CInfoH.toConstantVal, CInfoH.cv] at hrun
  rcases hp0 : cv.levelParams with _ | ⟨p, _ | ⟨q, rest⟩⟩
  case nil =>
    rw [hp0] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, fun h => by simp at h⟩
  case cons.cons =>
    rw [hp0] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, fun h => by simp at h⟩
  case cons.nil =>
    rw [hp0] at hrun
    obtain ⟨pn, hlP, hpn⟩ := lps_single_grB' hp0 hlps
    obtain ⟨a1, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, l1⟩ := lnodeParam_run_grB' hok hpn k1
    obtain ⟨a2, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, l2⟩ := lnodeSucc_run_grB' p1.ok l1 k2
    obtain ⟨a3, s3, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨p3, e1⟩ := internSortE_run_grB' p2.ok l2 k3
    obtain ⟨a4, s4, k4, z4⟩ := AM.bind_ok z3
    obtain ⟨p4, l3⟩ := lsNode1_run_grB' p3.ok (decodeL_ext (p2.trans p3).ext l1) k4
    obtain ⟨a5, s5, k5, z5⟩ := AM.bind_ok z4
    obtain ⟨p5, n1⟩ := internName_run_grB' ConLeche.listName p4.ok k5
    obtain ⟨a6, s6, k6, z6⟩ := AM.bind_ok z5
    obtain ⟨p6, e2⟩ := internConstE_run_grB' p5.ok n1 (decodeLs_ext p5.ext l3) k6
    obtain ⟨a7, s7, k7, z7⟩ := AM.bind_ok z6
    obtain ⟨p7, e3⟩ := bvarE_run_grB' p6.ok k7
    obtain ⟨a8, s8, k8, z8⟩ := AM.bind_ok z7
    obtain ⟨p8, e4⟩ := internAppE_run_grB' p7.ok (decodeE_ext p7.ext e2) e3 k8
    obtain ⟨a9, s9, k9, z9⟩ := AM.bind_ok z8
    obtain ⟨p9, n2⟩ := internName_run_grB' ConLeche.arrayName p8.ok k9
    obtain ⟨a10, s10, k10, z10⟩ := AM.bind_ok z9
    obtain ⟨p10, e5⟩ :=
      internConstE_run_grB' p9.ok n2 (decodeLs_ext ((((p5.trans p6).trans p7).trans p8).trans p9).ext l3) k10
    obtain ⟨a11, s11, k11, z11⟩ := AM.bind_ok z10
    obtain ⟨p11, e6⟩ := bvarE_run_grB' p10.ok k11
    obtain ⟨a12, s12, k12, z12⟩ := AM.bind_ok z11
    obtain ⟨p12, e7⟩ := internAppE_run_grB' p11.ok (decodeE_ext p11.ext e5) e6 k12
    obtain ⟨a13, s13, k13, z13⟩ := AM.bind_ok z12
    obtain ⟨p13, e8⟩ :=
      internForallEE_run_grB' p12.ok (decodeE_ext (((p9.trans p10).trans p11).trans p12).ext e4) e7 k13
    obtain ⟨a14, s14, k14, z14⟩ := AM.bind_ok z13
    obtain ⟨p14, e9⟩ :=
      internForallEE_run_grB' p13.ok (decodeE_ext (((((((((p4.trans p5).trans p6).trans p7).trans p8).trans p9).trans
      p10).trans p11).trans p12).trans p13).ext e1) e8 k14
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z14
    have pA :=
      (((((((((((((p1.trans p2).trans p3).trans p4).trans p5).trans p6).trans p7).trans p8).trans p9).trans
      p10).trans p11).trans p12).trans p13).trans p14)
    refine ⟨pA, fun hb => ?_⟩
    simp only [beq_iff_eq] at hb
    have htP := decode_of_eq_grB' (decodeE_ext pA.ext hty) e9 hb
    simp [ConLeche.arrayMkTyOk, ConstantInfo.toConstantVal, hlP, htP]

theorem arrayTyOkSh_run_grB' {s s' : σ} {cv : CValH} {cP : ConstantVal} {b : Bool}
    (hok : StateOK s) (hcv : (IndCtx.store s).decCV cv = some cP)
    (hrun : (Ind.arrayTyOkSh (some (.axiomInfo cv)) : AM σ Bool) s = .ok (b, s')) :
    PStep s s' ∧ (b = true → ConLeche.arrayTyOk (some (.axiomInfo cP)) = true) :=
  listTyOkSh_run_grB' hok hcv hrun

end LitShapeGRB2

theorem litRung_grB' {s s1 : σ} {cv : CValH} {cP : ConstantVal} {nm : ConLeche.Name} {h : Handle}
    (hok : StateOK s) (hcv : (IndCtx.store s).decCV cv = some cP)
    (hrun : (internName nm : AM σ Handle) s = .ok (h, s1)) :
    PStep s s1 ∧ (IndCtx.store s1).decCV cv = some cP ∧ ((cv.name == h) = true ↔ cP.name = nm) := by
  obtain ⟨p, hd⟩ := internName_run_grB' nm hok hrun
  have hc1 := decCV_ext p.ext hcv
  obtain ⟨hn, -, -⟩ := decCV_inv_grB' hc1
  have e := beq_decodeN p.ok.wf hn hd
  refine ⟨p, hc1, ?_⟩
  rw [← e, beq_iff_eq]

theorem litShapeOk_run_grB' {s s' : σ} {cv : CValH} {cP : ConstantVal} {b : Bool}
    (hok : StateOK s) (hcv : (IndCtx.store s).decCV cv = some cP)
    (hrun : (Ind.litShapeOk (.axiomInfo cv) : AM σ Bool) s = .ok (b, s')) :
    PStep s s' ∧ (b = true → ConLeche.litShapeOk (.axiomInfo cP) = true) := by
  simp only [Ind.litShapeOk, CInfoH.name, CInfoH.toConstantVal, CInfoH.cv, Ind.pinStringOfByteArray,
    Ind.pinListNil, Ind.pinListCons, Ind.pinByteArrayMk, Ind.pinArrayMk, Ind.pinUInt8OfNat] at hrun
  have hL : ConLeche.litShapeOk (.axiomInfo cP) = (
    if cP.name = ConLeche.natName then ConLeche.natIndOk (some (.indInfo cP {})) else
    if cP.name = ConLeche.natZeroName then ConLeche.natZeroOk (some (.ctorInfo cP 0 0 ConLeche.natName)) else
    if cP.name = ConLeche.natSuccName then ConLeche.natSuccOk (some (.ctorInfo cP 0 1 ConLeche.natName)) else
    if cP.name = ConLeche.stringName then ConLeche.stringTyOk (some (.axiomInfo cP)) else
    if cP.name = ConLeche.stringOfByteArrayName then ConLeche.stringOfByteArrayTyOk (some (.axiomInfo cP)) else
    if cP.name = ConLeche.listName then ConLeche.listTyOk (some (.axiomInfo cP)) else
    if cP.name = ConLeche.listNilName then ConLeche.listNilTyOk (some (.axiomInfo cP)) else
    if cP.name = ConLeche.listConsName then ConLeche.listConsTyOk (some (.axiomInfo cP)) else
    if cP.name = ConLeche.byteArrayName then ConLeche.byteArrayTyOk (some (.axiomInfo cP)) else
    if cP.name = ConLeche.byteArrayMkName then ConLeche.byteArrayMkTyOk (some (.axiomInfo cP)) else
    if cP.name = ConLeche.arrayName then ConLeche.arrayTyOk (some (.axiomInfo cP)) else
    if cP.name = ConLeche.arrayMkName then ConLeche.arrayMkTyOk (some (.axiomInfo cP)) else
    if cP.name = ConLeche.uint8Name then ConLeche.uint8TyOk (some (.axiomInfo cP)) else
    if cP.name = ConLeche.uint8OfNatName then ConLeche.uint8OfNatTyOk (some (.axiomInfo cP)) else
    true) := rfl
  rw [hL]
  obtain ⟨a1, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hc1, e1⟩ := litRung_grB' hok hcv k1
  rcases AM.ite_ok z1 with ⟨h1, w1⟩ | ⟨h1, y1⟩
  · obtain ⟨q, hq⟩ := natIndOkSh_run_grB' (capsP := {}) p1.ok hc1 w1
    refine ⟨p1.trans q, fun hb => ?_⟩
    rw [if_pos (e1.mp h1)]
    exact hq hb
  have n1 : ¬ cP.name = ConLeche.natName := fun h => h1 (e1.mpr h)
  obtain ⟨a2, s2, k2, z2⟩ := AM.bind_ok y1
  obtain ⟨p2, hc2, e2⟩ := litRung_grB' p1.ok hc1 k2
  have t2 := p1.trans p2
  rcases AM.ite_ok z2 with ⟨h2, w2⟩ | ⟨h2, y2⟩
  · obtain ⟨q, hq⟩ := natZeroOkSh_run_grB' (iP := ConLeche.natName) p2.ok hc2 w2
    refine ⟨t2.trans q, fun hb => ?_⟩
    rw [if_neg n1, if_pos (e2.mp h2)]
    exact hq hb
  have n2 : ¬ cP.name = ConLeche.natZeroName := fun h => h2 (e2.mpr h)
  obtain ⟨a3, s3, k3, z3⟩ := AM.bind_ok y2
  obtain ⟨p3, hc3, e3⟩ := litRung_grB' p2.ok hc2 k3
  have t3 := t2.trans p3
  rcases AM.ite_ok z3 with ⟨h3, w3⟩ | ⟨h3, y3⟩
  · obtain ⟨q, hq⟩ := natSuccOkSh_run_grB' (iP := ConLeche.natName) p3.ok hc3 w3
    refine ⟨t3.trans q, fun hb => ?_⟩
    rw [if_neg n1, if_neg n2, if_pos (e3.mp h3)]
    exact hq hb
  have n3 : ¬ cP.name = ConLeche.natSuccName := fun h => h3 (e3.mpr h)
  obtain ⟨a4, s4, k4, z4⟩ := AM.bind_ok y3
  obtain ⟨p4, hc4, e4⟩ := litRung_grB' p3.ok hc3 k4
  have t4 := t3.trans p4
  rcases AM.ite_ok z4 with ⟨h4, w4⟩ | ⟨h4, y4⟩
  · obtain ⟨q, hq⟩ := stringTyOkSh_run_grB' p4.ok hc4 w4
    refine ⟨t4.trans q, fun hb => ?_⟩
    rw [if_neg n1, if_neg n2, if_neg n3, if_pos (e4.mp h4)]
    exact hq hb
  have n4 : ¬ cP.name = ConLeche.stringName := fun h => h4 (e4.mpr h)
  obtain ⟨a5, s5, k5, z5⟩ := AM.bind_ok y4
  obtain ⟨p5, hc5, e5⟩ := litRung_grB' p4.ok hc4 k5
  have t5 := t4.trans p5
  rcases AM.ite_ok z5 with ⟨h5, w5⟩ | ⟨h5, y5⟩
  · obtain ⟨q, hq⟩ := stringOfByteArrayTyOkSh_run_grB' p5.ok hc5 w5
    refine ⟨t5.trans q, fun hb => ?_⟩
    rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_pos (e5.mp h5)]
    exact hq hb
  have n5 : ¬ cP.name = ConLeche.stringOfByteArrayName := fun h => h5 (e5.mpr h)
  obtain ⟨a6, s6, k6, z6⟩ := AM.bind_ok y5
  obtain ⟨p6, hc6, e6⟩ := litRung_grB' p5.ok hc5 k6
  have t6 := t5.trans p6
  rcases AM.ite_ok z6 with ⟨h6, w6⟩ | ⟨h6, y6⟩
  · obtain ⟨q, hq⟩ := listTyOkSh_run_grB' p6.ok hc6 w6
    refine ⟨t6.trans q, fun hb => ?_⟩
    rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_pos (e6.mp h6)]
    exact hq hb
  have n6 : ¬ cP.name = ConLeche.listName := fun h => h6 (e6.mpr h)
  obtain ⟨a7, s7, k7, z7⟩ := AM.bind_ok y6
  obtain ⟨p7, hc7, e7⟩ := litRung_grB' p6.ok hc6 k7
  have t7 := t6.trans p7
  rcases AM.ite_ok z7 with ⟨h7, w7⟩ | ⟨h7, y7⟩
  · obtain ⟨q, hq⟩ := listNilTyOkSh_run_grB' p7.ok hc7 w7
    refine ⟨t7.trans q, fun hb => ?_⟩
    rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_neg n6, if_pos (e7.mp h7)]
    exact hq hb
  have n7 : ¬ cP.name = ConLeche.listNilName := fun h => h7 (e7.mpr h)
  obtain ⟨a8, s8, k8, z8⟩ := AM.bind_ok y7
  obtain ⟨p8, hc8, e8⟩ := litRung_grB' p7.ok hc7 k8
  have t8 := t7.trans p8
  rcases AM.ite_ok z8 with ⟨h8, w8⟩ | ⟨h8, y8⟩
  · obtain ⟨q, hq⟩ := listConsTyOkSh_run_grB' p8.ok hc8 w8
    refine ⟨t8.trans q, fun hb => ?_⟩
    rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_neg n6, if_neg n7, if_pos (e8.mp h8)]
    exact hq hb
  have n8 : ¬ cP.name = ConLeche.listConsName := fun h => h8 (e8.mpr h)
  obtain ⟨a9, s9, k9, z9⟩ := AM.bind_ok y8
  obtain ⟨p9, hc9, e9⟩ := litRung_grB' p8.ok hc8 k9
  have t9 := t8.trans p9
  rcases AM.ite_ok z9 with ⟨h9, w9⟩ | ⟨h9, y9⟩
  · obtain ⟨q, hq⟩ := byteArrayTyOkSh_run_grB' p9.ok hc9 w9
    refine ⟨t9.trans q, fun hb => ?_⟩
    rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_neg n6, if_neg n7, if_neg n8, if_pos (e9.mp h9)]
    exact hq hb
  have n9 : ¬ cP.name = ConLeche.byteArrayName := fun h => h9 (e9.mpr h)
  obtain ⟨a10, s10, k10, z10⟩ := AM.bind_ok y9
  obtain ⟨p10, hc10, e10⟩ := litRung_grB' p9.ok hc9 k10
  have t10 := t9.trans p10
  rcases AM.ite_ok z10 with ⟨h10, w10⟩ | ⟨h10, y10⟩
  · obtain ⟨q, hq⟩ := byteArrayMkTyOkSh_run_grB' p10.ok hc10 w10
    refine ⟨t10.trans q, fun hb => ?_⟩
    rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_neg n6, if_neg n7, if_neg n8, if_neg n9,
      if_pos (e10.mp h10)]
    exact hq hb
  have n10 : ¬ cP.name = ConLeche.byteArrayMkName := fun h => h10 (e10.mpr h)
  obtain ⟨a11, s11, k11, z11⟩ := AM.bind_ok y10
  obtain ⟨p11, hc11, e11⟩ := litRung_grB' p10.ok hc10 k11
  have t11 := t10.trans p11
  rcases AM.ite_ok z11 with ⟨h11, w11⟩ | ⟨h11, y11⟩
  · obtain ⟨q, hq⟩ := arrayTyOkSh_run_grB' p11.ok hc11 w11
    refine ⟨t11.trans q, fun hb => ?_⟩
    rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_neg n6, if_neg n7, if_neg n8, if_neg n9,
      if_neg n10, if_pos (e11.mp h11)]
    exact hq hb
  have n11 : ¬ cP.name = ConLeche.arrayName := fun h => h11 (e11.mpr h)
  obtain ⟨a12, s12, k12, z12⟩ := AM.bind_ok y11
  obtain ⟨p12, hc12, e12⟩ := litRung_grB' p11.ok hc11 k12
  have t12 := t11.trans p12
  rcases AM.ite_ok z12 with ⟨h12, w12⟩ | ⟨h12, y12⟩
  · obtain ⟨q, hq⟩ := arrayMkTyOkSh_run_grB' p12.ok hc12 w12
    refine ⟨t12.trans q, fun hb => ?_⟩
    rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_neg n6, if_neg n7, if_neg n8, if_neg n9,
      if_neg n10, if_neg n11, if_pos (e12.mp h12)]
    exact hq hb
  have n12 : ¬ cP.name = ConLeche.arrayMkName := fun h => h12 (e12.mpr h)
  obtain ⟨a13, s13, k13, z13⟩ := AM.bind_ok y12
  obtain ⟨p13, hc13, e13⟩ := litRung_grB' p12.ok hc12 k13
  have t13 := t12.trans p13
  rcases AM.ite_ok z13 with ⟨h13, w13⟩ | ⟨h13, y13⟩
  · obtain ⟨q, hq⟩ := uint8TyOkSh_run_grB' p13.ok hc13 w13
    refine ⟨t13.trans q, fun hb => ?_⟩
    rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_neg n6, if_neg n7, if_neg n8, if_neg n9,
      if_neg n10, if_neg n11, if_neg n12, if_pos (e13.mp h13)]
    exact hq hb
  have n13 : ¬ cP.name = ConLeche.uint8Name := fun h => h13 (e13.mpr h)
  obtain ⟨a14, s14, k14, z14⟩ := AM.bind_ok y13
  obtain ⟨p14, hc14, e14⟩ := litRung_grB' p13.ok hc13 k14
  have t14 := t13.trans p14
  rcases AM.ite_ok z14 with ⟨h14, w14⟩ | ⟨h14, y14⟩
  · obtain ⟨q, hq⟩ := uint8OfNatTyOkSh_run_grB' p14.ok hc14 w14
    refine ⟨t14.trans q, fun hb => ?_⟩
    rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_neg n6, if_neg n7, if_neg n8, if_neg n9,
      if_neg n10, if_neg n11, if_neg n12, if_neg n13, if_pos (e14.mp h14)]
    exact hq hb
  have n14 : ¬ cP.name = ConLeche.uint8OfNatName := fun h => h14 (e14.mpr h)
  obtain ⟨rfl, rfl⟩ := AM.pure_ok y14
  refine ⟨t14, fun _ => ?_⟩
  rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_neg n6, if_neg n7, if_neg n8, if_neg n9,
    if_neg n10, if_neg n11, if_neg n12, if_neg n13, if_neg n14]

theorem checkConstantVal_crun_grB' {env : Env} {fe : EnvV} {μ : CheckMode} {s s' : σ} {cv : CValH}
    {c : ConstantVal} {aO aR aS : Bool} (henv : EnvWF env)
    (hok : CheckOK Pf env fe s) (hc : (IndCtx.store s).decCV cv = some c)
    (hrun : (Ind.checkConstantVal μ fe cv aO aR aS : AM σ Unit) s = .ok ((), s')) :
    CoreStep Pf env fe s s' ∧
      ConLeche.checkConstantVal (pureOps .verified) env c aO aR aS = .ok () ∧ resolves env c.type = true := by
  obtain ⟨hk', hx, hr⟩ := (hI (σ := σ)).ccv henv hok.kok hc hrun
  exact ⟨⟨⟨⟨(hI (σ := σ)).wf hk', (hI (σ := σ)).ctx hk'⟩, hk', hok.ext⟩, hx⟩, hr⟩

theorem classFormerTy_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (formers : List CValH) (formersP : List ConstantVal) (m : Ind.TargetMajor)
    (mP : ConLeche.TargetMajor) :
    CSpecF σ Pf env fe
      (fun st => formers.mapM (Store.decCV st) = some formersP ∧ dMajor st m = some mP)
      (Ind.classFormerTy .verified fe formers m) (fun st r v => Store.decodeE st r = some v)
      (ConLeche.classFormerTy (pureOps .verified) (mkFEnv env) formersP mP) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hcv, hm⟩ := hpre
  obtain ⟨hind, hlvls, -, -, -, -, hmem, -, -⟩ := dMajor_inv hm
  simp only [Ind.classFormerTy] at hrun
  simp only [ConLeche.classFormerTy, ← hmem]
  cases hmm : m.member with
  | some t =>
    rw [hmm] at hrun
    dsimp only at hrun ⊢
    have hj := mapM_option_getElem? (st := (IndCtx.store s₀)) hcv t
    rw [List.getD_eq_getElem?_getD]
    revert hrun
    cases hc : formers[t]? with
    | none =>
      intro hrun
      rw [hc] at hj
      have : formersP[t]? = none := hj
      rw [this, Option.getD_none]
      obtain ⟨p1, hi⟩ := intern_run_grB' (v := .e (.bvar 0)) hok.state trivial hrun
      exact ⟨p1.toCore hok, _, (mkBVar_spec hok.state.wf hi).2.2, FOk.pure _⟩
    | some cv =>
      intro hrun
      rw [hc] at hj
      obtain ⟨cvP, hcvP, hd⟩ := hj
      rw [hcvP, Option.getD_some]
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨CoreStep.refl hok, _, denoteCV_type_grB' hd, FOk.pure _⟩
  | none =>
    rw [hmm] at hrun
    dsimp only at hrun ⊢
    rw [mkFEnv_find?]
    obtain ⟨o, s1, kf, hrun⟩ := AM.bind_ok hrun
    obtain ⟨rfl, rfl⟩ := find?_run_grB' kf
    revert hrun
    cases hf : EnvV.findV (IndCtx.store s1) fe m.ind with
    | none =>
      intro hrun
      exact absurd hrun (fun hc => AM.fail_ok hc)
    | some ci =>
      intro hrun
      obtain ⟨c, hc, he⟩ := find_some_grB' ((hI (σ := σ)).view hok.kok) hind hf
      rw [he]
      cases ci with
      | indInfo cv caps =>
        obtain ⟨cvP, capsP, hcvP, hcaps, rfl⟩ := denoteCI_indInfo_inv hc
        have hwsT : Expr.WScoped 0 cvP.type :=
          Expr.WScoped.of_not_hasFvar (henv.consts _ (Env.find?_mem he)).1
        dsimp only at hrun ⊢
        obtain ⟨ty, s2, k1, z1⟩ := AM.bind_ok hrun
        obtain ⟨c1, tyP, hty, hF1⟩ := familyTelescope_specF (Pf := Pf) (fe := fe) henv cv cvP caps
          capsP hwsT s1 s2 ty hok ⟨hcvP, hcaps⟩ k1
        obtain ⟨c2, hr⟩ := instLPFast_cstep_grB' c1.ok
          (denoteNListE_ext_grB' c1.ext _ _ (decCV_inv_grB' hcvP).2.1)
          (denoteLs_ext_grB' hlvls c1.ext) hty z1
        refine ⟨c1.trans c2, _, hr, ?_⟩
        rw [mkFEnv_env]
        exact FOk.bind hF1 (FOk.pure _)
      | _ => exact absurd hrun (fun hc => AM.fail_ok hc)

theorem classConstOk_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env) (cv : CValH) (cP : ConstantVal) :
    CSpecF σ Pf env fe (fun st => Store.decCV st cv = some cP)
      (Ind.classConstOk .verified fe cv)
      (fun _ _ _ => Expr.WScoped 0 cP.type ∧ env.find? cP.name = none)
      (ConLeche.classConstOk (pureOps .verified) (mkFEnv env) cP) := by
  intro s₀ s' r hok hcv hrun
  obtain ⟨hnm, hlps, hty⟩ := decCV_inv_grB' hcv
  simp only [Ind.classConstOk] at hrun
  obtain ⟨o, s1, kf, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := find?_run_grB' kf
  obtain ⟨hdup, r1⟩ := AM.dguard_ok AM.Never.fail_any hrun
  have hfind : EnvV.findV (IndCtx.store s1) fe cv.name = none := by
    cases hf : EnvV.findV (IndCtx.store s1) fe cv.name with
    | none => rfl
    | some ci => rw [hf] at hdup; exact absurd rfl hdup
  have hfindP : env.find? cP.name = none :=
    find_none_grB' ((hI (σ := σ)).view hok.kok) hnm hfind
  obtain ⟨bl, s3, gL, rL⟩ := AM.bind_ok r1
  obtain ⟨pL, hbl⟩ := litShapeOk_run_grB' hok.state hcv gL
  obtain ⟨hshape, r4⟩ := AM.dunless_ok AM.Never.fail_any rL
  have hshapeP : ConLeche.litShapeOk (.axiomInfo cP) = true := hbl hshape
  have c3 := pL.toCore hok
  obtain ⟨hnod, r6⟩ := AM.dunless_ok AM.Never.fail_any r4
  have hnodP : ConLeche.Name.nodup cP.levelParams = true := by
    rw [← nameNodup_spec_grB' c3.ok.state.wf cv.levelParams cP.levelParams
      (denoteNListE_ext_grB' c3.ext _ _ hlps)]
    exact hnod
  obtain ⟨b5, s5, k5, r7⟩ := AM.bind_ok r6
  obtain ⟨p5, rfl⟩ := RC.looseBVarsBoundedFast_pstep c3.ok.state (denote_ext_grB' hty c3.ext) k5
  obtain ⟨hlbb, r8⟩ := AM.dunless_ok AM.Never.fail_any r7
  have hx35 := c3.ext.trans p5.ext
  obtain ⟨b6, s6, k6, r9⟩ := AM.bind_ok r8
  obtain ⟨p6, rfl⟩ := RC.hasFvarFast_pstep p5.ok (denote_ext_grB' hty hx35) k6
  obtain ⟨hfv, r10⟩ := AM.dguard_ok AM.Never.fail_any r9
  have hfvP : cP.type.hasFvar = false := by
    cases hb : cP.type.hasFvar with
    | false => rfl
    | true => rw [hb] at hfv; exact absurd rfl hfv
  have hws : Expr.WScoped 0 cP.type := ConLeche.Expr.WScoped.of_not_hasFvar hfvP
  have p56 := p5.trans p6
  have hx36 := c3.ext.trans p56.ext
  obtain ⟨b7, s7, k7, r11⟩ := AM.bind_ok r10
  obtain ⟨rfl, rfl⟩ := allLevelParamsDefined_run_siB' p6.ok
    (denoteNListE_ext_grB' hx36 _ _ hlps) (denote_ext_grB' hty hx36) k7
  obtain ⟨hlpd, r12⟩ := AM.dunless_ok AM.Never.fail_any r11
  have c7 := c3.trans (p56.toCore c3.ok)
  obtain ⟨b8, s8, k8, r13⟩ := AM.bind_ok r12
  obtain ⟨p8, -, rfl⟩ := constsResolveFFast_run_siB' c7.ok.state ((hI (σ := σ)).view c7.ok.kok)
    (denote_ext_grB' hty c7.ext) k8
  obtain ⟨hcr, r14⟩ := AM.dunless_ok (AM.Never.bind fun _ => AM.Never.fail_any) r13
  have hcr := constsResolve_of_resolves hcr
  have c8 := c7.trans (p8.toCore c7.ok)
  obtain ⟨stype, s9, k9, r15⟩ := AM.bind_ok r14
  obtain ⟨c9, w, hw, hww, hF9⟩ := infer_crun_grB' henv c8.ok (denote_ext_grB' hty c8.ext) hws k9
  obtain ⟨u, s10, k10, r16⟩ := AM.bind_ok r15
  obtain ⟨c10, uu, -, hF10⟩ := ensureSort_crun_grB' henv c9.ok hw hww k10
  obtain ⟨rfl, rfl⟩ := AM.pure_ok r16
  refine ⟨(c8.trans c9).trans c10, (), ⟨hws, hfindP⟩, ?_⟩
  simp only [ConLeche.classConstOk, mkFEnv_find?, hfindP, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, hshapeP, hnodP, hlbb, hfvP, hlpd,
    constsResolveF_eq, hcr, mkFEnv_env]
  exact FOk.seq (FOk.pure ()) (FOk.seq (FOk.pure ()) (FOk.seq (FOk.pure ()) (FOk.seq
    (FOk.pure ()) (FOk.seq (FOk.pure ()) (FOk.seq (FOk.pure ()) (FOk.seq (FOk.pure ())
      (FOk.seq (FOk.pure ()) (FOk.bind hF9 (FOk.bind hF10 (FOk.pure ()))))))))))

theorem classRecTyCheck_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (cvRi cvG : CValH) (cvRiP cvGP : ConstantVal)
    (hRi : Expr.WScoped 0 cvRiP.type) :
    CSpecF σ Pf env fe
      (fun st => Store.decCV st cvRi = some cvRiP ∧ Store.decCV st cvG = some cvGP)
      (Ind.classRecTyCheck .verified fe cvRi cvG)
      (fun _ _ _ => Expr.WScoped 0 cvGP.type ∧ env.find? cvGP.name = none)
      (ConLeche.classRecTyCheck (pureOps .verified) (mkFEnv env) cvRiP cvGP) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hRiD, hcvG⟩ := hpre
  simp only [Ind.classRecTyCheck] at hrun
  obtain ⟨_, s5, k5, z5⟩ := AM.bind_ok hrun
  obtain ⟨c5, _, ⟨hwG, hfrG⟩, hF5⟩ := classConstOk_spec (Pf := Pf) fe henv _ _ s₀ s5 _ hok hcvG k5
  obtain ⟨b, s6, k6, z6⟩ := AM.bind_ok z5
  obtain ⟨c6, hF6⟩ := defeq_crun_grB' henv c5.ok
    (decCV_inv_grB' (dExt_denoteCV c5.ext _ _ hRiD)).2.2
    (decCV_inv_grB' (dExt_denoteCV c5.ext _ _ hcvG)).2.2 hRi hwG k6
  obtain ⟨hb, z7⟩ := AM.dunless_ok (AM.Never.fail _) z6
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z7
  refine ⟨c5.trans c6, (), ⟨hwG, hfrG⟩, ?_⟩
  simp only [ConLeche.classRecTyCheck]
  subst hb
  exact FOk.bind hF5 (FOk.bind (by simpa [mkFEnv_env] using hF6)
    (by simp only [↓reduceIte]; exact FOk.pure ()))

theorem classRecTyOk_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (g : Ind.ClassGen) (gP : ConLeche.ClassGen) (k : Nat) (rc : Ind.RecShape)
    (rcP : ConLeche.RecShape) (cvRi : CValH) (cvRiP : ConstantVal) (c : Nat)
    (hRi : Expr.WScoped 0 cvRiP.type) :
    CSpecF σ Pf env fe
      (fun st => dClassGen st g = some gP ∧ dRec st rc = some rcP ∧
        Store.decCV st cvRi = some cvRiP)
      (Ind.classRecTyOk .verified fe g k rc cvRi c)
      (fun st r v => Store.decCV st r = some v ∧ Expr.WScoped 0 v.type ∧
        env.find? v.name = none)
      (ConLeche.classRecTyOk (pureOps .verified) (mkFEnv env) gP k rcP cvRiP c) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hg, hrc, hRiD⟩ := hpre
  obtain ⟨hnP, -, hcls, -, hsl, -, -, -⟩ := dClassGen_inv hg
  obtain ⟨hcvR, hrP, hmI, htgt, -⟩ := dRec_inv hrc
  have hsll : g.slots.length = gP.slots.length := (ConLeche.option_mapM_length hsl).symm
  simp only [Ind.classRecTyOk] at hrun
  simp only [ConLeche.classRecTyOk]
  obtain ⟨ci, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hci⟩ := targetMajorAt_spec g.cls gP.cls c s₀ s1 ci hok.state hcls k1
  obtain ⟨-, -, -, -, hnIdx, -, hmem, -, -⟩ := dMajor_inv hci
  obtain ⟨h1, z2⟩ := AM.dunless_ok AM.Never.fail_any z1
  obtain ⟨h2, z3⟩ := AM.dunless_ok AM.Never.fail_any z2
  have h1P : (rcP.tgt == (gP.cls.getD c default).member.getD k) = true := by
    rw [← htgt, ← hmem]; exact h1
  have h2P : (rcP.rP == gP.nP + gP.slots.length &&
      rcP.mI == rcP.rP + (gP.cls.getD c default).nIdx) = true := by
    rw [← hrP, ← hmI, ← hnP, ← hsll, ← hnIdx]; exact h2
  rw [ite_eq_left h1P, ite_eq_left h2P]
  obtain ⟨o, s4, k4, z4⟩ := AM.bind_ok z3
  obtain ⟨p4, ho⟩ := classGenRecTy_spec g gP c s1 s4 o p1.ok
    (dClassGen_ext p1.ext _ _ hg) k4
  cases o with
  | none => exact absurd z4 (fun hc => AM.fail_ok hc)
  | some gty =>
    obtain ⟨gtyP, hgty, hgtyd⟩ := ho
    rw [hgty]
    dsimp only at z4
    have p14 := p1.trans p4
    have c14 := p14.toCore hok
    have hcvG : Store.decCV (IndCtx.store s4) ⟨rc.cvR.name, rc.cvR.levelParams, gty⟩ =
        some { rcP.cvR with type := gtyP } := by
      obtain ⟨hnm4, hlps4, -⟩ := decCV_parts_grB' (dExt_denoteCV p14.ext _ _ hcvR)
      simp only [Store.decCV, CValH.levelParams, hnm4, hlps4, hgtyd]
      rfl
    obtain ⟨_, s5, k5, z5⟩ := AM.bind_ok z4
    obtain ⟨c5, _, ⟨hwG, hfrG⟩, hF5⟩ := classRecTyCheck_spec (Pf := Pf) fe henv _ _ _ _ hRi s4 s5 _
      c14.ok ⟨dExt_denoteCV c14.ext _ _ hRiD, hcvG⟩ k5
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z5
    refine ⟨c14.trans c5, _, ⟨dExt_denoteCV c5.ext _ _ hcvG, hwG, hfrG⟩, ?_⟩
    exact FOk.bind FOk.unwrapOr (FOk.bind hF5 (FOk.pure _))

theorem classRecTysOk_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (g : Ind.ClassGen) (gP : ConLeche.ClassGen) (k : Nat) :
    ∀ (recs : List Ind.RecShape) (recsP : List ConLeche.RecShape) (cvs : List CValH)
      (cvsP : List ConstantVal) (cls : List Nat), (∀ cv ∈ cvsP, Expr.WScoped 0 cv.type) →
    CSpecF σ Pf env fe
      (fun st => dClassGen st g = some gP ∧ recs.mapM (dRec st) = some recsP ∧
        cvs.mapM (Store.decCV st) = some cvsP)
      (Ind.classRecTysOk .verified fe g k recs cvs cls)
      (fun st r v => r.mapM (Store.decCV st) = some v ∧ ∀ cv ∈ v, env.find? cv.name = none)
      (ConLeche.classRecTysOk (pureOps .verified) (mkFEnv env) gP k recsP cvsP cls) := by
  intro recs
  induction recs with
  | nil =>
    intro recsP cvs cvsP cls _ s₀ s' r hok hpre hrun
    obtain ⟨-, hrecs, -⟩ := hpre
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hrecs
    subst hrecs
    simp only [Ind.classRecTysOk] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, [], ⟨rfl, (fun _ h => nomatch h)⟩, by
      simp only [ConLeche.classRecTysOk]; exact FOk.pure _⟩
  | cons rc recs ih =>
    intro recsP cvs cvsP cls hw s₀ s' r hok hpre hrun
    obtain ⟨hg, hrecs, hcvs⟩ := hpre
    obtain ⟨rcP, recsP', rfl, hrc, hrecs'⟩ := mapM_option_cons_inv hrecs
    match cvs, cvsP, cls, hcvs, hw, hrun with
    | [], _, _, _, _, hrun =>
      simp only [Ind.classRecTysOk] at hrun
      exact absurd hrun (fun hc => AM.fail_ok hc)
    | _ :: _, _, [], _, _, hrun =>
      simp only [Ind.classRecTysOk] at hrun
      exact absurd hrun (fun hc => AM.fail_ok hc)
    | cvRi :: cvs', cvsP, c :: cs, hcvs, hw, hrun =>
      obtain ⟨cvRiP, cvsP', rfl, hRi, hcvs'⟩ := mapM_option_cons_inv hcvs
      simp only [Ind.classRecTysOk] at hrun
      obtain ⟨x, s1, k1, z1⟩ := AM.bind_ok hrun
      obtain ⟨c1, xP, ⟨hx, -, hfx⟩, hF1⟩ := classRecTyOk_spec (Pf := Pf) fe henv g gP k rc rcP cvRi cvRiP c
        (hw _ List.mem_cons_self) s₀ s1 x hok ⟨hg, hrc, hRi⟩ k1
      obtain ⟨xs, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨c2, xsP, ⟨hxs, hfxs⟩, hF2⟩ := ih recsP' cvs' cvsP' cs
        (fun cv h => hw cv (List.mem_cons_of_mem _ h)) s1 s2 xs c1.ok
        ⟨dClassGen_ext c1.ext _ _ hg, dRec_ext.list c1.ext _ _ hrecs',
          dExt_denoteCV.list c1.ext _ _ hcvs'⟩ k2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
      refine ⟨c1.trans c2, xP :: xsP, ⟨?_, ?_⟩, ?_⟩
      · simp only [List.mapM_cons, dExt_denoteCV c2.ext _ _ hx, hxs, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def]
      · intro cv hcv
        rcases List.mem_cons.mp hcv with rfl | hcv
        · exact hfx
        · exact hfxs cv hcv
      · simp only [ConLeche.classRecTysOk]
        exact FOk.bind hF1 (FOk.bind hF2 (FOk.pure _))

@[expose] def DomPass (envR env₂ : Env) (pushed : List ConLeche.Name) : Prop :=
  (∀ n, (envR.find? n).isSome = true → pushed.contains n = false →
    (env₂.find? n).isSome = true) ∧
  ∀ n ∈ ConLeche.litGuardNames, pushed.contains n = false

theorem DomPass.resolve {envR env₂ : Env} {pushed : List ConLeche.Name}
    (h : DomPass envR env₂ pushed) :
    ∀ b : Expr, b.constsResolve envR = true → b.mentionsAnyConst pushed = false →
      b.constsResolve env₂ = true := by
  have hl : ∀ n ∈ ConLeche.litGuardNames, (envR.find? n).isSome = true →
      (env₂.find? n).isSome = true := fun n hn hs => h.1 n hs (h.2 n hn)
  intro b
  induction b with
  | bvar => intro _ _; rfl
  | sort => intro _ _; rfl
  | lit l =>
    intro h1 _
    cases l <;> simp only [Expr.constsResolve, strLitStored, byteLitStored, natLitStored, Bool.and_eq_true] at h1 ⊢ <;>
      simp only [ConLeche.litGuardNames, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hl <;> grind
  | const n _ =>
    intro h1 h2
    simp only [Expr.constsResolve, Expr.mentionsAnyConst] at h1 h2 ⊢
    exact h.1 n h1 h2
  | fvar _ ty ih =>
    intro h1 h2
    simp only [Expr.constsResolve, Expr.mentionsAnyConst] at h1 h2 ⊢
    exact ih h1 h2
  | app f a ihf iha =>
    intro h1 h2
    simp only [Expr.constsResolve, Expr.mentionsAnyConst, Bool.and_eq_true,
      Bool.or_eq_false_iff] at h1 h2 ⊢
    exact ⟨ihf h1.1 h2.1, iha h1.2 h2.2⟩
  | lam ty body iht ihb =>
    intro h1 h2
    simp only [Expr.constsResolve, Expr.mentionsAnyConst, Bool.and_eq_true,
      Bool.or_eq_false_iff] at h1 h2 ⊢
    exact ⟨iht h1.1 h2.1, ihb h1.2 h2.2⟩
  | forallE ty body iht ihb =>
    intro h1 h2
    simp only [Expr.constsResolve, Expr.mentionsAnyConst, Bool.and_eq_true,
      Bool.or_eq_false_iff] at h1 h2 ⊢
    exact ⟨iht h1.1 h2.1, ihb h1.2 h2.2⟩
  | letE ty v body iht ihv ihb =>
    intro h1 h2
    simp only [Expr.constsResolve, Expr.mentionsAnyConst, Bool.and_eq_true,
      Bool.or_eq_false_iff] at h1 h2 ⊢
    exact ⟨⟨iht h1.1.1 h2.1.1, ihv h1.1.2 h2.1.2⟩, ihb h1.2 h2.2⟩
  | proj sn _ e ih =>
    intro h1 h2
    simp only [Expr.constsResolve, Expr.mentionsAnyConst, Bool.and_eq_true,
      Bool.or_eq_false_iff] at h1 h2 ⊢
    exact ⟨h.1 sn h1.1 h2.1, ih h1.2 h2.2⟩

theorem DomPass.resolve_all {envR env₂ : Env} {pushed : List ConLeche.Name}
    (h : DomPass envR env₂ pushed) {bs : List Expr}
    (hb : bs.all (fun b => resolves envR b && !b.mentionsAnyConst pushed) = true) :
    bs.all (fun b => b.constsResolve env₂) = true := by
  rw [List.all_eq_true] at hb ⊢
  intro b hm
  have := hb b hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact h.resolve b (constsResolve_of_resolves this.1) this.2

theorem allM_domains_resolve {env : Env} {fe : EnvV} (pushed : List Handle)
    (pushedP : List ConLeche.Name) :
    ∀ (bs : List Handle) (bsP : List Expr) (s₀ s' : σ)
      (b : Bool), ReadOK Pf env fe s₀ → denoteNList (IndCtx.store s₀) pushed = some pushedP →
      denoteEList (IndCtx.store s₀) bs = some bsP →
      List.allM (m := AM σ) (fun b => do
          if ← Ind.constsResolveFFast fe b then pure !(← Ind.mentionsAnyConst pushed b)
          else pure false) bs s₀ = .ok (b, s') →
      PStep s₀ s' ∧
        b = bsP.all (fun b => resolves env b && !b.mentionsAnyConst pushedP) := by
  intro bs
  induction bs with
  | nil =>
    intro bsP s₀ s' b hok _ hbs hrun
    simp only [denoteEList, Option.some.injEq] at hbs
    subst hbs
    simp only [List.allM] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok.state, rfl⟩
  | cons e es ih =>
    intro bsP s₀ s' b hok hpu hbs hrun
    simp only [denoteEList] at hbs
    cases he : Store.decodeE (IndCtx.store s₀) e with
    | none => rw [he] at hbs; simp at hbs
    | some eP =>
      cases hes : denoteEList (IndCtx.store s₀) es with
      | none => rw [he, hes] at hbs; simp at hbs
      | some esP =>
        rw [he, hes] at hbs
        obtain rfl := (Option.some.inj hbs).symm
        simp only [List.allM] at hrun
        obtain ⟨c, s1, k1, z1⟩ := AM.bind_ok hrun
        have hel : PStep s₀ s1 ∧ c = (resolves env eP && !eP.mentionsAnyConst pushedP) := by
          obtain ⟨cr, s1a, k1a, z1a⟩ := AM.bind_ok k1
          obtain ⟨p1, -, rfl⟩ := constsResolveFFast_run_siB' hok.state hok.ienv he k1a
          cases hc : resolves env eP with
          | false =>
            rw [hc] at z1a
            obtain ⟨rfl, rfl⟩ := AM.pure_ok z1a
            exact ⟨p1, by simp only [Bool.false_and]⟩
          | true =>
            rw [hc] at z1a
            simp only [↓reduceIte] at z1a
            obtain ⟨m, s2, k2, z2⟩ := AM.bind_ok z1a
            obtain ⟨p2, hm⟩ := mentionsAnyConst_spec pushed pushedP e eP s1a s2 m p1.ok
              ⟨denoteNListE_ext_grB' p1.ext _ _ hpu, denote_ext_grB' he p1.ext⟩ k2
            obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
            refine ⟨p1.trans p2, ?_⟩
            simp only [RV] at hm
            rw [hm, Bool.true_and]
        obtain ⟨p1, hc⟩ := hel
        cases c with
        | false =>
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
          refine ⟨p1, ?_⟩
          simp only [List.all_cons, ← hc, Bool.false_and]
        | true =>
          obtain ⟨p2, hb⟩ := ih esP s1 s' b (ReadOK.pstep_grB' hok p1)
            (denoteNListE_ext_grB' p1.ext _ _ hpu) (denoteEList_extP_grB' p1.ext _ _ hes) z1
          refine ⟨p1.trans p2, ?_⟩
          simp only [List.all_cons, ← hc, Bool.true_and, hb]

theorem classRuleCheck_spec {envR env₂ : Env} (feR : EnvV) (pushed : List Handle)
    (pushedP : List ConLeche.Name) (hdp : DomPass envR env₂ pushedP)
    (henvR : EnvWF envR)
    (cvR : CValH) (cvRP : ConstantVal) (n : Nat) (gen : Handle)
    (genP : Expr) :
    CSpecF σ Pf envR feR
      (fun st => Store.decCV st cvR = some cvRP ∧ Store.decodeE st gen = some genP ∧
        denoteNList st pushed = some pushedP)
      (Ind.classRuleCheck .verified feR pushed cvR n gen) (fun _ _ _ => resolves envR genP = true)
      (ConLeche.classRuleCheck (pureOps .verified) (mkFEnv env₂) (mkFEnv envR) cvRP n
        genP) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hcv, hgen, hie₂⟩ := hpre
  obtain ⟨-, hlps, -⟩ := decCV_inv_grB' hcv
  simp only [Ind.classRuleCheck] at hrun
  obtain ⟨b1, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, rfl⟩ := RC.looseBVarsBoundedFast_pstep hok.state hgen k1
  obtain ⟨hlb, z2⟩ := AM.dunless_ok AM.Never.fail_any z1
  obtain ⟨b2, s2, k2, z3⟩ := AM.bind_ok z2
  obtain ⟨p2, rfl⟩ := RC.hasFvarFast_pstep p1.ok (denote_ext_grB' hgen p1.ext) k2
  obtain ⟨hfv, z4⟩ := AM.dguard_ok AM.Never.fail_any z3
  have hfvP : genP.hasFvar = false := by
    cases hb : genP.hasFvar with
    | false => rfl
    | true => rw [hb] at hfv; exact absurd rfl hfv
  have hws : Expr.WScoped 0 genP := ConLeche.Expr.WScoped.of_not_hasFvar hfvP
  have p12 := p1.trans p2
  obtain ⟨b3, s3, k3, z5⟩ := AM.bind_ok z4
  obtain ⟨rfl, rfl⟩ := allLevelParamsDefined_run_siB' p2.ok
    (denoteNListE_ext_grB' p12.ext _ _ hlps) (denote_ext_grB' hgen p12.ext) k3
  obtain ⟨hlp, z6⟩ := AM.dunless_ok AM.Never.fail_any z5
  have c13 := p12.toCore hok
  obtain ⟨b4, s4, k4, z7⟩ := AM.bind_ok z6
  obtain ⟨p4, -, rfl⟩ := constsResolveFFast_run_siB' c13.ok.state ((hI (σ := σ)).view c13.ok.kok)
    (denote_ext_grB' hgen c13.ext) k4
  obtain ⟨hcr, z8⟩ := AM.dunless_ok (AM.Never.bind fun _ => AM.Never.fail_any) z7
  have hres := hcr
  have hcr := constsResolve_of_resolves hcr
  have c14 := c13.trans (p4.toCore c13.ok)
  obtain ⟨ty, s5, k5, z9⟩ := AM.bind_ok z8
  obtain ⟨c5, w, -, -, hF5⟩ := infer_crun_grB' henvR c14.ok (denote_ext_grB' hgen c14.ext) hws k5
  obtain ⟨u6, s6, k6, z10⟩ := AM.bind_ok z9
  obtain ⟨hok6, hi6, hst6⟩ := (c5.ok.toR).flush k6
  have c56 : CoreStep Pf envR feR s5 s6 := ⟨hok6, by rw [hst6]; exact Store.Ext.refl _⟩
  have c16 := (c14.trans c5).trans c56
  obtain ⟨q, s7, k7, z11⟩ := AM.bind_ok z10
  obtain ⟨hs7, hq⟩ := SRBgrB.stripLams_pstep_srB' n hok6.state (denote_ext_grB' hgen c16.ext) k7
  rw [hs7] at z11
  cases q with
  | none => exact absurd z11 (fun hc => AM.fail_ok hc)
  | some q =>
    obtain ⟨rbs, body⟩ := q
    obtain ⟨rbsP, bodyP, hsl, hrbs, -⟩ := SRBgrB.denoteOpen_some_inv_srB' hq
    dsimp only at z11
    obtain ⟨b8, s8, k8, z12⟩ := AM.bind_ok z11
    obtain ⟨p8, rfl⟩ := allM_domains_resolve (Pf := Pf) pushed pushedP rbs rbsP s6 s8 _ hok6.toR
      (denoteNListE_ext_grB' c16.ext _ _ hie₂) hrbs k8
    obtain ⟨hdom, z13⟩ := AM.dunless_ok (AM.Never.bind fun _ => AM.Never.fail _) z12
    have c18 := c16.trans (p8.toCore hok6)
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z13
    refine ⟨c18, (), hres, ?_⟩
    have h1P : (genP.looseBVarsBounded 0 && !genP.hasFvar) = true := by
      simp only [hlb, hfvP, Bool.not_false, Bool.and_self]
    simp only [ConLeche.classRuleCheck, h1P, hlp, constsResolveF_eq, hcr,
      mkFEnv_env, hsl, ↓reduceIte]
    refine FOk.bind hF5 (FOk.bind FOk.unwrapOr ?_)
    dsimp only
    rw [ite_eq_left (hdp.resolve_all hdom)]
    exact FOk.pure _

theorem classRuleOk_spec {envR env₂ : Env} (feR : EnvV) (pushed : List Handle)
    (pushedP : List ConLeche.Name) (hdp : DomPass envR env₂ pushedP)
    (henvR : EnvWF envR)
    (cvR : CValH) (cvRP : ConstantVal) (n : Nat) (gen : Handle)
    (genP : Expr) :
    CSpecF σ Pf envR feR
      (fun st => Store.decCV st cvR = some cvRP ∧ Store.decodeE st gen = some genP ∧
        denoteNList st pushed = some pushedP)
      (Ind.classRuleOk .verified feR pushed cvR n gen) (fun st r v => Store.decodeE st r = some v ∧
        resolves envR v = true)
      (ConLeche.classRuleOk (pureOps .verified) (mkFEnv env₂) (mkFEnv envR) cvRP n
        genP) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hcv, hgen, hie₂⟩ := hpre
  simp only [Ind.classRuleOk] at hrun
  obtain ⟨_, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨c1, _, hres, hF1⟩ := classRuleCheck_spec (Pf := Pf) feR pushed pushedP hdp henvR _ _ n _ genP s₀ s1 _ hok
    ⟨hcv, hgen, hie₂⟩ k1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
  refine ⟨c1, genP, ⟨denote_ext_grB' hgen c1.ext, hres⟩, ?_⟩
  simp only [ConLeche.classRuleOk]
  exact FOk.bind hF1 (FOk.pure _)

theorem classRulesOk_spec {envR env₂ : Env} (feR : EnvV) (pushed : List Handle)
    (pushedP : List ConLeche.Name) (hdp : DomPass envR env₂ pushedP)
    (henvR : EnvWF envR)
    (g : Ind.ClassGen) (gP : ConLeche.ClassGen) (recCls : List Nat)
    (cvGs : List CValH) (cvGsP : List ConstantVal) (cvR : CValH)
    (cvRP : ConstantVal) (c : Nat) :
    ∀ (xs : List Ind.ClassCtor) (xsP : List ConLeche.ClassCtor),
    CSpecF σ Pf envR feR
      (fun st => dClassGen st g = some gP ∧ cvGs.mapM (Store.decCV st) = some cvGsP ∧
        Store.decCV st cvR = some cvRP ∧ xs.mapM (dClassCtor st) = some xsP ∧
        denoteNList st pushed = some pushedP)
      (Ind.classRulesOk .verified feR pushed g recCls cvGs cvR c xs)
      (fun st r v => denoteEList st r = some v ∧ ∀ x ∈ v, resolves envR x = true)
      (ConLeche.classRulesOk (pureOps .verified) (mkFEnv env₂) (mkFEnv envR) gP
        (ConLeche.classRecOf recCls cvGsP) cvRP c xsP) := by
  intro xs
  induction xs with
  | nil =>
    intro xsP s₀ s' r hok hpre hrun
    obtain ⟨-, -, -, hxs, -⟩ := hpre
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hxs
    subst hxs
    simp only [Ind.classRulesOk] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, [], ⟨rfl, (fun _ h => nomatch h)⟩, by simp only [ConLeche.classRulesOk]; exact FOk.pure _⟩
  | cons x xs ih =>
    intro xsP s₀ s' r hok hpre hrun
    obtain ⟨hg, hcvs, hcvR, hxs, hie⟩ := hpre
    obtain ⟨xP, xsP', rfl, hx, hxs'⟩ := mapM_option_cons_inv hxs
    obtain ⟨hnP, -, -, -, hsl, -, -, -⟩ := dClassGen_inv hg
    have hsll : g.slots.length = gP.slots.length := (ConLeche.option_mapM_length hsl).symm
    have hnF := (dClassCtor_inv hx).2.1
    obtain ⟨-, hlps, -⟩ := decCV_inv_grB' hcvR
    simp only [Ind.classRulesOk] at hrun
    simp only [ConLeche.classRulesOk]
    obtain ⟨rl, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hrl⟩ := paramLevels_spec _ _ s₀ s1 rl hok.state hlps k1
    obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, ho⟩ := classGenRule_spec g gP recCls cvGs cvGsP rl _ c x xP s1 s2 o p1.ok
      ⟨dClassGen_ext p1.ext _ _ hg, dClassCtor_ext p1.ext _ _ hx,
        dExt_denoteCV.list p1.ext _ _ hcvs, hrl⟩ k2
    have c12 := (p1.trans p2).toCore hok
    cases o with
    | none => exact absurd z2 (fun hc => AM.fail_ok hc)
    | some gen =>
      obtain ⟨genP, hgenP, hgen⟩ := ho
      dsimp only at z2
      obtain ⟨r1, s3, k3, z3⟩ := AM.bind_ok z2
      rw [hnP, hsll, hnF] at k3
      obtain ⟨c3, r1P, ⟨hr1, hres1⟩, hF3⟩ := classRuleOk_spec (Pf := Pf) feR pushed pushedP hdp henvR cvR cvRP _
        gen genP s2 s3 r1 c12.ok
        ⟨dExt_denoteCV c12.ext _ _ hcvR, hgen, denoteNListE_ext_grB' c12.ext _ _ hie⟩ k3
      have c13 := c12.trans c3
      obtain ⟨rs, s4, k4, z4⟩ := AM.bind_ok z3
      obtain ⟨c4, rsP, ⟨hrs, hress⟩, hF4⟩ := ih xsP' s3 s4 rs c3.ok
        ⟨dClassGen_ext c13.ext _ _ hg, dExt_denoteCV.list c13.ext _ _ hcvs,
          dExt_denoteCV c13.ext _ _ hcvR, dClassCtor_ext.list c13.ext _ _ hxs',
          denoteNListE_ext_grB' c13.ext _ _ hie⟩ k4
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z4
      refine ⟨c13.trans c4, r1P :: rsP, ⟨?_, ?_⟩, ?_⟩
      · simp only [denoteEList, denote_ext_grB' hr1 c4.ext, hrs]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hres1
        · exact hress x hx
      · rw [hgenP]
        exact FOk.bind FOk.unwrapOr (FOk.bind hF3 (FOk.bind hF4 (FOk.pure _)))

theorem classRecsRulesOk_spec {envR env₂ : Env} (feR : EnvV) (pushed : List Handle)
    (pushedP : List ConLeche.Name) (hdp : DomPass envR env₂ pushedP)
    (henvR : EnvWF envR)
    (g : Ind.ClassGen) (gP : ConLeche.ClassGen) (recCls : List Nat)
    (cvGs : List CValH) (cvGsP : List ConstantVal) :
    ∀ (cvs : List CValH) (cvsP : List ConstantVal) (cs : List Nat),
    CSpecF σ Pf envR feR
      (fun st => dClassGen st g = some gP ∧ cvGs.mapM (Store.decCV st) = some cvGsP ∧
        cvs.mapM (Store.decCV st) = some cvsP ∧
        denoteNList st pushed = some pushedP)
      (Ind.classRecsRulesOk .verified feR pushed g recCls cvGs cvs cs)
      (fun st r v => r.mapM (dRecOut st) = some v ∧ (∀ t ∈ v, ∀ x ∈ t.2.2, resolves envR x = true) ∧
        v.map (·.1) = (cvsP.zip cs).map (·.1))
      (ConLeche.classRecsRulesOk (pureOps .verified) (mkFEnv env₂) (mkFEnv envR) gP
        (ConLeche.classRecOf recCls cvGsP) cvsP cs) := by
  intro cvs
  induction cvs with
  | nil =>
    intro cvsP cs s₀ s' r hok hpre hrun
    obtain ⟨-, -, hcvs, -⟩ := hpre
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hcvs
    subst hcvs
    simp only [Ind.classRecsRulesOk] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, [], ⟨rfl, (fun _ h => nomatch h), rfl⟩,
      by simp only [ConLeche.classRecsRulesOk]; exact FOk.pure _⟩
  | cons cvG cvs ih =>
    intro cvsP cs s₀ s' r hok hpre hrun
    obtain ⟨hg, hcvGs, hcvs, hie⟩ := hpre
    obtain ⟨cvGP, cvsP', rfl, hcvG, hcvs'⟩ := mapM_option_cons_inv hcvs
    cases cs with
    | nil =>
      simp only [Ind.classRecsRulesOk] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨CoreStep.refl hok, [], ⟨rfl, (fun _ h => nomatch h), rfl⟩,
        by simp only [ConLeche.classRecsRulesOk]; exact FOk.pure _⟩
    | cons c cs =>
      obtain ⟨-, -, hcls, -, -, hctors, -, -⟩ := dClassGen_inv hg
      have hxs : (g.ctors.getD c []).mapM (dClassCtor (IndCtx.store s₀)) = some (gP.ctors.getD c []) := by
        have hcj := mapM_option_getElem? (st := (IndCtx.store s₀)) hctors c
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        cases hc : g.ctors[c]? with
        | none =>
          rw [hc] at hcj
          have : gP.ctors[c]? = none := hcj
          rw [this]; rfl
        | some xs =>
          rw [hc] at hcj
          obtain ⟨xsP, hxsP, hd⟩ := hcj
          rw [hxsP]; exact hd
      simp only [Ind.classRecsRulesOk] at hrun
      simp only [ConLeche.classRecsRulesOk]
      obtain ⟨rhss, s1, k1, z1⟩ := AM.bind_ok hrun
      obtain ⟨c1, rhssP, ⟨hrhss, hresR⟩, hF1⟩ := classRulesOk_spec (Pf := Pf) feR pushed pushedP hdp henvR g gP recCls cvGs cvGsP
        cvG cvGP c _ _ s₀ s1 rhss hok ⟨hg, hcvGs, hcvG, hxs, hie⟩ k1
      obtain ⟨m, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨p2, hm⟩ := targetMajorAt_spec g.cls gP.cls c s1 s2 m c1.ok.state
        (dMajor_ext.list c1.ext _ _ hcls) k2
      have c12 := c1.trans (p2.toCore c1.ok)
      obtain ⟨rest, s3, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨c3, restP, ⟨hrest, hresT, hnamesT⟩, hF3⟩ := ih cvsP' cs s2 s3 rest c12.ok
        ⟨dClassGen_ext c12.ext _ _ hg, dExt_denoteCV.list c12.ext _ _ hcvGs,
          dExt_denoteCV.list c12.ext _ _ hcvs', denoteNListE_ext_grB' c12.ext _ _ hie⟩ k3
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
      refine ⟨c12.trans c3, (cvGP, gP.cls.getD c default, rhssP) :: restP, ⟨?_, ?_, ?_⟩, ?_⟩
      · have h1 : dRecOut (IndCtx.store s') (cvG, m, rhss) = some (cvGP, gP.cls.getD c default, rhssP) := by
          simp only [dRecOut, dExt_denoteCV c12.ext _ _ hcvG |> dExt_denoteCV c3.ext _ _,
            dMajor_ext c3.ext _ _ hm, denoteEList_extP_grB' (p2.ext.trans c3.ext) _ _ hrhss,
            Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        simp only [List.mapM_cons, h1, hrest, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def]
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hresR
        · exact hresT t ht
      · simp only [List.map_cons, List.zip_cons_cons, hnamesT]
      · exact FOk.bind hF1 (FOk.bind hF3 (FOk.pure _))

theorem classStreamRecs_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env) :
    ∀ (recs : List Ind.RecShape) (recsP : List ConLeche.RecShape),
    CSpecF σ Pf env fe (fun st => recs.mapM (dRec st) = some recsP)
      (Ind.classStreamRecs .verified fe recs)
      (fun st r v => r.mapM (Store.decCV st) = some v ∧ (∀ cv ∈ v, Expr.WScoped 0 cv.type) ∧
        ∀ rc ∈ recsP, resolves env rc.cvR.type = true)
      (ConLeche.classStreamRecs (pureOps .verified) (mkFEnv env) recsP) := by
  intro recs
  induction recs with
  | nil =>
    intro recsP s₀ s' r hok hrecs hrun
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hrecs
    subst hrecs
    simp only [Ind.classStreamRecs] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, [], ⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩, by
      simp only [ConLeche.classStreamRecs]; exact FOk.pure _⟩
  | cons rc recs ih =>
    intro recsP s₀ s' r hok hrecs hrun
    obtain ⟨rcP, recsP', rfl, hrc, hrecs'⟩ := mapM_option_cons_inv hrecs
    have hcvR := (dRec_inv hrc).1
    simp only [Ind.classStreamRecs] at hrun
    obtain ⟨_, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨c1, hF, hres⟩ := checkConstantVal_crun_grB' henv hok hcvR k1
    have hcA := dExt_denoteCV c1.ext _ _ hcvR
    have hwA : Expr.WScoped 0 rcP.cvR.type :=
      Expr.WScoped.of_not_hasFvar (ConLeche.checkConstantVal_typeWF hF).1
    obtain ⟨cvs, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨c2, cvsP, ⟨hcvs, hwcvs, hresT⟩, hF2⟩ := ih recsP' s1 s2 cvs c1.ok
      (dRec_ext.list c1.ext _ _ hrecs') k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨c1.trans c2, rcP.cvR :: cvsP, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [List.mapM_cons, dExt_denoteCV c2.ext _ _ hcA, hcvs, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hwA
      · exact hwcvs x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hres
      · exact hresT x hx
    · simp only [ConLeche.classStreamRecs]
      exact FOk.bind (by unfold FOk; rw [checkConstantValF_eq]; exact hF)
        (FOk.bind hF2 (FOk.pure _))

/-! ### The rule-less recursors, pushed and popped (`classFeR`) -/

namespace GR

@[expose] def FEq (a b : EnvV) : Prop :=
  a.base = b.base ∧ a.ovl = b.ovl ∧ a.wk = b.wk

theorem FEq.eq_grB' {a b : EnvV} (h : FEq a b) : a = b := by
  obtain ⟨ab, ao, aw⟩ := a
  obtain ⟨bb, bo, bw⟩ := b
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

theorem FEq.refl (a : EnvV) : FEq a a := ⟨rfl, rfl, rfl⟩

theorem FEq.trans {a b c : EnvV} (h₁ : FEq a b) (h₂ : FEq b c) : FEq a c :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

theorem FEq.find? {a b : EnvV} (h : FEq a b) (n : Handle) :
    a.find? (σ := σ) n = b.find? n := by
  rw [h.eq_grB']

theorem FEq.rawTable? {a b : EnvV} (h : FEq a b) (n : Handle) :
    rawTableV a n = rawTableV b n := by
  rw [h.eq_grB']

theorem FEq.ifenv {env : Env} {a b : EnvV} {s : σ} (h : FEq a b) (hb : IFEnvOK env b s)
    (hfa : FlagsOK a) : IFEnvOK env a s := by
  rw [h.eq_grB']; exact hb

theorem FEq.gate {a b : EnvV} (h : FEq a b) (hb : TblGate b) : TblGate a := by
  rw [h.eq_grB']; exact hb

theorem FEq.popTemp {a b : EnvV} (h : FEq a b) (n : Handle) (prev : Option CInfoH) :
    FEq (a.popTemp n prev) (b.popTemp n prev) := by
  rw [h.eq_grB']; exact FEq.refl _

theorem popTemp_push (fe : EnvV) (ci : CInfoH) (prev : Option CInfoH) :
    FEq ((fe.push ci).popTemp ci.name prev) fe := ⟨rfl, rfl, rfl⟩

theorem classFeR_go_pop (p : Ind.BlockShape) :
    ∀ (l : List (CValH × Nat)) (m : Nat) (fe : EnvV)
      (prevs : List (Handle × Option CInfoH)),
      ∃ news, (Ind.classFeR.go p m l fe prevs).2 = prevs ++ news ∧
        FEq (news.foldr (fun (x : Handle × Option CInfoH) acc =>
          acc.popTemp x.1 x.2) (Ind.classFeR.go p m l fe prevs).1) fe
  | [], m, fe, prevs => ⟨[], by simp only [Ind.classFeR.go, List.append_nil],
      by simp only [List.foldr_nil, Ind.classFeR.go]; exact FEq.refl _⟩
  | (cv, c) :: rest, m, fe, prevs => by
    simp only [Ind.classFeR.go]
    obtain ⟨news, hn, hf⟩ := classFeR_go_pop p rest (m + 1)
      (fe.push (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false []))
      (prevs ++ [(cv.name, none)])
    refine ⟨(cv.name, none) :: news, by rw [hn]; simp, ?_⟩
    simp only [List.foldr_cons]
    exact (hf.popTemp _ _).trans (popTemp_push fe (.recInfo cv _ _ false []) none)

theorem classFeR_pop (p : Ind.BlockShape) (cvGs : List CValH) (recCls : List Nat)
    (fe : EnvV) :
    FEq ((Ind.classFeR p cvGs recCls fe).2.foldr
      (fun (x : Handle × Option CInfoH) acc => acc.popTemp x.1 x.2)
      (Ind.classFeR p cvGs recCls fe).1) fe := by
  obtain ⟨news, hn, hf⟩ := classFeR_go_pop p (cvGs.zip recCls) 0 fe []
  simp only [Ind.classFeR]
  rw [hn, List.nil_append]
  exact hf

theorem classFeR_pop_flags (p : Ind.BlockShape) (cvGs : List CValH)
    (recCls : List Nat) {fe : EnvV} (h : FlagsOK fe) :
    FlagsOK (((Ind.classFeR p cvGs recCls fe).2.foldr
      (fun (x : Handle × Option CInfoH) acc => acc.popTemp x.1 x.2)
      (Ind.classFeR p cvGs recCls fe).1).setFlags fe.natLit fe.strLit) := trivial

theorem IFEnvOK.pushStored_grB' {env : Env} {fe : EnvV} {s : σ} {ci : CInfoH} {c : ConstantInfo}
    (hst : StateOK s) (hie : IFEnvOK env fe s)
    (hci : Store.decCI (IndCtx.store s) ci = some c) :
    IFEnvOK ⟨c :: env.consts, env.tables⟩ (fe.push ci) s := by
  obtain ⟨hv, hkok⟩ := hie
  refine ⟨?_, hkok⟩
  have hwf := hst.wf
  refine ⟨?_, ?_, hv.wk⟩
  · have hd := hv.decode
    simp only [EnvV.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hd
    obtain ⟨e0, he0, os, hos, rfl⟩ := hd
    simp only [EnvV.decode, EnvV.push, EnvV.pushOvl, he0, List.mapM_cons, hci, hos,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.cons_append]
  · intro n N hn
    have hc0 := hv.find n N hn
    have hnm : Store.decodeN (IndCtx.store s) ci.cv.name = some c.name := decCI_name_grB' hci
    simp only [EnvV.findV] at hc0
    simp only [EnvV.findV, EnvV.push, EnvV.pushOvl, List.find?_cons]
    rw [Env.find?_cons]
    cases hb : (ci.cv.name == n) with
    | true =>
      have he : ci.cv.name = n := eq_of_beq hb
      have hcN : c.name = N := by
        rw [he, hn] at hnm; exact (Option.some.inj hnm).symm
      simp only [Option.bind_some, hci, if_pos hcN]
    | false =>
      have hcN : ¬ c.name = N := by
        intro hcN
        rw [hcN] at hnm
        have := decodeN_inj hwf hnm hn
        rw [this, beq_self_eq_true] at hb
        exact Bool.noConfusion hb
      simp only [if_neg hcN]
      exact hc0

theorem TablesStored.cons_grB' {env : Env} (h : TablesStored env) (c : ConstantInfo) :
    TablesStored ⟨c :: env.consts, env.tables⟩ := by
  intro pt hpt
  have h0 := h pt hpt
  rw [Env.find?_cons]
  split
  · rfl
  · exact h0

theorem classFeR_go_ok {s : σ} (hst : StateOK s) (p : Ind.BlockShape)
    (pP : ConLeche.BlockShape) (hsh : dShape (IndCtx.store s) p = some pP) (f : Nat → Nat) :
    ∀ (cvs : List CValH) (cvsP : List ConstantVal) (rc : List Nat) (m : Nat)
      (fe : EnvV) (env : Env) (prevs : List (Handle × Option CInfoH)),
      IFEnvOK env fe s → TblGate fe → TablesStored env →
      cvs.mapM (Store.decCV (IndCtx.store s)) = some cvsP →
      IFEnvOK (consBlockRecsBare pP m ((cvsP.zip rc).map fun x => (x.1, f x.2)) env)
          (Ind.classFeR.go p m (cvs.zip rc) fe prevs).1 s ∧
        TblGate (Ind.classFeR.go p m (cvs.zip rc) fe prevs).1
  | [], cvsP, rc, m, fe, env, prevs, hie, hg, _, hcvs => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hcvs
    subst hcvs
    exact ⟨hie, hg⟩
  | cv :: cvs, cvsP, [], m, fe, env, prevs, hie, hg, _, hcvs => by
    obtain ⟨cvP, cvsP', rfl, -, -⟩ := mapM_option_cons_inv hcvs
    exact ⟨hie, hg⟩
  | cv :: cvs, cvsP, c :: rc, m, fe, env, prevs, hie, hg, hts, hcvs => by
    obtain ⟨cvP, cvsP', rfl, hcv, hcvs'⟩ := mapM_option_cons_inv hcvs
    obtain ⟨hmI, hrP⟩ := RC.recAt_eq hsh m
    have hci : Store.decCI (IndCtx.store s)
        (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false []) =
        some (.recInfo cvP (pP.majorIdxAt m) (pP.rulePrefixAt m) false []) := by
      simp only [Store.decCI, hcv, hmI, hrP, List.mapM_nil, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
    have hie' := IFEnvOK.pushStored_grB' hst hie hci
    simp only [List.zip_cons_cons, List.map_cons, Ind.classFeR.go, consBlockRecsBare]
    exact classFeR_go_ok hst p pP hsh f cvs cvsP' rc (m + 1) _ _ _ hie'
      trivial (TablesStored.cons_grB' hts _) hcvs'

theorem find?_consBlockRecsBare (pP : ConLeche.BlockShape) (n : ConLeche.Name) :
    ∀ (m : Nat) (L : List (ConstantVal × Nat)) (env : Env),
      ((consBlockRecsBare pP m L env).find? n).isSome = true →
      (L.map (·.1.name)).contains n = true ∨ (env.find? n).isSome = true
  | _, [], env, h => Or.inr h
  | m, (cv, k) :: rest, env, h => by
    simp only [consBlockRecsBare] at h
    rcases find?_consBlockRecsBare pP n (m + 1) rest _ h with h1 | h1
    · left
      simp only [List.map_cons, List.contains_cons, h1, Bool.or_true]
    · rw [Env.find?_cons] at h1
      split at h1
      · next heq =>
        have hn : cv.name = n := heq
        left
        simp only [List.map_cons, List.contains_cons, hn, beq_self_eq_true, Bool.true_or]
      · exact Or.inr h1

theorem names_denote {st : Store} :
    ∀ {cvs : List CValH} {cvsP : List ConstantVal},
      cvs.mapM (Store.decCV st) = some cvsP →
      denoteNList st (cvs.map (·.name)) = some (cvsP.map (·.name))
  | [], _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | cv :: cvs, _, h => by
    obtain ⟨cP, cvsP', rfl, hc, hcs⟩ := mapM_option_cons_inv h
    simp only [List.map_cons, denoteNList, (decCV_parts_grB' hc).1, names_denote hcs]

theorem domPass_consBlockRecsBare (pP : ConLeche.BlockShape) (env₂ : Env)
    (cvGsP : List ConstantVal) (rc : List Nat) (f : Nat → Nat)
    (hun : ∀ cv ∈ cvGsP, ConLeche.reservedRecName cv.name = false) :
    DomPass (consBlockRecsBare pP 0 ((cvGsP.zip rc).map fun x => (x.1, f x.2)) env₂) env₂
      (cvGsP.map (·.name)) := by
  refine ⟨fun n hs hc => ?_, fun n hn => ?_⟩
  · rcases find?_consBlockRecsBare pP n 0 _ env₂ hs with h1 | h1
    · exfalso
      rw [List.contains_iff_mem, List.mem_map] at h1
      obtain ⟨x, hx, rfl⟩ := h1
      rw [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have : y.1.name ∈ cvGsP.map (·.name) :=
        List.mem_map.mpr ⟨y.1, (List.of_mem_zip hy).1, rfl⟩
      rw [← List.contains_iff_mem, hc] at this
      exact Bool.false_ne_true this
    · exact h1
  · cases hc : (cvGsP.map (·.name)).contains n with
    | false => rfl
    | true =>
      exfalso
      simp only [List.contains_iff_mem, List.mem_map] at hc
      obtain ⟨cv, hcv, rfl⟩ := hc
      have := hun cv hcv
      simp only [ConLeche.reservedRecName, Bool.or_eq_false_iff] at this
      have hl := this.1.1.1.1.1.1.1
      rw [← List.contains_iff_mem] at hn
      rw [hn] at hl
      exact Bool.noConfusion hl

end GR

/-! ### The stage, assembled -/

theorem dShape_formers {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    (hp : dShape st p = some pP) :
    p.formers.mapM (Store.decCV st) = some pP.formers := by
  obtain ⟨hms, -⟩ := dShape_inv hp
  simp only [Ind.BlockShape.formers, ConLeche.BlockShape.formers]
  generalize pP.members = ys at hms ⊢
  generalize p.members = xs at hms
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hms
    subst hms; rfl
  | cons x xs ih =>
    obtain ⟨y, ys', rfl, hy, hys⟩ := mapM_option_cons_inv hms
    exact mapM_option_cons (dMember_inv hy).1 (ih ys' hys)

namespace GR

theorem types_denote {st : Store} :
    ∀ {cvs : List CValH} {cvsP : List ConstantVal},
      cvs.mapM (Store.decCV st) = some cvsP →
      denoteEList st (cvs.map (·.type)) = some (cvsP.map (·.type))
  | [], _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | cv :: cvs, _, h => by
    obtain ⟨cP, cvsP', rfl, hc, hcs⟩ := mapM_option_cons_inv h
    simp only [List.map_cons, denoteEList, (decCV_parts_grB' hc).2.2, types_denote hcs]

theorem any_member_isNone {st : Store} :
    ∀ {ms : List Ind.TargetMajor} {MsP : List ConLeche.TargetMajor},
      ms.mapM (dMajor st) = some MsP →
      ms.any (·.member.isNone) = MsP.any (·.member.isNone)
  | [], _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | m :: ms, _, h => by
    obtain ⟨mP, MsP', rfl, hm, hms⟩ := mapM_option_cons_inv h
    simp only [List.any_cons, (dMajor_inv hm).2.2.2.2.2.2.1, any_member_isNone hms]

theorem sum_lengths {α β : Type} {f : α → Option β} :
    ∀ {xss : List (List α)} {yss : List (List β)},
      xss.mapM (fun xs => xs.mapM f) = some yss →
      (xss.map List.length).sum = (yss.map List.length).sum
  | [], _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | xs :: xss, _, h => by
    obtain ⟨ys, yss', rfl, hx, hxs⟩ := mapM_option_cons_inv h
    simp only [List.map_cons, List.sum_cons, ConLeche.option_mapM_length hx, sum_lengths hxs]

end GR

/-- `n` bumps leave the store word for word. -/
theorem store_bumpN (n : Nat) (s : σ) : IndCtx.store (Nat.repeat IndCtx.bumpGen n s) = IndCtx.store s := by
  induction n with
  | zero => rfl
  | succ n ih => exact ((hI (σ := σ)).store_bump _).trans ih

/-- `n` bumps are a pure step (`PStep.bump`, `n` times). -/
theorem PStep.bumpN {s : σ} (h : StateOK s) (n : Nat) : PStep s (Nat.repeat IndCtx.bumpGen n s) := by
  induction n with
  | zero => exact PStep.refl h
  | succ n ih => exact ih.trans (PStep.bump ih.ok)

/-- `classFeR.go` displaces one row per recursor it pushes: its list grows by the input's length. -/
theorem classFeR_go_len_grB' (p : Ind.BlockShape) :
    ∀ (l : List (CValH × Nat)) (m : Nat) (fe : EnvV) (prevs : List (Handle × Option CInfoH)),
      (Ind.classFeR.go p m l fe prevs).2.length = prevs.length + l.length
  | [], _, _, _ => rfl
  | (_, _) :: rest, m, _, prevs => by
    simp only [Ind.classFeR.go, classFeR_go_len_grB' p rest, List.length_append, List.length_cons,
      List.length_nil]
    omega

theorem classFeR_nil_grB' (p : Ind.BlockShape) (cvs : List CValH) (rc : List Nat) (fe : EnvV)
    (h : (Ind.classFeR p cvs rc fe).2 = []) : cvs.zip rc = [] ∧ (Ind.classFeR p cvs rc fe).1 = fe := by
  have hl := classFeR_go_len_grB' p (cvs.zip rc) 0 fe []
  unfold Ind.classFeR at h ⊢
  have hz : cvs.zip rc = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [h] at hl
    simpa using hl.symm
  refine ⟨hz, ?_⟩
  rw [hz]
  rfl

/-- The decoded side of an empty zip is empty too (`mapM` keeps the length). -/
theorem zipP_nil_grB' {st : Store} {rc : List Nat} :
    ∀ (cvs : List CValH) (cvsP : List ConstantVal),
      cvs.mapM (Store.decCV st) = some cvsP → cvs.zip rc = [] → cvsP.zip rc = []
  | [], cvsP, h, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | _ :: _, _, _, hz => by
    cases rc with
    | nil => simp
    | cons _ _ => simp at hz

theorem genRecCheck_spec {env₂ : Env} (fe₂ : EnvV)
    (henv₂ : EnvWF env₂)
    (hgate : TblGate fe₂) (p : Ind.BlockShape) (pP : ConLeche.BlockShape) (nestedBit : Bool)
    (params : List Handle) (paramsP : List Expr) (tbl : List Ind.NestCtorNf)
    (tblP : List ConLeche.NestCtorNf) (rd : Ind.ClassRead) (rdP : ConLeche.ClassRead)
    (ms : List Ind.TargetMajor) (MsP : List ConLeche.TargetMajor) (block : List CInfoH)
    (blockP : List ConstantInfo)
    (hMs : ∀ M ∈ MsP, Cached.ClassMajScoped pP.nP M) (h29 : ∀ M ∈ MsP, M.pfvs.length ≤ 2 ^ 29)
    (hT : ∀ cv ∈ pP.formers, Expr.WScoped 0 cv.type) :
    CSpecF σ Pf env₂ fe₂
      (fun st => dShape st p = some pP ∧ denoteEList st params = some paramsP ∧
        tbl.mapM (dCtorNf st) = some tblP ∧ dClassRead st rd = some rdP ∧
        ms.mapM (dMajor st) = some MsP ∧ denoteCIList st block = some blockP)
      (Ind.genRecCheck .verified fe₂ p nestedBit params tbl rd ms block)
      (fun st r v => r.2.mapM (dRecOut st) = some v ∧ (∀ t ∈ v, env₂.find? t.1.name = none) ∧
        GR.FEq r.1 fe₂ ∧ (FlagsOK fe₂ → FlagsOK r.1) ∧
        (∀ rc ∈ pP.recs, resolves env₂ rc.cvR.type = true) ∧
        (∀ E : Env, (∀ n, (env₂.find? n).isSome = true → (E.find? n).isSome = true) →
          (∀ t ∈ v, (E.find? t.1.name).isSome = true) → ∀ t ∈ v, ∀ x ∈ t.2.2, resolves E x = true))
      (ConLeche.genRecCheck (pureOps .verified) (mkFEnv env₂) pP nestedBit paramsP
        tblP rdP MsP blockP) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hsh, hpar, htbl, hrd, hms, hblk⟩ := hpre
  have hcvT := dShape_formers hsh
  simp only [Ind.genRecCheck] at hrun
  obtain ⟨-, -, hnP, -, -, hlarge, -⟩ := dShape_inv hsh
  have hk' := BlockShape.k_spec hsh
  have hrecs := (dShape_inv hsh).2.1
  obtain ⟨u0, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hF1⟩ := targetRecPins_spec p pP block blockP s₀ s1 u0 hok.state
    ⟨hsh, hblk⟩ k1
  have c1 := p1.toCore hok
  obtain ⟨cvRis, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨c2, cvRisP, ⟨hcvRis, hwRis, hRecT⟩, hF2⟩ := classStreamRecs_spec (Pf := Pf) fe₂ henv₂ p.recs
    pP.recs s1 s2 cvRis c1.ok (dRec_ext.list c1.ext _ _ hrecs) k2
  have c12 := c1.trans c2
  obtain ⟨hk0, z3⟩ := AM.dguard_ok AM.Never.fail_any z2
  have hkP : 0 < pP.k := by
    rw [← hk']; simp only [beq_iff_eq] at hk0; omega
  have hany := GR.any_member_isNone (dMajor_ext.list c12.ext _ _ hms)
  by_cases hL : p.large = true
  case' pos =>
    rw [ite_eq_left hL] at z3
    obtain ⟨la, s3, k3, z4⟩ := AM.bind_ok z3
    obtain ⟨c3, rfl⟩ := blockLargeElimAllowed_cspec fe₂ p pP _ s2 s3 la c12.ok
      (dShape_ext c12.ext _ _ hsh) k3
    obtain ⟨hla, z4⟩ := AM.dunless_ok AM.Never.fail_any z4
    have hcond : (pP.large && !ConLeche.blockLargeElimAllowed pP
        (nestedBit || MsP.any (·.member.isNone))) = false := by
      rw [← hany]; simp [hla]
    have c13 := c12.trans c3
    have hcvRis3 := dExt_denoteCV.list c3.ext _ _ hcvRis
  case' neg =>
    rw [ite_eq_right hL] at z3
    have hcond : (pP.large && !ConLeche.blockLargeElimAllowed pP
        (nestedBit || MsP.any (·.member.isNone))) = false := by
      rw [← hlarge]; simp only [Bool.not_eq_true] at hL; simp [hL]
    generalize hs3 : s2 = s3 at z3
    have c13 : CoreStep Pf env₂ fe₂ s₀ s3 := hs3 ▸ c12
    have hcvRis3 : cvRis.mapM (Store.decCV (IndCtx.store s3)) = some cvRisP := hs3 ▸ hcvRis
    have z4 := z3
  all_goals
    have hformer : ∀ t ∈ pP.formers.map (·.type), Expr.WScoped 0 t := by
      intro t ht
      obtain ⟨cv, hcv, rfl⟩ := List.mem_map.mp ht
      exact hT cv hcv
    have hMsT : ∀ M ∈ MsP, MajOK M := fun M hM => ⟨(hMs M hM).1, h29 M hM⟩
    obtain ⟨ms2, s4, k4, z5⟩ := AM.bind_ok z4
    obtain ⟨c4, Ms2P, ⟨hms2, hMs2⟩, hF4⟩ := classesNfs_spec (Pf := Pf) fe₂ henv₂ p pP _ _ tbl tblP hformer
      ms MsP hMsT s3 s4 ms2 c13.ok
      ⟨dShape_ext c13.ext _ _ hsh, GR.types_denote (dExt_denoteCV.list c13.ext _ _ hcvT),
        dCtorNf_ext.list c13.ext _ _ htbl, dMajor_ext.list c13.ext _ _ hms⟩ k4
    have c14 := c13.trans c4
    obtain ⟨ctors, s5, k5, z6⟩ := AM.bind_ok z5
    obtain ⟨c5, ctorsP, hctors, hF5⟩ := classesCtors_spec (Pf := Pf) fe₂ henv₂ p pP _ _ rd rdP ms2 Ms2P
      hformer hMs2 ms2 Ms2P 0 s4 s5 ctors c4.ok
      ⟨dShape_ext c14.ext _ _ hsh, GR.types_denote (dExt_denoteCV.list c14.ext _ _ hcvT),
        dClassRead_ext c14.ext _ _ hrd, hms2, hms2⟩ k5
    have c15 := c14.trans c5
    obtain ⟨hminor, z7⟩ := AM.dunless_ok AM.Never.fail_any z6
    have hsl : rd.slots.mapM (dSlot (IndCtx.store s₀)) = some rdP.slots := by
      simp only [dClassRead, Option.map_eq_some_iff] at hrd
      obtain ⟨q, hq, rfl⟩ := hrd
      exact hq
    have hrc : rd.recCls = rdP.recCls := by
      simp only [dClassRead, Option.map_eq_some_iff] at hrd
      obtain ⟨q, hq, rfl⟩ := hrd
      rfl
    have hminorP : ((rdP.slots.filter ConLeche.ClassSlot.isMinor).length ==
        (ctorsP.map List.length).sum) = true := by
      rw [← isMinor_count hsl, ← GR.sum_lengths hctors]; exact hminor
    obtain ⟨fTC, s6, k6, z8⟩ := AM.bind_ok z7
    obtain ⟨c6, fTCP, hfTC, hF6⟩ := GR.mapM_cspecF dMajor dMajor_ext (fun st e => Store.decodeE st e)
      dExt_denoteE (fun st => p.formers.mapM (Store.decCV st) = some pP.formers)
      (fun hx h => dExt_denoteCV.list hx _ _ h) (Ind.classFormerTy .verified fe₂ p.formers)
      (ConLeche.classFormerTy (pureOps .verified) (mkFEnv env₂) pP.formers)
      (fun m mP s₀ s' r hok hpre hrun => classFormerTy_spec (Pf := Pf) fe₂ henv₂ p.formers pP.formers
        m mP s₀ s' r hok ⟨hpre.1, hpre.2⟩ hrun) ms2 Ms2P s5 s6 fTC c5.ok
      ⟨dExt_denoteCV.list c15.ext _ _ hcvT, dMajor_ext.list c5.ext _ _ hms2⟩ k6
    have c16 := c15.trans c6
    obtain ⟨elim, s8, k7, z10⟩ := AM.bind_ok z8
    obtain ⟨p7, helim⟩ := structElimLevel_spec p.elim pP.elim p.large s6 s8 elim c6.ok.state
      ((dShape_inv (dShape_ext c16.ext _ _ hsh)).2.2.2.1) k7
    have c18 := c16.trans (p7.toCore c6.ok)
    rw [hlarge] at helim
    have hg0 : dClassGen (IndCtx.store s8) (⟨p.nP, params, ms2, fTC, rd.slots, ctors, elim,
          []⟩ : Ind.ClassGen) =
        some ⟨pP.nP, paramsP, Ms2P, fTCP, rdP.slots, ctorsP,
          ConLeche.structElimLevel pP.elim pP.large, []⟩ := by
      have e1 := denoteEList_extP_grB' c18.ext _ _ hpar
      have e2 := dMajor_ext.list (c5.ext.trans (c6.ext.trans p7.ext)) _ _ hms2
      have e3 := denoteEList_extP_grB' p7.ext _ _ (mapM_denoteE hfTC)
      have e4 := dSlot_ext.list c18.ext _ _ hsl
      have e5 := dClassCtors_ext (c6.ext.trans p7.ext) _ _ hctors
      simp only [dClassGen, e1, e2, e3, e4, e5, helim, denoteEList, hnP,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    obtain ⟨o, s9, k9, z11⟩ := AM.bind_ok z10
    obtain ⟨p9, ho⟩ := ClassGen.prefixBinders_spec _ _ s8 s9 o c18.ok.state hg0 k9
    have c19 := c18.trans (p9.toCore c18.ok)
    cases o with
    | none => exact absurd z11 (fun hc => AM.fail_ok hc)
    | some pre =>
    obtain ⟨preP, hpreP, hpre⟩ := ho
    dsimp only at z11
    have hg := dClassGen_pre (dClassGen_ext p9.ext _ _ hg0) (by rw [denoteEList_eq_mapM]; exact hpre)
    obtain ⟨cvGs, s10, k10, z12⟩ := AM.bind_ok z11
    rw [hk'] at k10
    obtain ⟨c10, cvGsP, ⟨hcvGs, hfrG⟩, hF10⟩ := classRecTysOk_spec (Pf := Pf) fe₂ henv₂ _ _ pP.k p.recs
      pP.recs cvRis cvRisP rd.recCls hwRis s9 s10 cvGs c19.ok
      ⟨hg, dRec_ext.list c19.ext _ _ hrecs,
        dExt_denoteCV.list ((c4.trans c5).trans (c6.trans ((p7.toCore c6.ok).trans
          (p9.toCore c18.ok)))).ext _ _ hcvRis3⟩ k10
    have c110 := c19.trans c10
    have hfeR := GR.classFeR_go_ok c10.ok.state p pP (dShape_ext c110.ext _ _ hsh)
      (fun c => (Ms2P.getD c default).nIdx) cvGs cvGsP rd.recCls 0 fe₂ env₂ []
      ⟨(hI (σ := σ)).view c10.ok.kok, ⟨Pf, env₂, fe₂, c10.ok.kok, rfl⟩⟩ hgate
      (fun pt hpt => (henv₂.tables pt hpt).1) hcvGs
    have hF10' := hF10
    obtain ⟨hlenG, hallG⟩ := classRecTysOk_run hF10'
    have hun : ∀ cv ∈ cvGsP, ConLeche.reservedRecName cv.name = false := by
      have hF1' := hF1
      have hunR := ConLeche.Cached.targetRecPins_unreserved hF1'
      intro cv hcv
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hcv
      have hil : i < pP.recs.length := by
        rw [← hlenG]; exact (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨c, cvG, -, hcvG, ⟨R⟩⟩ := hallG i _ (List.getElem?_eq_getElem hil)
      rw [hi] at hcvG
      obtain rfl := Option.some.inj hcvG
      rw [R.hcvG]
      exact hunR _ (List.getElem_mem hil)
    have henvR : EnvWF (consBlockRecsBare pP 0
        ((cvGsP.zip rd.recCls).map fun x => (x.1, (Ms2P.getD x.2 default).nIdx)) env₂) := by
      refine ConLeche.Cached.envWF_consBlockRecsBare henv₂ (fun c hc => ?_) (fun c hc => ?_)
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
        obtain ⟨i, hi⟩ := List.getElem?_of_mem (List.of_mem_zip hx).1
        have hil : i < pP.recs.length := by
          rw [← hlenG]; exact (List.getElem?_eq_some_iff.mp hi).1
        obtain ⟨c, cvG, -, hcvG, ⟨R⟩⟩ := hallG i _ (List.getElem?_eq_getElem hil)
        rw [hi] at hcvG
        obtain rfl := Option.some.inj hcvG
        exact classConstOk_typeWF R.hcv
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
        exact litShapeAt_of_reservedRec (hun x.1 (List.of_mem_zip hx).1)
    have hdp := GR.domPass_consBlockRecsBare pP env₂ cvGsP rd.recCls
      (fun c => (Ms2P.getD c default).nIdx) hun
    have hbaseR : (Ind.classFeR p cvGs rd.recCls fe₂).1.base = fe₂.base :=
      classFeR_go_base_grB' p _ _ fe₂ []
    have hfreshP : ∀ t ∈ ((cvGsP.zip rd.recCls).map fun x => (x.1, (Ms2P.getD x.2 default).nIdx)),
        Pf.find? t.1.name = none := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      have h2 := hfrG x.1 (List.of_mem_zip hx).1
      cases hP : Pf.find? x.1.name with
      | none => rfl
      | some ci => rw [c10.ok.ext.find _ ci hP] at h2; exact nomatch h2
    have hextR := envExt_consBlockRecsBare_grB' pP 0 _ env₂ c10.ok.ext hfreshP
    obtain ⟨_, s10b, kb10, z12⟩ := AM.bind_ok z12
    have hb10 : s10b = Nat.repeat IndCtx.bumpGen _ s10 :=
      AM.modify_ok (f := Nat.repeat IndCtx.bumpGen (Ind.classFeR p cvGs rd.recCls fe₂).2.length) kb10
    have eb10 : IndCtx.store s10b = IndCtx.store s10 := by rw [hb10]; exact store_bumpN _ _
    have qb10 : PStep s10 s10b := by rw [hb10]; exact PStep.bumpN c10.ok.state _
    have hkR : KOK Pf (consBlockRecsBare pP 0
        ((cvGsP.zip rd.recCls).map fun x => (x.1, (Ms2P.getD x.2 default).nIdx)) env₂)
        (Ind.classFeR p cvGs rd.recCls fe₂).1 s10b := by
      rw [hb10]
      cases hn : (Ind.classFeR p cvGs rd.recCls fe₂).2.length with
      | zero =>
        obtain ⟨hz, hfe⟩ := classFeR_nil_grB' p cvGs rd.recCls fe₂ (List.eq_nil_of_length_eq_zero hn)
        rw [hfe, zipP_nil_grB' _ _ hcvGs hz]
        exact c10.ok.kok
      | succ m =>
        exact (hI (σ := σ)).kept ((PStep.bumpN c10.ok.state m).kok _ _ _ c10.ok.kok) c10.ok.ext hextR
          hbaseR (by rw [store_bumpN]; exact hfeR.1.view)
          (phaseEnv_consBlockRecsBare pP _ 0 ((hI (σ := σ)).recs c10.ok.kok) (fun t ht => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
            exact hun x.1 (List.of_mem_zip hx).1) (fun t ht => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
            exact ((hI (σ := σ)).recs c10.ok.kok).tele.free (hfrG x.1 (List.of_mem_zip hx).1)))
    obtain ⟨u11, s11, k11, z13⟩ := AM.bind_ok z12
    obtain ⟨hok11, hi11, hst11⟩ := (⟨qb10.ok, by rw [eb10]; exact hfeR.1.view, hextR, hkR⟩ :
      ReadOK Pf _ (Ind.classFeR p cvGs rd.recCls fe₂).1 s10b).flush k11
    obtain ⟨out, s12, k12, z14⟩ := AM.bind_ok z13
    obtain ⟨c12', outP, ⟨hout, hresOut, hnamesOut⟩, hF12⟩ := classRecsRulesOk_spec (Pf := Pf) _ (cvGs.map (·.name))
      (cvGsP.map (·.name)) hdp henvR _ _
      rd.recCls cvGs cvGsP cvGs cvGsP rd.recCls s11 s12 out hok11
      ⟨by rw [hst11, eb10]; exact dClassGen_ext c10.ext _ _ hg, by rw [hst11, eb10]; exact hcvGs,
        by rw [hst11, eb10]; exact hcvGs, by rw [hst11, eb10]; exact GR.names_denote hcvGs⟩ k12
    obtain ⟨_, s12b, kb12, z14⟩ := AM.bind_ok z14
    have hb12 : s12b = Nat.repeat IndCtx.bumpGen _ s12 :=
      AM.modify_ok (f := Nat.repeat IndCtx.bumpGen
        (if (Ind.classFeR p cvGs rd.recCls fe₂).2.isEmpty then 0 else 1)) kb12
    have eb12 : IndCtx.store s12b = IndCtx.store s12 := by rw [hb12]; exact store_bumpN _ _
    have qb12 : PStep s12 s12b := by rw [hb12]; exact PStep.bumpN c12'.ok.state _
    obtain ⟨u13, s13, k13, z15⟩ := AM.bind_ok z14
    have hext12 : Store.Ext (IndCtx.store s₀) (IndCtx.store s12b) :=
      c110.ext.trans (by rw [eb12, ← eb10, ← hst11]; exact c12'.ext)
    have hk12 : KOK Pf env₂ fe₂ s12b := by
      rw [hb12]
      by_cases he : (Ind.classFeR p cvGs rd.recCls fe₂).2 = []
      · obtain ⟨hz, hfe⟩ := classFeR_nil_grB' p cvGs rd.recCls fe₂ he
        have hk := c12'.ok.kok
        rw [hfe, zipP_nil_grB' _ _ hcvGs hz] at hk
        rw [he]
        exact hk
      · have hne : (Ind.classFeR p cvGs rd.recCls fe₂).2.isEmpty = false := by
          cases h : (Ind.classFeR p cvGs rd.recCls fe₂).2 with
          | nil => exact absurd h he
          | cons _ _ => rfl
        rw [hne]
        have hext12' : Store.Ext (IndCtx.store s₀) (IndCtx.store s12) :=
          c110.ext.trans (by rw [← eb10, ← hst11]; exact c12'.ext)
        exact (hI (σ := σ)).kept c12'.ok.kok c12'.ok.ext hok.ext hbaseR.symm
          (EnvOKV.mono_kok_grB' ((hI (σ := σ)).view hok.kok) c12'.ok.state hext12' c12'.ok.kok hbaseR) ((hI (σ := σ)).recs hok.kok)
    obtain ⟨hok13, hi13, hst13⟩ := (⟨qb12.ok, (hI (σ := σ)).view hk12, hok.ext, hk12⟩ :
      ReadOK Pf env₂ fe₂ s12b).flush k13
    obtain ⟨hr15, hs15⟩ := AM.pure_ok z15
    subst hr15
    rw [← hs15] at hok13 hi13 hst13
    have hframe : CoreStep Pf env₂ fe₂ s₀ s' :=
      ⟨hok13, by rw [hst13]; exact hext12⟩
    have hFOk : FOk (ConLeche.genRecCheck (pureOps .verified) (mkFEnv env₂) pP
        nestedBit paramsP tblP rdP MsP blockP) outP := by
      simp only [ConLeche.genRecCheck, mkFEnv_env]
      refine FOk.bind hF1 (FOk.bind hF2 ?_)
      rw [ite_eq_left hkP, hcond]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine FOk.bind hF4 (FOk.bind hF5 ?_)
      rw [ite_eq_left hminorP]
      refine FOk.bind hF6 ?_
      rw [hpreP]
      rw [hrc] at hF10
      refine FOk.bind FOk.unwrapOr (FOk.bind hF10 ?_)
      have hfeReq : ConLeche.classFeR pP Ms2P cvGsP rdP.recCls (mkFEnv env₂) =
          mkFEnv (consBlockRecsBare pP 0
            ((cvGsP.zip rdP.recCls).map fun x => (x.1, (Ms2P.getD x.2 default).nIdx)) env₂) := by
        simp only [ConLeche.classFeR, consBlockRecsBareF_mkFEnv]
      rw [hfeReq]
      rw [hrc] at hF12
      exact hF12
    refine ⟨hframe, outP, ⟨by rw [hst13, eb12]; exact hout, ?_, GR.classFeR_pop p cvGs rd.recCls fe₂,
      fun h => GR.classFeR_pop_flags p cvGs rd.recCls h, hRecT, ?_⟩, hFOk⟩
    · have hF := hFOk
      exact genRecCheck_out_fresh hF
    · intro E hE hN t ht x hx
      refine resolves_mono (fun n hn => ?_) (hresOut t ht x hx)
      rcases GR.find?_consBlockRecsBare pP n 0 _ env₂ hn with h | h
      · rw [List.contains_iff_mem, List.mem_map] at h
        obtain ⟨y, hy, rfl⟩ := h
        rw [List.mem_map] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        have hm : z.1 ∈ outP.map (·.1) := by rw [hnamesOut]; exact List.mem_map.mpr ⟨z, hz, rfl⟩
        obtain ⟨t', ht', he⟩ := List.mem_map.mp hm
        have h := hN t' ht'
        rw [he] at h
        exact h
      · exact hE n h

/-! ## The classes, read and checked (the pass) -/

theorem classKeyCanon_spec (params : List Handle) (paramsP : List Expr) (k : Ind.ClassKey)
    (kP : ConLeche.ClassKey) :
    PSpecP σ (fun st => denoteEList st params = some paramsP ∧ dClassKey st k = some kP)
      (Ind.classKeyCanon params k) (fun st r => dClassKey st r = some
        (ConLeche.classKeyCanon paramsP kP)) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hpar, hk⟩ := hpre
  simp only [dClassKey, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hk
  obtain ⟨ind, hind, lvls, hlvls, ds, hds, rfl⟩ := hk
  simp only [Ind.classKeyCanon] at hrun
  obtain ⟨ds2, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hds2⟩ := mapM_RE_P (fun st => denoteEList st params = some paramsP)
    (fun hx h => denoteEList_ext_grB' hx h)
    (fun e eP => targetCanonParams_spec params paramsP e eP)
    k.ds ds s₀ s1 ds2 hok ⟨hpar, hds⟩ k1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
  refine ⟨p1, ?_⟩
  have hds2' : denoteEList (IndCtx.store s') ds2 = some (ds.map (ConLeche.targetCanonParams paramsP)) := by
    rw [denoteEList_eq_mapM]; exact hds2
  simp only [dClassKey, decodeN_ext p1.ext hind, decodeLs_ext p1.ext hlvls, hds2',
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, ConLeche.classKeyCanon]

theorem classKeyOf_spec {env : Env} (fe : EnvV) (nP : Nat) (h29 : nP ≤ 2 ^ 29) (params : List Handle)
    (paramsP : List Expr) (hpl : paramsP.length = nP)
    (hp : ∀ x ∈ paramsP, Expr.WScoped nP x) (k : Ind.ClassKey) (kP : ConLeche.ClassKey) :
    CSpecF σ Pf env fe
      (fun st => denoteEList st params = some paramsP ∧ dClassKey st k = some kP)
      (Ind.classKeyOf nP params k)
      (fun st r v => dClassKey st r = some v ∧ ∀ x ∈ v.ds, Expr.WScoped nP x)
      (ConLeche.classKeyOf (m := CheckM) nP paramsP kP) := by
  intro s₀ s' r hok hpre hrun
  simp only [Ind.classKeyOf] at hrun
  obtain ⟨k2, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hk2⟩ := classKeyCanon_spec params paramsP k kP s₀ s1 k2 hok.state hpre k1
  simp only [dClassKey, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hk2
  obtain ⟨ind, hind, lvls, hlvls, ds, hds, hkc⟩ := hk2
  obtain ⟨cl, s2, k2', z2⟩ := AM.bind_ok z1
  obtain ⟨p2, rfl⟩ := allM_E_pstep_grB' (F := fun x => x.bvarB == 0 && decide (x.fvarB ≤ nP))
    (fun _ => True) (fun _ h => h)
    (fun e eP s₀ s' b hok _ he hrun => RC.closed1_run h29 hok he hrun)
    k2.ds ds s1 s2 cl p1.ok trivial hds k2'
  obtain ⟨hcl, z3⟩ := AM.dunless_ok AM.Never.fail_any z2
  have hkc' : ds = (ConLeche.classKeyCanon paramsP kP).ds := by rw [← hkc]
  rw [hkc'] at hcl hds
  have hw : ∀ x ∈ (ConLeche.classKeyCanon paramsP kP).ds, Expr.WScoped nP x := by
    intro x hx
    have hx' := List.all_eq_true.mp hcl x hx
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx'
    simp only [ConLeche.classKeyCanon, List.mem_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact ConLeche.replaceFVars_WScoped_of_below
      (fun i r hr => hp r (List.mem_of_getElem? hr))
      (fun i hi => by simp [hpl, hi]) y (ConLeche.Expr.fvarB_le hx'.2)
  have c12 := (p1.trans p2).toCore hok
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
  refine ⟨c12, ConLeche.classKeyCanon paramsP kP, ⟨?_, hw⟩, ?_⟩
  · have e1 := decodeN_ext p2.ext hind
    have e2 := decodeLs_ext p2.ext hlvls
    simp only [dClassKey, e1, e2, denoteEList_ext_grB' p2.ext hds, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]
    rw [← hkc]
  · simp only [ConLeche.classKeyOf]
    rw [ite_eq_left hcl]
    first
    | exact FOk.pure _
    | exact FOk.seq (FOk.pure ()) (FOk.pure _)
    | exact FOk.bind (FOk.pure ()) (FOk.pure _)

theorem classKeysOf_spec {env : Env} (fe : EnvV) (nP : Nat) (h29 : nP ≤ 2 ^ 29) (params : List Handle)
    (paramsP : List Expr) (hpl : paramsP.length = nP)
    (hp : ∀ x ∈ paramsP, Expr.WScoped nP x) :
    ∀ (ks : List Ind.ClassKey) (ksP : List ConLeche.ClassKey) (acc : List Ind.ClassKey)
      (accP : List ConLeche.ClassKey), (∀ k ∈ accP, ∀ x ∈ k.ds, Expr.WScoped nP x) →
    CSpecF σ Pf env fe
      (fun st => denoteEList st params = some paramsP ∧
        ks.mapM (dClassKey st) = some ksP ∧ acc.mapM (dClassKey st) = some accP)
      (List.mapM.loop (Ind.classKeyOf nP params) ks acc)
      (fun st r v => r.mapM (dClassKey st) = some v ∧ ∀ k ∈ v, ∀ x ∈ k.ds, Expr.WScoped nP x)
      (List.mapM.loop (ConLeche.classKeyOf (m := CheckM) nP paramsP) ksP accP) := by
  intro ks
  induction ks with
  | nil =>
    intro ksP acc accP hwacc s₀ s' r hok hpre hrun
    obtain ⟨-, hks, hacc⟩ := hpre
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hks
    subst hks
    simp only [List.mapM.loop] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, accP.reverse, ⟨mapM_option_reverse hacc,
      fun k hk => hwacc k (List.mem_reverse.mp hk)⟩, FOk.pure _⟩
  | cons k ks ih =>
    intro ksP acc accP hwacc s₀ s' r hok hpre hrun
    obtain ⟨hpar, hks, hacc⟩ := hpre
    obtain ⟨kP, ksP', rfl, hkd, hks'⟩ := mapM_option_cons_inv hks
    simp only [List.mapM.loop] at hrun
    obtain ⟨b, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨c1, bP, ⟨hb, hwb⟩, hF⟩ := classKeyOf_spec (env := env) (Pf := Pf) fe nP h29 params paramsP
      hpl hp k kP s₀ s1 b hok ⟨hpar, hkd⟩ k1
    obtain ⟨c2, v, hv, hG⟩ := ih ksP' (b :: acc) (bP :: accP)
      (fun k' hk' => by
        rcases List.mem_cons.mp hk' with rfl | hk'
        · exact hwb
        · exact hwacc k' hk') s1 s' r c1.ok
      ⟨denoteEList_ext_grB' c1.ext hpar, dClassKey_ext.list c1.ext _ _ hks', by
        simp only [List.mapM_cons, hb, dClassKey_ext.list c1.ext _ _ hacc, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def]⟩ z1
    exact ⟨c1.trans c2, v, hv, by simp only [List.mapM.loop]; exact FOk.bind hF hG⟩

namespace GR

theorem filter_member_length {st : Store} (t : Nat) :
    ∀ {ms : List Ind.TargetMajor} {MsP : List ConLeche.TargetMajor},
      ms.mapM (dMajor st) = some MsP →
      (ms.filter (·.member == some t)).length = (MsP.filter (·.member == some t)).length
  | [], _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | m :: ms, _, h => by
    obtain ⟨mP, MsP', rfl, hm, hms⟩ := mapM_option_cons_inv h
    have hmem := (dMajor_inv hm).2.2.2.2.2.2.1
    simp only [List.filter_cons, hmem]
    split <;> simp [filter_member_length t hms]

end GR

theorem checkBlockClasses_spec {env₁ : Env} (fe₁ : EnvV)
    (henv₁ : EnvWF env₁)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape) (params : List Handle)
    (paramsP : List Expr) (h29 : pP.nP ≤ 2 ^ 29) (hpl : paramsP.length = pP.nP)
    (hp : ∀ x ∈ paramsP, Expr.WScoped pP.nP x) :
    CSpecF σ Pf env₁ fe₁
      (fun st => dShape st p = some pP ∧ denoteEList st params = some paramsP)
      (Ind.checkBlockClasses .verified fe₁ p params)
      (fun st r v => dClassRead st r.1 = some v.1 ∧ r.2.mapM (dMajor st) = some v.2 ∧
        ∀ M ∈ v.2, Cached.ClassMajScoped pP.nP M)
      (ConLeche.checkBlockClasses (pureOps .verified) (mkFEnv env₁) pP paramsP) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hsh, hpar⟩ := hpre
  obtain ⟨-, hrecs, hnP, -, -, -, -⟩ := dShape_inv hsh
  have hk' := BlockShape.k_spec hsh
  simp only [Ind.checkBlockClasses] at hrun
  simp only [ConLeche.checkBlockClasses]
  obtain ⟨o, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, ho⟩ := classRead_spec p pP env₁ fe₁ p.nP p.recs pP.recs s₀ s1 o hok.state
    ⟨hsh, (hI (σ := σ)).view hok.kok, hrecs⟩ k1
  rw [hnP] at ho
  have c1 := p1.toCore hok
  cases o with
  | none => exact absurd z1 (fun hc => AM.fail_ok hc)
  | some rd =>
    obtain ⟨rdP, hrdP, hrd⟩ := ho
    rw [hrdP]
    dsimp only at z1
    have hsl : rd.slots.mapM (dSlot (IndCtx.store s1)) = some rdP.slots := by
      simp only [dClassRead, Option.map_eq_some_iff] at hrd
      obtain ⟨q, hq, rfl⟩ := hrd
      exact hq
    have hrc : rd.recCls = rdP.recCls := by
      simp only [dClassRead, Option.map_eq_some_iff] at hrd
      obtain ⟨q, hq, rfl⟩ := hrd
      rfl
    have hcls := classes_denote rd.recCls hsl
    have hclsP : ConLeche.ClassRead.classes ⟨rdP.slots, rd.recCls⟩ = rdP.classes := by
      rw [hrc]
    rw [hclsP] at hcls
    obtain ⟨keys, s2, k2, z2⟩ := AM.bind_ok z1
    rw [hnP] at k2
    obtain ⟨c2, keysP, ⟨hkeys, hwk⟩, hF2⟩ := classKeysOf_spec (Pf := Pf) (env := env₁) fe₁ pP.nP h29 params paramsP
      hpl hp _ _ [] [] (fun _ h => nomatch h) s1 s2 keys c1.ok
      ⟨denoteEList_extP_grB' c1.ext _ _ hpar, hcls, rfl⟩ k2
    have c12 := c1.trans c2
    obtain ⟨ms, s3, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨c3, MsP, ⟨hms, hMs⟩, hF3⟩ := classMajors_spec (Pf := Pf) fe₁ henv₁ p pP
      params paramsP hpl hp h29 keys keysP (fun k hk x hx => ⟨pP.nP, hwk k hk x hx⟩) s2 s3 ms c2.ok
      ⟨dShape_ext c12.ext _ _ hsh, denoteEList_extP_grB' c12.ext _ _ hpar, hkeys⟩ k3
    have hall : ((List.range p.k).all fun t => (ms.filter (·.member == some t)).length == 1) =
        ((List.range pP.k).all fun t => (MsP.filter (·.member == some t)).length == 1) := by
      rw [hk']
      congr 1
      funext t
      rw [GR.filter_member_length t hms]
    by_cases h1 : ((List.range pP.k).all fun t => (MsP.filter (·.member == some t)).length == 1)
      = true
    · rw [← hall] at h1
      rw [ite_eq_left h1] at z3
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
      rw [hall] at h1
      refine ⟨c12.trans c3, (rdP, MsP), ⟨dClassRead_ext (c2.ext.trans c3.ext) _ _ hrd, hms, hMs⟩,
        ?_⟩
      refine FOk.bind FOk.unwrapOr (FOk.bind hF2 (FOk.bind hF3 ?_))
      rw [ite_eq_left h1]
      exact FOk.seq (FOk.pure ()) (FOk.pure _)
    · rw [← hall] at h1
      rw [ite_eq_right h1] at z3
      exact absurd z3 (fun hc => AM.fail_ok hc)

@[expose] def dSeed (st : Store) (q : Ind.NestKey × Nat) : Option (ConLeche.NestKey × Nat) :=
  (dKey st q.1).map (·, q.2)

theorem classSeeds_spec (fnd : ConLeche.Name → Option ConstantInfo) (ctx : Ind.NestCtx)
    (ctxP : ConLeche.NestCtx) (h29 : ctxP.nP ≤ 2 ^ 29) (holes : List Handle) (holesP : List Expr) :
    ∀ (ms : List Ind.TargetMajor) (MsP : List ConLeche.TargetMajor),
    PSpecP σ (fun st => dCtx st fnd ctx = some ctxP ∧ denoteEList st holes = some holesP ∧
        ms.mapM (dMajor st) = some MsP)
      (Ind.classSeeds ctx holes ms)
      (fun st r => r.mapM (dSeed st) = some (ConLeche.classSeeds ctxP holesP MsP)) := by
  intro ms
  induction ms with
  | nil =>
    intro MsP s₀ s' r hok hpre hrun
    obtain ⟨-, -, hms⟩ := hpre
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hms
    subst hms
    simp only [Ind.classSeeds] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons m ms ih =>
    intro MsP s₀ s' r hok hpre hrun
    obtain ⟨hctx, hholes, hms⟩ := hpre
    obtain ⟨mP, MsP', rfl, hm, hms'⟩ := mapM_option_cons_inv hms
    obtain ⟨hind, hlvls, hds, hnPc, -, -, hmem, -, -⟩ := dMajor_inv hm
    simp only [Ind.classSeeds] at hrun
    simp only [ConLeche.classSeeds, List.filterMap_cons] at ⊢ ih
    cases hmm : m.member with
    | some t =>
      rw [hmm] at hrun
      rw [← hmem, hmm]
      exact ih MsP' s₀ s' r hok ⟨hctx, hholes, hms'⟩ hrun
    | none =>
      rw [hmm] at hrun
      rw [← hmem, hmm]
      dsimp only at hrun
      obtain ⟨sd, s1, k1, z1⟩ := AM.bind_ok hrun
      obtain ⟨p1, hsd, hsd2⟩ := nestSeedOf_spec fnd ctx ctxP holes holesP m.ind mP.ind m.lvls
        mP.lvls m.ds mP.ds m.nPc h29 s₀ s1 sd hok ⟨hctx, hholes, hind, hlvls, hds⟩ k1
      obtain ⟨rest, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨p2, hrest⟩ := ih MsP' s1 s2 rest p1.ok
        ⟨dCtx_ext fnd p1.ext _ _ hctx, denoteEList_ext_grB' p1.ext hholes,
          dMajor_ext.list p1.ext _ _ hms'⟩ k2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
      refine ⟨p1.trans p2, ?_⟩
      simp only [Option.isNone_none, ↓reduceIte, List.mapM_cons, hrest, Option.bind_eq_bind,
        Option.pure_def]
      simp only [dSeed, dKey_ext p2.ext _ _ hsd, Option.map_some, hsd2, hnPc, Option.bind_some]
      rfl

end ConLecheX86.Link.Ind
