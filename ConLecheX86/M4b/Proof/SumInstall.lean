-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module
public import ConLecheX86.M4b.Proof.StructInstall
public import ConLeche.Verify.Inductives.DirectInv
public import ConLeche.Verify.IndFrame
public import ConLecheX86.M4b.Proof.FieldTele
public import ConLecheX86.M4b.Proof.StructParts
public import ConLecheX86.M4b.Proof.Rel
public import ConLeche.Verify.Cached.BridgeCS3
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.NewText
public import ConLecheX86.M4b.Proof.Compat
public import ConLecheX86.M3a.InstListLink

@[expose] public section

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}

section Helpers

theorem mapM_option_ext_sum' {α β : Type} {f g : α → Option β}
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
        rw [h x y hx, mapM_option_ext_sum' h xs zs hxs]
        exact hm

theorem mapM_option_cons_inv_sum' {α β : Type} {f : α → Option β} {x : α} {xs : List α}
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

theorem mapM_option_cons_sum' {α β : Type} {f : α → Option β} {x : α} {xs : List α}
    {y : β} {ys : List β} (hx : f x = some y) (hxs : xs.mapM f = some ys) :
    (x :: xs).mapM f = some (y :: ys) := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, hx, hxs,
    Option.bind_some]

theorem mapM_option_append_sum' {α β : Type} {f : α → Option β} :
    ∀ {xs ys : List α} {a b : List β}, xs.mapM f = some a → ys.mapM f = some b →
      (xs ++ ys).mapM f = some (a ++ b) := by
  intro xs
  induction xs with
  | nil =>
    intro ys a b ha hb
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at ha
    subst ha; simpa using hb
  | cons x xs ih =>
    intro ys a b ha hb
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at ha
    cases hx : f x with
    | none => rw [hx] at ha; simp at ha
    | some y =>
      cases hxs : xs.mapM f with
      | none => rw [hx, hxs] at ha; simp at ha
      | some zs =>
        rw [hx, hxs] at ha
        simp only [Option.bind_some, Option.some.injEq] at ha
        subst ha
        simp only [List.cons_append, List.mapM_cons, Option.bind_eq_bind, Option.pure_def, hx,
          ih hxs hb, Option.bind_some]

theorem denote_ext_sum' {st st' : Store} {h : Handle} {e : Expr}
    (hd : st.decodeE h = some e) (hx : Store.Ext st st') : st'.decodeE h = some e :=
  decodeE_ext hx hd

theorem denoteN_ext_sum' {st st' : Store} {c : Handle} {x : ConLeche.Name}
    (hd : st.decodeN c = some x) (hx : Store.Ext st st') : st'.decodeN c = some x :=
  decodeN_ext hx hd

theorem denoteL_ext_sum' {st st' : Store} {c : Handle} {u : Level}
    (hd : st.decodeL c = some u) (hx : Store.Ext st st') : st'.decodeL c = some u :=
  decodeL_ext hx hd

theorem denoteCV_ext_sum' {st st' : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) (hx : Store.Ext st st') : Store.decCV st' cv = some c :=
  decCV_ext hx h

theorem denoteEList_ext_sum' {st st' : Store} (hx : Store.Ext st st') :
    ∀ (rs : List Handle) (xs : List Expr),
      denoteEList st rs = some xs → denoteEList st' rs = some xs := by
  intro rs xs h
  rw [denoteEList_eq_mapM] at h ⊢
  exact mapM_option_ext_sum' (fun _ _ hd => decodeE_ext hx hd) rs xs h

theorem denoteNListE_ext_sum' {st st' : Store} (hx : Store.Ext st st')
    (hs : List Handle) (xs : List ConLeche.Name)
    (h : denoteNList st hs = some xs) : denoteNList st' hs = some xs := by
  rw [denoteNList_eq_mapM] at h ⊢
  exact mapM_option_ext_sum' (fun _ _ hd => decodeN_ext hx hd) hs xs h

theorem denoteCtors_ext_sum' {st st' : Store} (hx : Store.Ext st st') :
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
        rw [denoteCV_ext_sum' hcv hx, denoteCtors_ext_sum' hx cs rest hr]
        exact h

/-- the store read, applied. -/
theorem getStore_apply_sum' (s : σ) : (getStore : AM σ Store) s = .ok (IndCtx.store s, s) := rfl

/-- a program that first reads the store. -/
theorem getStore_bind_sum' {α : Type} (f : Store → AM σ α) (s : σ) :
    ((getStore : AM σ Store) >>= f) s = f (IndCtx.store s) s := rfl

/-- the kind of an expression node (`tagOf`'s answer). -/
def tagN_sum' : NodeE → ETag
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

theorem tagOf_run_sum' {h : Handle} {s s' : σ} {t : ETag}
    (hrun : (tagOf h : AM σ ETag) s = .ok (t, s')) :
    s' = s ∧ ∃ v, (IndCtx.store s).viewE? h = some v ∧ t = tagN_sum' v := by
  unfold tagOf at hrun
  rw [getStore_bind_sum'] at hrun
  revert hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some v =>
    cases v <;> intro hrun <;> obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun <;> exact ⟨rfl, _, rfl, rfl⟩

theorem viewSort_run_sum' {h : Handle} {s s' : σ} {o : Option Handle}
    (hrun : (viewSort h : AM σ (Option Handle)) s = .ok (o, s')) :
    s' = s ∧ ∀ u, o = some u → (IndCtx.store s).viewE? h = some (.sort u) := by
  unfold viewSort at hrun
  rw [getStore_bind_sum'] at hrun
  revert hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hrun; obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, fun _ h => nomatch h⟩
  | some v =>
    cases v <;> intro hrun <;> obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun <;>
      exact ⟨rfl, fun _ h => by cases h <;> rfl⟩

theorem viewApp_run_sum' {h : Handle} {s s' : σ} {o : Option (Handle × Handle)}
    (hrun : (viewApp h : AM σ (Option (Handle × Handle))) s = .ok (o, s')) :
    s' = s ∧ ∀ f a, o = some (f, a) → (IndCtx.store s).viewE? h = some (.app f a) := by
  unfold viewApp at hrun
  rw [getStore_bind_sum'] at hrun
  revert hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hrun; obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, fun _ _ h => nomatch h⟩
  | some v =>
    cases v <;> intro hrun <;> obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun <;>
      exact ⟨rfl, fun _ _ h => by cases h <;> rfl⟩

theorem viewFVarTy_run_sum' {h : Handle} {s s' : σ} {o : Option Handle}
    (hrun : (viewFVarTy h : AM σ (Option Handle)) s = .ok (o, s')) :
    s' = s ∧ ∀ t, o = some t → ∃ i, (IndCtx.store s).viewE? h = some (.fvar i t) := by
  unfold viewFVarTy at hrun
  rw [getStore_bind_sum'] at hrun
  revert hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hrun; obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, fun _ h => nomatch h⟩
  | some v =>
    cases v <;> intro hrun <;> obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun <;>
      exact ⟨rfl, fun _ h => by cases h <;> exact ⟨_, rfl⟩⟩

theorem viewBind_run_sum' {h : Handle} {s s' : σ} {o : Option (Handle × Handle)}
    (hrun : (viewBind h : AM σ (Option (Handle × Handle))) s = .ok (o, s')) :
    s' = s ∧ ∀ t b, o = some (t, b) → ((IndCtx.store s).viewE? h = some (.lam t b) ∨
      (IndCtx.store s).viewE? h = some (.forallE t b)) := by
  unfold viewBind at hrun
  rw [getStore_bind_sum'] at hrun
  revert hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hrun; obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, fun _ _ h => nomatch h⟩
  | some v =>
    cases v <;> intro hrun <;> obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun <;>
      exact ⟨rfl, fun _ _ h => by cases h <;> simp⟩

theorem failDanglingE_ok_sum' {α : Type} {r : α} {s s' : σ}
    (h : (failDanglingE : AM σ α) s = .ok (r, s')) : False := AM.fail_ok h

/-- an expression handle's view, from its decode. -/
theorem view_of_decode_sum' {st : Store} {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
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

theorem decE_fvar_sum' {st : Store} (hwf : st.WF) {h t : Handle} {i : Nat} {e : Expr}
    (hv : st.viewE? h = some (.fvar i t)) (hd : st.decodeE h = some e) :
    ∃ et, e = .fvar (Store.numIn st.ctx h i) et ∧ st.decodeE t = some et := by
  rw [decodeE_of_view hwf hv] at hd
  dsimp only at hd
  cases ht : st.decodeE t with
  | none => rw [ht] at hd; simp at hd
  | some et => rw [ht] at hd; simp only [Option.map_some, Option.some.injEq] at hd; exact ⟨et, hd.symm, rfl⟩

theorem decE_forallE_sum' {st : Store} (hwf : st.WF) {h t b : Handle} {e : Expr}
    (hv : st.viewE? h = some (.forallE t b)) (hd : st.decodeE h = some e) :
    ∃ et eb, e = .forallE et eb ∧ st.decodeE t = some et ∧ st.decodeE b = some eb := by
  rw [decodeE_of_view hwf hv] at hd
  dsimp only at hd
  obtain ⟨et, eb, h1, h2, h3⟩ := opt2_eq_some.mp hd
  exact ⟨et, eb, h3.symm, h1, h2⟩

theorem decE_app_sum' {st : Store} (hwf : st.WF) {h f a : Handle} {e : Expr}
    (hv : st.viewE? h = some (.app f a)) (hd : st.decodeE h = some e) :
    ∃ ef ea, e = .app ef ea ∧ st.decodeE f = some ef ∧ st.decodeE a = some ea := by
  rw [decodeE_of_view hwf hv] at hd
  dsimp only at hd
  obtain ⟨ef, ea, h1, h2, h3⟩ := opt2_eq_some.mp hd
  exact ⟨ef, ea, h3.symm, h1, h2⟩

theorem decE_sort_sum' {st : Store} (hwf : st.WF) {h u : Handle} {e : Expr}
    (hv : st.viewE? h = some (.sort u)) (hd : st.decodeE h = some e) :
    ∃ lu, e = .sort lu ∧ st.decodeL u = some lu := by
  rw [decodeE_of_view hwf hv] at hd
  dsimp only at hd
  cases hu : st.decodeL u with
  | none => rw [hu] at hd; simp at hd
  | some lu => rw [hu] at hd; simp only [Option.map_some, Option.some.injEq] at hd; exact ⟨lu, hd.symm, rfl⟩

theorem tagN_fvar_sum' {v : NodeE} (h : tagN_sum' v = ETag.fvar) : ∃ i t, v = .fvar i t := by
  cases v <;> simp [tagN_sum'] at h ⊢

theorem tagN_forallE_sum' {v : NodeE} (h : tagN_sum' v = ETag.forallE) : ∃ t b, v = .forallE t b := by
  cases v <;> simp [tagN_sum'] at h ⊢

theorem tagN_app_sum' {v : NodeE} (h : tagN_sum' v = ETag.app) : ∃ f a, v = .app f a := by
  cases v <;> simp [tagN_sum'] at h ⊢

theorem tagN_sort_sum' {v : NodeE} (h : tagN_sum' v = ETag.sort) : ∃ u, v = .sort u := by
  cases v <;> simp [tagN_sum'] at h ⊢

theorem fvarTypeD_run_sum' {s₀ s' : σ} {h r : Handle} {hP : Expr}
    (hok : StateOK s₀) (hd : (IndCtx.store s₀).decodeE h = some hP)
    (hrun : (fvarTypeD h : AM σ Handle) s₀ = .ok (r, s')) :
    s' = s₀ ∧ (IndCtx.store s₀).decodeE r = some hP.fvarTypeD := by
  unfold fvarTypeD at hrun
  obtain ⟨t, s₁, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_sum' k1
  rcases AM.ite_ok z1 with ⟨htg, z2⟩ | ⟨htg, z2⟩
  · obtain ⟨i, ty, rfl⟩ := tagN_fvar_sum' (by simpa using htg)
    obtain ⟨o, s₂, k2, z3⟩ := AM.bind_ok z2
    obtain ⟨rfl, ho⟩ := viewFVarTy_run_sum' k2
    cases o with
    | none => exact absurd z3 (fun h => failDanglingE_ok_sum' h)
    | some ty' =>
      obtain ⟨i', hv'⟩ := ho ty' rfl
      rw [hv] at hv'
      cases hv'
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
      obtain ⟨et, rfl, het⟩ := decE_fvar_sum' hok.wf hv hd
      exact ⟨rfl, het⟩
  · obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨rfl, ?_⟩
    cases hP with
    | fvar i et =>
      obtain ⟨_, _, -, hv', -⟩ := decodeE_fvar_inv hd
      rw [hv] at hv'; cases hv'; simp [tagN_sum'] at htg
    | _ => exact hd

theorem denoteEList_snoc_sum' {st : Store} {as : List Handle} {a : Handle} {xs : List Expr} {x : Expr}
    (h1 : denoteEList st as = some xs) (h2 : st.decodeE a = some x) :
    denoteEList st (as ++ [a]) = some (xs ++ [x]) := by
  rw [denoteEList_eq_mapM] at h1 ⊢
  exact mapM_option_append_sum' h1 (mapM_option_cons_sum' h2 rfl)

theorem getAppFn_run_sum' : ∀ {fuel : Nat} {s₀ s' : σ} {h r : Handle} {hP : Expr},
    StateOK s₀ → (IndCtx.store s₀).decodeE h = some hP →
    (getAppFn fuel h : AM σ Handle) s₀ = .ok (r, s') →
    s' = s₀ ∧ (IndCtx.store s₀).decodeE r = some hP.getAppFn
  | 0, _, _, _, _, _, _, _, hrun => absurd hrun (fun h => AM.fail_ok h)
  | fuel + 1, s₀, s', h, r, hP, hok, hd, hrun => by
    unfold getAppFn at hrun
    obtain ⟨t, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_sum' k1
    rcases AM.ite_ok z1 with ⟨htg, z2⟩ | ⟨htg, z2⟩
    · obtain ⟨f, a, rfl⟩ := tagN_app_sum' (by simpa using htg)
      obtain ⟨o, s₂, k2, z3⟩ := AM.bind_ok z2
      obtain ⟨rfl, ho⟩ := viewApp_run_sum' k2
      cases o with
      | none => exact absurd z3 (fun h => failDanglingE_ok_sum' h)
      | some p =>
        obtain ⟨f', a'⟩ := p
        have hv' := ho f' a' rfl
        rw [hv] at hv'
        cases hv'
        obtain ⟨ef, ea, rfl, hf, -⟩ := decE_app_sum' hok.wf hv hd
        obtain ⟨h1, h2⟩ := getAppFn_run_sum' hok hf z3
        exact ⟨h1, by simpa [Expr.getAppFn] using h2⟩
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
      refine ⟨rfl, ?_⟩
      cases hP with
      | app ef ea =>
        obtain ⟨_, _, hv', -⟩ := decodeE_app_inv hd
        rw [hv] at hv'; cases hv'; simp [tagN_sum'] at htg
      | _ => exact hd

theorem getAppArgs_run_sum' : ∀ {fuel : Nat} {s₀ s' : σ} {h : Handle} {rs : List Handle} {hP : Expr},
    StateOK s₀ → (IndCtx.store s₀).decodeE h = some hP →
    (getAppArgs fuel h : AM σ (List Handle)) s₀ = .ok (rs, s') →
    s' = s₀ ∧ denoteEList (IndCtx.store s₀) rs = some hP.getAppArgs
  | 0, _, _, _, _, _, _, _, hrun => absurd hrun (fun h => AM.fail_ok h)
  | fuel + 1, s₀, s', h, rs, hP, hok, hd, hrun => by
    unfold getAppArgs at hrun
    obtain ⟨t, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_sum' k1
    rcases AM.ite_ok z1 with ⟨htg, z2⟩ | ⟨htg, z2⟩
    · obtain ⟨f, a, rfl⟩ := tagN_app_sum' (by simpa using htg)
      obtain ⟨o, s₂, k2, z3⟩ := AM.bind_ok z2
      obtain ⟨rfl, ho⟩ := viewApp_run_sum' k2
      cases o with
      | none => exact absurd z3 (fun h => failDanglingE_ok_sum' h)
      | some p =>
        obtain ⟨f', a'⟩ := p
        have hv' := ho f' a' rfl
        rw [hv] at hv'
        cases hv'
        obtain ⟨ef, ea, rfl, hf, ha⟩ := decE_app_sum' hok.wf hv hd
        obtain ⟨as, s₃, k3, z4⟩ := AM.bind_ok z3
        obtain ⟨rfl, h2⟩ := getAppArgs_run_sum' hok hf k3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z4
        exact ⟨rfl, by simpa [Expr.getAppArgs] using denoteEList_snoc_sum' h2 ha⟩
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
      refine ⟨rfl, ?_⟩
      cases hP with
      | app ef ea =>
        obtain ⟨_, _, hv', -⟩ := decodeE_app_inv hd
        rw [hv] at hv'; cases hv'; simp [tagN_sum'] at htg
      | _ => simp [Expr.getAppArgs, denoteEList]

theorem stripPis_some_sum' : ∀ {k : Nat} {s₀ s' : σ} {c : Handle} {cP : Expr}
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
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_sum' k1
    rcases AM.ite_ok z1 with ⟨htg, z2⟩ | ⟨htg, z2⟩
    · obtain ⟨ty, bd, rfl⟩ := tagN_forallE_sum' (by simpa using htg)
      obtain ⟨o, s₂, k2, z3⟩ := AM.bind_ok z2
      obtain ⟨rfl, ho⟩ := viewBind_run_sum' k2
      cases o with
      | none => exact absurd z3 (fun h => failDanglingE_ok_sum' h)
      | some p =>
        obtain ⟨ty', bd'⟩ := p
        have hv' := ho ty' bd' rfl
        rw [hv] at hv'
        rcases hv' with hv' | hv' <;> cases hv'
        obtain ⟨et, eb, rfl, het, heb⟩ := decE_forallE_sum' hok.wf hv hd
        obtain ⟨q, s₃, k3, z4⟩ := AM.bind_ok z3
        cases q with
        | none => obtain ⟨he, -⟩ := AM.pure_ok z4; exact nomatch he
        | some q =>
          obtain ⟨he, rfl⟩ := AM.pure_ok z4
          simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨rfl, xs, x, h1, h2, h3⟩ := stripPis_some_sum' hok heb k3
          refine ⟨rfl, et :: xs, x, ?_, ?_, h3⟩
          · simp [Expr.stripPis, h1]
          · simp [denoteEList, het, h2]
    · obtain ⟨he, -⟩ := AM.pure_ok z2; exact nomatch he

/-- **An intern, as a run**: a pure-grade step (the store grows, M2's `intern_grows`, and the core's
invariant is kept at every view, `ISpec.grow`), and the store's own intern answered. -/
theorem intern_run_sum' {v : Node} {s s' : σ} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : (intern v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern v = some (h, IndCtx.store s') := by
  unfold intern at hrun
  rw [getStore_bind_sum'] at hrun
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

theorem zeroLevel_run_sum' {s s' : σ} {z : Handle} (hok : StateOK s)
    (hrun : (zeroLevel : AM σ Handle) s = .ok (z, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeL z = some .zero := by
  obtain ⟨p, hi⟩ := intern_run_sum' (v := .l .zero) hok trivial hrun
  exact ⟨p, (mkLZero_spec hok.wf hi).2.2⟩

theorem internConstE_run_sum' {s s' : σ} {n us h : Handle} {nP : ConLeche.Name} {usP : List Level}
    (hok : StateOK s) (hn : (IndCtx.store s).decodeN n = some nP)
    (hus : (IndCtx.store s).decodeLs us = some usP)
    (hrun : (internE (.const n us) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.const nP usP) := by
  obtain ⟨p, hi⟩ := intern_run_sum' (v := .e (.const n us)) hok
    (by simp only [Store.KidsOK, hn, hus, Option.isSome_some, and_self]) hrun
  exact ⟨p, (mkConst_spec hok.wf hn hus hi).2.2⟩

/-- con-ron `internName` as a run: the name is interned, and decodes to itself. -/
theorem internName_run_sum' : ∀ (n : ConLeche.Name) {s s' : σ} {h : Handle}, StateOK s →
    (internName n : AM σ Handle) s = .ok (h, s') →
    PStep s s' ∧ (IndCtx.store s').decodeN h = some n
  | .anonymous, s, s', h, hok, hrun => by
    unfold internName at hrun
    obtain ⟨p, hi⟩ := intern_run_sum' (v := .n .anonymous) hok trivial hrun
    exact ⟨p, (mkNAnon_spec hok.wf hi).2.2⟩
  | .str pre x, s, s', h, hok, hrun => by
    unfold internName at hrun
    obtain ⟨ph, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hp⟩ := internName_run_sum' pre hok k1
    obtain ⟨sh, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hi2⟩ := intern_run_sum' (v := .s x) p1.ok trivial k2
    have hs := (internS_spec p1.ok.wf hi2).2.2
    have hp2 := decodeN_ext p2.ext hp
    obtain ⟨p3, hi3⟩ := intern_run_sum' (v := .n (.str ph sh)) p2.ok
      (by simp only [Store.KidsOK, hp2, hs, Option.isSome_some, and_self]) z2
    exact ⟨p1.trans (p2.trans p3), (mkNStr_spec p2.ok.wf hp2 hs hi3).2.2⟩
  | .num pre k, s, s', h, hok, hrun => by
    unfold internName at hrun
    obtain ⟨ph, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hp⟩ := internName_run_sum' pre hok k1
    obtain ⟨p3, hi3⟩ := intern_run_sum' (v := .n (.num ph k)) p1.ok
      (by simp only [Store.KidsOK, hp, Option.isSome_some]) z1
    exact ⟨p1.trans p3, (mkNNum_spec p1.ok.wf hp hi3).2.2⟩

theorem readLevelM_run_sum' {s s' : σ} {h : Handle} {u : Level}
    (hrun : (readLevelM h : AM σ Level) s = .ok (u, s')) :
    s' = s ∧ (IndCtx.store s).decodeL h = some u := by
  unfold readLevelM at hrun
  rw [getStore_bind_sum'] at hrun
  revert hrun
  cases hd : (IndCtx.store s).decodeL h with
  | none => intro hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some v => intro hrun; obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, rfl⟩

theorem denoteCV_type_sum' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) : st.decodeE cv.type = some c.type := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨n, -, ls, -, t, ht, rfl⟩ := h
  exact ht

/-- con-ron `ExprOps.denoteEList_getElem?`: a denoted list at an index. -/
theorem denoteEList_getElem?_sum' {st : Store} : ∀ {xs : List Handle} {xsP : List Expr},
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
          exact denoteEList_getElem?_sum' hr hx

theorem ovl_find_bind_sum' {st : Store} (hwf : st.WF) {n : Handle} {N : ConLeche.Name}
    (hN : st.decodeN n = some N) : ∀ {cs : List CInfoH} {os : List ConstantInfo},
    cs.mapM st.decCI = some os →
    (cs.find? (fun c => c.cv.name == n)).bind st.decCI = os.find? (·.name == N)
  | [], os, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | c :: cs, os, h => by
    obtain ⟨ci, os', rfl, hc, hcs⟩ := mapM_option_cons_inv_sum' h
    have hb : (c.cv.name == n) = (ci.name == N) := (beq_decodeN hwf (EnvGrow.decCI_name hc) hN).symm
    simp only [List.find?_cons, hb]
    cases ci.name == N with
    | true => simp [hc]
    | false => exact ovl_find_bind_sum' hwf hN hcs

theorem EnvOKV.of_base_sum' {st : Store} {V : EnvV} {P env : Env} (hwf : st.WF)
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
    have hov := ovl_find_bind_sum' hwf hN hos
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

/-- an expression handle's decode, read off its view (M1's `decodeE_of_view`, inverted). -/
theorem decE_inv_sum' {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} {e : Expr}
    (hv : st.viewE? h = some v) (hd : st.decodeE h = some e) :
    match v with
    | .bvar i => e = .bvar i
    | .fvar i t => ∃ et, e = .fvar (Store.numIn st.ctx h i) et ∧ st.decodeE t = some et
    | .sort u => ∃ lu, e = .sort lu ∧ st.decodeL u = some lu
    | .const n us => ∃ N lus, e = .const N lus ∧ st.decodeN n = some N ∧ st.decodeLs us = some lus
    | .app f a => ∃ ef ea, e = .app ef ea ∧ st.decodeE f = some ef ∧ st.decodeE a = some ea
    | .lam t b => ∃ et eb, e = .lam et eb ∧ st.decodeE t = some et ∧ st.decodeE b = some eb
    | .forallE t b => ∃ et eb, e = .forallE et eb ∧ st.decodeE t = some et ∧ st.decodeE b = some eb
    | .letE t w b => ∃ et ew eb, e = .letE et ew eb ∧ st.decodeE t = some et ∧
        st.decodeE w = some ew ∧ st.decodeE b = some eb
    | .natLit n => e = .lit (.natVal n)
    | .strLit x => ∃ l, e = .lit l ∧ IsBytesLit x l
    | .proj sn i x => ∃ N ex, e = .proj N i ex ∧ st.decodeN sn = some N ∧ st.decodeE x = some ex := by
  have hd0 := hd
  rw [decodeE_of_view hwf hv] at hd
  cases v with
  | bvar i => exact (Option.some.inj hd).symm
  | fvar i t =>
    cases ht : st.decodeE t with
    | none => simp [ht] at hd
    | some et => simp only [ht, Option.map_some, Option.some.injEq] at hd; exact ⟨et, hd.symm, ht⟩
  | sort u =>
    cases hu : st.decodeL u with
    | none => simp [hu] at hd
    | some lu => simp only [hu, Option.map_some, Option.some.injEq] at hd; exact ⟨lu, hd.symm, hu⟩
  | const n us =>
    obtain ⟨x, y, h1, h2, h3⟩ := opt2_eq_some.mp hd; exact ⟨x, y, h3.symm, h1, h2⟩
  | app f a =>
    obtain ⟨x, y, h1, h2, h3⟩ := opt2_eq_some.mp hd; exact ⟨x, y, h3.symm, h1, h2⟩
  | lam t b =>
    obtain ⟨x, y, h1, h2, h3⟩ := opt2_eq_some.mp hd; exact ⟨x, y, h3.symm, h1, h2⟩
  | forallE t b =>
    obtain ⟨x, y, h1, h2, h3⟩ := opt2_eq_some.mp hd; exact ⟨x, y, h3.symm, h1, h2⟩
  | letE t w b =>
    obtain ⟨x, y, z, h1, h2, h3, h4⟩ := opt3_eq_some.mp hd; exact ⟨x, y, z, h4.symm, h1, h2, h3⟩
  | natLit n => exact (Option.some.inj hd).symm
  | strLit x =>
    obtain ⟨l, hl, h⟩ := decodeE_bytesLit hv hd0
    exact ⟨l, h, hl⟩
  | proj sn i x =>
    obtain ⟨a, b, h1, h2, h3⟩ := opt2_eq_some.mp hd; exact ⟨a, b, h3.symm, h1, h2⟩

theorem view_run_sum' {h : Handle} {s s' : σ} {v : NodeE}
    (hrun : (view h : AM σ NodeE) s = .ok (v, s')) :
    s' = s ∧ (IndCtx.store s).viewE? h = some v := by
  unfold view at hrun
  rw [getStore_bind_sum'] at hrun
  revert hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hrun; exact absurd hrun (fun h => AM.fail_ok h)
  | some w => intro hrun; obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, rfl⟩

theorem find_bind_sum' {α : Type} {fe : EnvV} {n : Handle} {k : Option CInfoH → AM σ α}
    {s s' : σ} {a : α} (hrun : ((fe.find? n : AM σ (Option CInfoH)) >>= k) s = .ok (a, s')) :
    k (EnvV.findV (IndCtx.store s) fe n) s = .ok (a, s') := hrun

/-- **The constants walk's invariant** (con-ron's `ReadOK`, less its `Kept.EnvExtT`): the view `fe₀`
denotes `env₀` at the store, and the core's invariant holds at SOME view of the same table (what
transports `EnvOKV` along the store's growth: `EnvOKV.of_base_sum'`). -/
structure RInv_sum' (P env₀ : Env) (fe₀ : EnvV) (s : σ) : Prop where
  state : StateOK s
  ienv : EnvOKV (IndCtx.store s) fe₀ env₀
  kok : ∃ (env₁ : Env) (fe₁ : EnvV), KOK P env₁ fe₁ s ∧ fe₁.base = fe₀.base

theorem RInv_sum'.mono_gen {P env₀ : Env} {fe₀ : EnvV} {s s' : σ} (h : RInv_sum' P env₀ fe₀ s)
    (hok : StateOK s') (hx : Store.Ext (IndCtx.store s) (IndCtx.store s'))
    (hk : ∃ (env₁ : Env) (fe₁ : EnvV), KOK P env₁ fe₁ s' ∧ fe₁.base = fe₀.base) :
    RInv_sum' P env₀ fe₀ s' := by
  obtain ⟨env₁, fe₁, hk1, hb⟩ := hk
  have hbase : EnvOK (IndCtx.store s') fe₀.base P := hb ▸ (hI (σ := σ)).base hk1
  exact ⟨hok, EnvOKV.of_base_sum' hok.wf hbase (EnvV.decode_ext hx h.ienv.decode)
    (fun k => decodeN_ext hx (h.ienv.wk k)), ⟨env₁, fe₁, hk1, hb⟩⟩

theorem RInv_sum'.mono {P env₀ : Env} {fe₀ : EnvV} {s s' : σ} (h : RInv_sum' P env₀ fe₀ s)
    (p : PStep s s') : RInv_sum' P env₀ fe₀ s' := by
  obtain ⟨env₁, fe₁, hk1, hb⟩ := h.kok
  exact h.mono_gen p.ok p.ext ⟨env₁, fe₁, p.kok _ _ _ hk1, hb⟩

theorem ReadOK.toR_sum' {P env₀ : Env} {fe₀ : EnvV} {s : σ} (h : ReadOK P env₀ fe₀ s) :
    RInv_sum' P env₀ fe₀ s :=
  ⟨h.state, h.ienv, ⟨env₀, fe₀, h.kok, rfl⟩⟩

/-- an interned name inside the walk: a pure step that keeps the invariant. -/
theorem internName_bind_sum' {α : Type} {P env₀ : Env} {fe₀ : EnvV} {N : ConLeche.Name}
    {k : Handle → AM σ α} {s s' : σ} {a : α} (hR : RInv_sum' P env₀ fe₀ s)
    (hrun : ((internName N : AM σ Handle) >>= k) s = .ok (a, s')) :
    ∃ h s₁, PStep s s₁ ∧ (IndCtx.store s₁).decodeN h = some N ∧ RInv_sum' P env₀ fe₀ s₁ ∧
      k h s₁ = .ok (a, s') := by
  obtain ⟨h, s₁, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p, hd⟩ := internName_run_sum' N hR.state k1
  exact ⟨h, s₁, p, hd, hR.mono p, z1⟩

theorem findV_isSome_sum' {st : Store} {V : EnvV} {env : Env} (hok : EnvOKV st V env) {n : Handle}
    {N : ConLeche.Name} (hn : st.decodeN n = some N) :
    (V.findV st n).isSome = (env.find? N).isSome := by
  have hf := hok.find n N hn
  have hd := hok.decode
  simp only [EnvV.decode, EnvT.decode, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at hd
  obtain ⟨envb, ⟨cs, hcs, ts, -, -⟩, os, hos, -⟩ := hd
  cases hc : V.findV st n with
  | none =>
    rw [hc] at hf
    cases hE : env.find? N with
    | none => rfl
    | some x => rw [hE] at hf; simp at hf
  | some c =>
    rw [hc] at hf
    have h1 : (st.decCI c).isSome = true := by
      unfold EnvV.findV at hc
      cases hfo : V.ovl.find? (fun c => c.cv.name == n) with
      | some c' =>
        rw [hfo] at hc
        simp only [Option.some.injEq] at hc
        subst hc
        exact EnvGrow.mapM_some_isSome hos (List.mem_of_find?_eq_some hfo)
      | none =>
        rw [hfo] at hc
        simp only at hc
        unfold EnvT.findH at hc
        split at hc
        · exact EnvGrow.mapM_some_isSome hcs (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hc))
        · simp at hc
    simp only [Option.bind_some] at hf
    rw [← hf, h1]; rfl

theorem constsResolveFFast_run_sum' {P env₀ : Env} {fe₀ : EnvV} {s s' : σ} {e : Handle} {eP : Expr}
    {r : Bool} (hR : RInv_sum' P env₀ fe₀ s) (he : (IndCtx.store s).decodeE e = some eP)
    (hrun : (constsResolveFFast fe₀ e : AM σ Bool) s = .ok (r, s')) :
    PStep s s' ∧ r = resolves env₀ eP := by
  obtain ⟨p, -, h⟩ := constsResolveFFast_run_si' hR.state hR.ienv he hrun
  exact ⟨p, h⟩

/-- `all` at a weaker test. -/
theorem all_of_imp_sum' {f g : Expr → Bool} {xs : List Expr}
    (hfg : ∀ x, f x = true → g x = true) (h : xs.all f = true) : xs.all g = true := by
  rw [List.all_eq_true] at h ⊢
  exact fun x hx => hfg x (h x hx)

/-- `fieldDomsResolve_spec` at the walk's invariant (what the constructor's stage can supply). -/
theorem fieldDomsResolve_runR_sum' {P env₀ : Env} {fe₀ : EnvV} :
    ∀ (xs : List Handle) (xsP : List Expr) {s₀ s' : σ} {b : Bool},
    RInv_sum' P env₀ fe₀ s₀ → denoteEList (IndCtx.store s₀) xs = some xsP →
    Ind.fieldDomsResolve fe₀ xs s₀ = .ok (b, s') →
    PStep s₀ s' ∧ b = xsP.all fun x => resolves env₀ x.fvarTypeD
  | [], xsP, s₀, s', b, hok, hx, hrun => by
    simp only [denoteEList, Option.some.injEq] at hx
    subst hx
    simp only [Ind.fieldDomsResolve] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok.state, rfl⟩
  | x :: xs, xsP, s₀, s', b, hok, hx, hrun => by
    simp only [denoteEList] at hx
    cases hx1 : Store.decodeE (IndCtx.store s₀) x with
    | none => rw [hx1] at hx; simp at hx
    | some xP =>
    cases hxs : denoteEList (IndCtx.store s₀) xs with
    | none => rw [hx1, hxs] at hx; simp at hx
    | some rest =>
    rw [hx1, hxs] at hx
    obtain rfl := (Option.some.inj hx).symm
    simp only [Ind.fieldDomsResolve] at hrun
    obtain ⟨t, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨e1, ht⟩ := fvarTypeD_run_sum' hok.state hx1 k1
    rw [e1] at z1
    obtain ⟨c, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hc⟩ := constsResolveFFast_run_sum' hok ht k2
    cases c with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at z2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
      exact ⟨p2, by simp [List.all_cons, ← hc]⟩
    | true =>
      simp only [ite_true] at z2
      obtain ⟨p3, hr⟩ := fieldDomsResolve_runR_sum' xs rest (hok.mono p2)
        (denoteEList_ext_sum' p2.ext _ _ hxs) z2
      exact ⟨p2.trans p3, by simp [List.all_cons, ← hc, hr]⟩

/-- `idxArgsResolve_spec` at the walk's invariant. -/
theorem idxArgsResolve_runR_sum' {P env₀ : Env} {fe₀ : EnvV} :
    ∀ (es : List Handle) (esP : List Expr) {s₀ s' : σ} {b : Bool},
    RInv_sum' P env₀ fe₀ s₀ → denoteEList (IndCtx.store s₀) es = some esP →
    Ind.idxArgsResolve fe₀ es s₀ = .ok (b, s') →
    PStep s₀ s' ∧ b = esP.all fun e => resolves env₀ e
  | [], esP, s₀, s', b, hok, hx, hrun => by
    simp only [denoteEList, Option.some.injEq] at hx
    subst hx
    simp only [Ind.idxArgsResolve] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok.state, rfl⟩
  | x :: xs, esP, s₀, s', b, hok, hx, hrun => by
    simp only [denoteEList] at hx
    cases hx1 : Store.decodeE (IndCtx.store s₀) x with
    | none => rw [hx1] at hx; simp at hx
    | some xP =>
    cases hxs : denoteEList (IndCtx.store s₀) xs with
    | none => rw [hx1, hxs] at hx; simp at hx
    | some rest =>
    rw [hx1, hxs] at hx
    obtain rfl := (Option.some.inj hx).symm
    simp only [Ind.idxArgsResolve] at hrun
    obtain ⟨c, s₂, k2, z2⟩ := AM.bind_ok hrun
    obtain ⟨p2, hc⟩ := constsResolveFFast_run_sum' hok hx1 k2
    cases c with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at z2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
      exact ⟨p2, by simp [List.all_cons, ← hc]⟩
    | true =>
      simp only [ite_true] at z2
      obtain ⟨p3, hr⟩ := idxArgsResolve_runR_sum' xs rest (hok.mono p2)
        (denoteEList_ext_sum' p2.ext _ _ hxs) z2
      exact ⟨p2.trans p3, by simp [List.all_cons, ← hc, hr]⟩

theorem denoteEList_cons_inv_sum' {st : Store} {a : Handle} {as : List Handle} {L : List Expr}
    (h : denoteEList st (a :: as) = some L) :
    ∃ x xs, L = x :: xs ∧ st.decodeE a = some x ∧ denoteEList st as = some xs := by
  simp only [denoteEList] at h
  cases hx : st.decodeE a with
  | none => rw [hx] at h; simp at h
  | some x =>
    cases hr : denoteEList st as with
    | none => rw [hx, hr] at h; simp at h
    | some xs =>
      rw [hx, hr] at h
      exact ⟨x, xs, (Option.some.inj h).symm, rfl, rfl⟩

/-- con-ron `denoteEList_length`. -/
theorem denoteEList_length_sum' {st : Store} :
    ∀ {hs : List Handle} {xs : List Expr}, denoteEList st hs = some xs → hs.length = xs.length
  | [], xs, h => by
    simp only [denoteEList, Option.some.injEq] at h
    subst h; rfl
  | a :: as, xs, h => by
    obtain ⟨y, ys, rfl, -, hys⟩ := denoteEList_cons_inv_sum' h
    simp [denoteEList_length_sum' hys]

/-- con-ron `denoteEList_take`. -/
theorem denoteEList_take_sum' {st : Store} :
    ∀ {hs : List Handle} {xs : List Expr},
      denoteEList st hs = some xs → ∀ (n : Nat),
        denoteEList st (hs.take n) = some (xs.take n)
  | [], xs, h, n => by
    simp only [denoteEList, Option.some.injEq] at h
    subst h; simp [denoteEList]
  | a :: as, xs, h, n => by
    obtain ⟨y, ys, rfl, hy, hys⟩ := denoteEList_cons_inv_sum' h
    cases n with
    | zero => simp [denoteEList]
    | succ n => simp [denoteEList, hy, denoteEList_take_sum' hys n]

/-- con-ron `denoteEList_drop`. -/
theorem denoteEList_drop_sum' {st : Store} :
    ∀ {hs : List Handle} {xs : List Expr},
      denoteEList st hs = some xs → ∀ (n : Nat),
        denoteEList st (hs.drop n) = some (xs.drop n)
  | [], xs, h, n => by
    simp only [denoteEList, Option.some.injEq] at h
    subst h; simp [denoteEList]
  | a :: as, xs, h, n => by
    obtain ⟨y, ys, rfl, hy, hys⟩ := denoteEList_cons_inv_sum' h
    cases n with
    | zero => simpa using h
    | succ n => simpa using denoteEList_drop_sum' hys n

/-- con-ron `beq_of_denoteEList`: on a well-formed store a handle-list compare is the decoded
lists' (the store is hash-consed). -/
theorem beq_denoteEList_sum' {st : Store} (hwf : st.WF) :
    ∀ {l₁ l₂ : List Handle} {L₁ L₂ : List Expr}, denoteEList st l₁ = some L₁ →
      denoteEList st l₂ = some L₂ → (l₁ == l₂) = (L₁ == L₂)
  | [], [], L₁, L₂, h1, h2 => by
    simp only [denoteEList, Option.some.injEq] at h1 h2; subst h1; subst h2; rfl
  | [], b :: bs, L₁, L₂, h1, h2 => by
    simp only [denoteEList, Option.some.injEq] at h1; subst h1
    obtain ⟨y, ys, rfl, -, -⟩ := denoteEList_cons_inv_sum' h2
    simp
  | a :: as, [], L₁, L₂, h1, h2 => by
    simp only [denoteEList, Option.some.injEq] at h2; subst h2
    obtain ⟨y, ys, rfl, -, -⟩ := denoteEList_cons_inv_sum' h1
    simp
  | a :: as, b :: bs, L₁, L₂, h1, h2 => by
    obtain ⟨x, xs, rfl, hx, hxs⟩ := denoteEList_cons_inv_sum' h1
    obtain ⟨y, ys, rfl, hy, hys⟩ := denoteEList_cons_inv_sum' h2
    rw [List.cons_beq_cons, List.cons_beq_cons, ← beq_decodeE hwf hx hy,
      beq_denoteEList_sum' hwf hxs hys]

theorem denoteEList_append_sum' {st : Store} :
    ∀ {as bs : List Handle} {xs ys : List Expr}, denoteEList st as = some xs →
      denoteEList st bs = some ys → denoteEList st (as ++ bs) = some (xs ++ ys)
  | [], bs, xs, ys, ha, hb => by
    simp only [denoteEList, Option.some.injEq] at ha
    subst ha; simpa using hb
  | a :: as, bs, xs, ys, ha, hb => by
    obtain ⟨y, zs, rfl, hy, hzs⟩ := denoteEList_cons_inv_sum' ha
    simp [denoteEList, hy, denoteEList_append_sum' hzs hb]

theorem mapM_option_getElem?_bind_sum' {α β : Type} {f : α → Option β} :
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
        | zero => simp [hx]
        | succ j => simpa using ih hxs j

theorem argsDec_of_denoteEList_sum' {st : Store} {hs : List Handle} {xs : List Expr}
    (h : denoteEList st hs = some xs) : ArgsDec st hs.toArray xs.toArray := by
  have hl := denoteEList_length_sum' h
  rw [denoteEList_eq_mapM] at h
  refine ⟨by simp [hl], fun i h1 h2 => ?_⟩
  have e := mapM_option_getElem?_bind_sum' h i
  simp only [List.size_toArray] at h1 h2
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at e
  simp only [Option.bind_some] at e
  simp only [List.getElem_toArray]
  exact e.symm

theorem mapM_option_reverse_sum' {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → xs.reverse.mapM f = some ys.reverse := by
  intro xs
  induction xs with
  | nil => intro ys h; simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
           subst h; rfl
  | cons x xs ih =>
    intro ys h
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
        simp only [List.reverse_cons, List.mapM_append, ih hxs, List.mapM_cons, List.mapM_nil, hx,
          Option.bind_eq_bind, Option.pure_def, Option.bind_some]

theorem instLVec_iff_sum' {st : Store} {acc : Array Handle} {ws : List Expr} :
    ExprOps.InstLVec st acc ws ↔ denoteEList st acc.toList = some ws.reverse := by
  rw [denoteEList_eq_mapM]; rfl

theorem argsDec_of_instLVec_sum' {st : Store} {acc : Array Handle} {ws : List Expr}
    (h : ExprOps.InstLVec st acc ws) : ArgsDec st acc.reverse ws.toArray := by
  have h' : denoteEList st acc.toList = some ws.reverse := instLVec_iff_sum'.mp h
  rw [denoteEList_eq_mapM] at h'
  have hr := mapM_option_reverse_sum' h'
  rw [List.reverse_reverse, ← denoteEList_eq_mapM] at hr
  have ha := argsDec_of_denoteEList_sum' hr
  rw [← Array.toList_reverse, Array.toArray_toList] at ha
  exact ha

theorem PStep.of_grows_sum' {s : σ} {st' : Store} (hok : StateOK s) (hwf' : st'.WF)
    (hg : Link.Kept.Grows (IndCtx.store s) st') : PStep s (IndCtx.setStore s st') := by
  have e := (hI (σ := σ)).store_set s st'
  refine ⟨⟨?_, ?_⟩, ?_, fun P env V hk => (hI (σ := σ)).grow hk hg hwf'⟩
  · rw [e]; exact hwf'
  · rw [e]; exact hg.ext.ctx.trans hok.ctx
  · rw [e]; exact hg.ext

theorem runStoreW_run_sum' {α : Type} {f : Store → Option (α × Store)} {s s' : σ} {a : α}
    (hrun : (runStoreW f : AM σ α) s = .ok (a, s')) :
    ∃ st', f (IndCtx.store s) = some (a, st') ∧ s' = IndCtx.setStore s st' := by
  unfold runStoreW at hrun
  rw [getStore_bind_sum'] at hrun
  revert hrun
  cases hf : f (IndCtx.store s) with
  | none => intro hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨a', st'⟩ := p
    intro hrun
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok hrun
    have e3 := AM.modify_ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨st', rfl, e3⟩

/-- con-ron `ExprOps.instantiateListFast_run`, on our model (M3a's `instListW_spec'`): the
push-order vector `acc` is `InstLVec` of con-leche's list `ws`. -/
theorem instantiateListFastSh_run_sum' {fuel : Nat} {s s' : σ} {e r : Handle} {E : Expr}
    {acc : Array Handle} {ws : List Expr} {d : Nat}
    (hok : StateOK s) (hacc : ExprOps.InstLVec (IndCtx.store s) acc ws)
    (he : Store.decodeE (IndCtx.store s) e = some E)
    (hrun : instantiateListFastSh fuel e acc d s = .ok (r, s')) :
    PStep s s' ∧ Store.decodeE (IndCtx.store s') r = some (Expr.instantiateListC E ws d) := by
  unfold instantiateListFastSh at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run_sum' hrun
  obtain ⟨hwf', hg, hr⟩ := instListW_spec' hok.wf he (argsDec_of_instLVec_sum' hacc) hf
  refine ⟨PStep.of_grows_sum' hok hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]
  simpa only [List.toList_toArray] using hr

/-- con-ron `internFVarE_run` (at `internE (.fvar k ty)`). -/
theorem internE_fvar_run_sum' {s s' : σ} {k : Nat} {ty : Handle} {tyP : Expr} {h : Handle}
    (hok : StateOK s) (hty : Store.decodeE (IndCtx.store s) ty = some tyP)
    (hrun : (Ind.internFVarE k ty : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeE (IndCtx.store s') h = some (.fvar k tyP) := by
  obtain ⟨p, hi⟩ := intern_run_sum' (v := .e (.fvar k ty)) hok
    (by simp only [Store.KidsOK, hty, Option.isSome_some]) (internFVarE_inv hrun).2
  exact ⟨p, (mkFVar_spec hok.ctx hok.wf hty ((mkFVar_eq (internFVarE_inv hrun).1).trans hi)).2.2⟩

/-- con-ron `denoteOpen_some`. -/
theorem denoteOpen_some_sum' {st : Store} {fvs : List Handle} {e : Handle}
    {xs : List Expr} {x : Expr} (h1 : denoteEList st fvs = some xs)
    (h2 : Store.decodeE st e = some x) : denoteOpen st (some (fvs, e)) = some (some (xs, x)) := by
  simp [denoteOpen, h1, h2]

/-- con-ron `denoteOpen_some_inv`. -/
theorem denoteOpen_some_inv_sum' {st : Store} {fvs : List Handle} {e : Handle}
    {o : Option (List Expr × Expr)} (h : denoteOpen st (some (fvs, e)) = some o) :
    ∃ xs x, o = some (xs, x) ∧ denoteEList st fvs = some xs ∧
      Store.decodeE st e = some x := by
  simp only [denoteOpen, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨xs, h1, x, h2, rfl⟩ := h
  exact ⟨xs, x, rfl, h1, h2⟩

/-- con-ron `denoteRaw_some_inv`. -/
theorem denoteRaw_some_inv_sum' {st : Store} {fvs : List Handle} {acc : Array Handle} {e : Handle}
    {o : Option (List Expr × List Expr × Expr)}
    (h : denoteRaw st (some (fvs, acc, e)) = some o) :
    ∃ xs ws x, o = some (xs, ws, x) ∧ denoteEList st fvs = some xs ∧
      ExprOps.InstLVec st acc ws ∧ Store.decodeE st e = some x := by
  simp only [denoteRaw, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨xs, h1, ws, h2, x, h3, rfl⟩ := h
  exact ⟨xs, ws.reverse, x, rfl, h1, instLVec_iff_sum'.mpr (by simp [h2]), h3⟩

/-- con-ron `openPisRawGo_run`, on our model. -/
theorem openPisRawGoSh_run_sum' : ∀ (n : Nat) {acc : Array Handle} {ws : List Expr}
    {i : Nat} {h : Handle} {hP : Expr} {s₀ s' : σ}
    {r : Option (List Handle × Array Handle × Handle)},
    StateOK s₀ → ExprOps.InstLVec (IndCtx.store s₀) acc ws →
    Store.decodeE (IndCtx.store s₀) h = some hP →
    Ind.openPisRawGoSh acc n h i s₀ = .ok (r, s') →
    PStep s₀ s' ∧ denoteRaw (IndCtx.store s') r = some (ConLeche.openPisRawGoC ws n hP i) := by
  intro n
  induction n with
  | zero =>
    intro acc ws i h hP s₀ s' r hok hacc hh hrun
    simp only [Ind.openPisRawGoSh] at hrun
    have hacc' : denoteEList (IndCtx.store s₀) acc.toList = some ws.reverse :=
      instLVec_iff_sum'.mp hacc
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨PStep.refl hok, ?_⟩
    simp [denoteRaw, denoteEList, hacc', hh, ConLeche.openPisRawGoC]
  | succ n ih =>
    intro acc ws i h hP s₀ s' r hok hacc hh hrun
    simp only [Ind.openPisRawGoSh] at hrun
    obtain ⟨t, s₁, h0, h1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_sum' h0
    rcases AM.ite_ok h1 with ⟨htg, h1⟩ | ⟨htg, h1⟩
    · obtain ⟨dom, body, rfl⟩ := tagN_forallE_sum' (by simpa using htg)
      obtain ⟨w, s₂, h2, h3⟩ := AM.bind_ok h1
      obtain ⟨rfl, hw⟩ := view_run_sum' h2
      rw [hv] at hw
      cases hw
      obtain ⟨domP, bodyP, rfl, hd, hb⟩ := decE_forallE_sum' hok.wf hv hh
      dsimp only at h3
      obtain ⟨dd, s₃, h4, h5⟩ := AM.bind_ok h3
      obtain ⟨p4, hdd⟩ := instantiateListFastSh_run_sum' hok hacc hd h4
      obtain ⟨fv, s₄, h6, h7⟩ := AM.bind_ok h5
      obtain ⟨p6, hfv⟩ := internE_fvar_run_sum' p4.ok hdd h6
      have hacc2 : ExprOps.InstLVec (IndCtx.store s₄) (acc.push fv)
          (.fvar i (Expr.instantiateListC domP ws 0) :: ws) := by
        rw [instLVec_iff_sum', Array.toList_push, List.reverse_cons]
        exact denoteEList_append_sum'
          (denoteEList_ext_sum' (p4.ext.trans p6.ext) _ _ (instLVec_iff_sum'.mp hacc))
          (by simp [denoteEList, hfv])
      obtain ⟨o, s₅, h8, h9⟩ := AM.bind_ok h7
      obtain ⟨p8, ho⟩ := ih p6.ok hacc2 (decodeE_ext (p4.ext.trans p6.ext) hb) h8
      have p48 := p4.trans (p6.trans p8)
      simp only [ConLeche.openPisRawGoC]
      cases o with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h9
        refine ⟨p48, ?_⟩
        have hn : ConLeche.openPisRawGoC (.fvar i (Expr.instantiateListC domP ws 0) :: ws) n
            bodyP (i + 1) = none := (Option.some.inj ho).symm
        simp [denoteRaw, hn]
      | some q =>
        obtain ⟨fvs, acc', e⟩ := q
        obtain ⟨xs, ws', x, hx, k1, k2, k3⟩ := denoteRaw_some_inv_sum' ho
        have k2' : denoteEList (IndCtx.store s₅) acc'.toList = some ws'.reverse :=
          instLVec_iff_sum'.mp k2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h9
        refine ⟨p48, ?_⟩
        rw [hx]
        simp [denoteRaw, denoteEList, decodeE_ext p8.ext hfv, k1, k2', k3]
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok h1
      refine ⟨PStep.refl hok, ?_⟩
      cases hP with
      | forallE a b =>
        obtain ⟨ty, b', hv', -⟩ := decodeE_forallE_inv hh
        rw [hv] at hv'; cases hv'; simp [tagN_sum'] at htg
      | _ => rfl

/-- con-ron `openPisAtFvarsF_run`, on our model: the one-pass opener answers con-leche's
binder-at-a-time `openPisAtFvars` (con-leche's `openPisAtFvarsC_eq`). -/
theorem openPisAtFvarsF_run_sum' {n i : Nat} {h : Handle} {hP : Expr} {s₀ s' : σ}
    {r : Option (List Handle × Handle)} (hok : StateOK s₀)
    (hh : Store.decodeE (IndCtx.store s₀) h = some hP)
    (hrun : Ind.openPisAtFvarsF n h i s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ denoteOpen (IndCtx.store s') r = some (ConLeche.openPisAtFvars n hP i) := by
  rw [← ConLeche.Cached.openPisAtFvarsC_eq]
  simp only [Ind.openPisAtFvarsF] at hrun
  obtain ⟨o, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, ho⟩ := openPisRawGoSh_run_sum' n hok
    (show ExprOps.InstLVec (IndCtx.store s₀) #[] [] from rfl) hh k1
  simp only [ConLeche.openPisAtFvarsC, ConLeche.openPisAtFvarsGoC]
  cases o with
  | some q =>
    obtain ⟨fvs, acc, e⟩ := q
    obtain ⟨xs, ws, x, hx, h1, h2, h3⟩ := denoteRaw_some_inv_sum' ho
    rw [hx]
    dsimp only at z1
    obtain ⟨b, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hb⟩ := instantiateListFastSh_run_sum' p1.ok h2 h3 k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1.trans p2, ?_⟩
    exact denoteOpen_some_sum' (denoteEList_ext_sum' p2.ext _ _ h1) hb
  | none =>
    have hn : ConLeche.openPisRawGoC [] n hP i = none := (Option.some.inj ho).symm
    rw [hn]
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    exact ⟨p1, rfl⟩

section Core

variable {env : Env} {fe : EnvV}

theorem infer_crun_sum' {μ : CheckMode} {fuel : Nat} (henv : EnvWF env)
    {s s' : σ} {d : Nat} {e r : Handle} {eP : Expr}
    (hok : CheckOK Pf env fe s) (he : (IndCtx.store s).decodeE e = some eP)
    (hw : Expr.WScoped d eP)
    (hrun : (inferTypeCore μ fe fuel d e : AM σ Handle) s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ ∃ w, (IndCtx.store s').decodeE r = some w ∧ Expr.WScoped d w ∧
      (pureOps .verified).inferType env d eP = .ok w := by
  obtain ⟨hk', hx, v, hv, hwv, hF⟩ := (hI (σ := σ)).infer henv hok.kok he hw hrun
  exact ⟨⟨⟨⟨(hI (σ := σ)).wf hk', (hI (σ := σ)).ctx hk'⟩, hk', hok.ext⟩, hx⟩, v, hv, hwv, hF⟩

theorem ensureSort_crun_sum' {μ : CheckMode} {fuel : Nat} (henv : EnvWF env)
    {s s' : σ} {d : Nat} {e r : Handle} {eP : Expr}
    (hok : CheckOK Pf env fe s) (he : (IndCtx.store s).decodeE e = some eP)
    (hw : Expr.WScoped d eP)
    (hrun : (ensureSortCore μ fe fuel d e : AM σ Handle) s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ ∃ u, (IndCtx.store s').decodeL r = some u ∧
      (pureOps .verified).ensureSort env d eP = .ok u := by
  obtain ⟨hk', hx, v, hv, hF⟩ := (hI (σ := σ)).ensureSort henv hok.kok he hw hrun
  exact ⟨⟨⟨⟨(hI (σ := σ)).wf hk', (hI (σ := σ)).ctx hk'⟩, hk', hok.ext⟩, hx⟩, v, hv, hF⟩

theorem lvlEq_crun_sum' {s s' : σ} {u v : Handle} {uP vP : Level} {r : Option Bool}
    (hok : CheckOK Pf env fe s) (hu : (IndCtx.store s).decodeL u = some uP)
    (hv : (IndCtx.store s).decodeL v = some vP)
    (hrun : (lvlEq? u v : AM σ (Option Bool)) s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ r = some (Level.isEquiv uP vP) := by
  obtain ⟨hk', hx, hr⟩ := (hI (σ := σ)).isEquivL hok.kok hu hv hrun
  exact ⟨⟨⟨⟨(hI (σ := σ)).wf hk', (hI (σ := σ)).ctx hk'⟩, hk', hok.ext⟩, hx⟩, hr⟩

theorem checkConstantVal_crun_sum' {μ : CheckMode} {s s' : σ} {cv : CValH} {c : ConstantVal}
    {aO aR aS : Bool} (henv : EnvWF env)
    (hok : CheckOK Pf env fe s) (hc : (IndCtx.store s).decCV cv = some c)
    (hrun : (Ind.checkConstantVal μ fe cv aO aR aS : AM σ Unit) s = .ok ((), s')) :
    CoreStep Pf env fe s s' ∧
      ConLeche.checkConstantVal (pureOps .verified) env c aO aR aS = .ok () ∧ resolves env c.type = true := by
  obtain ⟨hk', hx, hr⟩ := (hI (σ := σ)).ccv henv hok.kok hc hrun
  exact ⟨⟨⟨⟨(hI (σ := σ)).wf hk', (hI (σ := σ)).ctx hk'⟩, hk', hok.ext⟩, hx⟩, hr⟩

end Core

end Helpers

/-! ## Opened telescopes' variable types -/

theorem openers_typeD_WScoped {n off : Nat} {e : ConLeche.Expr} {fvs : List ConLeche.Expr}
    {body : ConLeche.Expr}
    (h : ConLeche.openPisAtFvars n e off = some (fvs, body)) (he : ConLeche.Expr.WScoped off e) :
    ∀ (i : Nat) (x : ConLeche.Expr), fvs[i]? = some x → ConLeche.Expr.WScoped (off + i) x.fvarTypeD := 
  ConLeche.openPisAtFvars_typeWScoped n h he

/-! ## The former's telescope -/

theorem checkSumTele_spec (n : Nat) (cvTa₀ : CValH) (cvTa₀P : ConstantVal) :
    PSpec σ (fun st => Store.decCV st cvTa₀ = some cvTa₀P)
      (Ind.checkSumTele n cvTa₀)
      (fun st r => ∃ sP, (ConLeche.checkSumTele n cvTa₀P : CheckM _) = .ok (cvTa₀P, sP) ∧
        Store.decCV st r.1 = some cvTa₀P ∧ Store.decodeL st r.2 = some sP) := by
  intro s₀ s' r hok hcv0 hrun
  simp only [Ind.checkSumTele] at hrun
  obtain ⟨sq, s₁, k1, z1⟩ := AM.bind_ok hrun
  cases sq with
  | none => exact absurd z1 (fun h => AM.fail_ok h)
  | some q =>
  obtain ⟨bs, body⟩ := q
  obtain ⟨rfl, xs, x, hxs, -, hbody⟩ := stripPis_some_sum' hok (denoteCV_type_sum' hcv0) k1
  dsimp only at z1
  obtain ⟨t, s₂, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_sum' k2
  rcases AM.ite_ok z2 with ⟨htg, z3⟩ | ⟨_, z3⟩
  · obtain ⟨u0, rfl⟩ := tagN_sort_sum' (by simpa using htg)
    obtain ⟨o, s₃, k3, z4⟩ := AM.bind_ok z3
    obtain ⟨rfl, ho⟩ := viewSort_run_sum' k3
    cases o with
    | none => exact absurd z4 (fun h => failDanglingE_ok_sum' h)
    | some u =>
      have hv' := ho u rfl
      rw [hv] at hv'; cases hv'
      obtain ⟨uP, rfl, hu⟩ := decE_sort_sum' hok.wf hv hbody
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z4
      refine ⟨PStep.refl hok, uP, ?_, hcv0, hu⟩
      simp only [ConLeche.checkSumTele, hxs, pure, Except.pure]
  · exact absurd z3 (fun h => AM.fail_ok h)

/-! ## The fields' universe bound -/

theorem denoteEList_contains {st : Store} (hwf : Store.WF st) :
    ∀ {xs : List Handle} {xsP : List Expr}, denoteEList st xs = some xsP →
      ∀ {h : Handle} {hP : Expr}, Store.decodeE st h = some hP →
        xs.contains h = xsP.contains hP := by
  intro xs
  induction xs with
  | nil =>
    intro xsP hxs h hP _
    simp only [denoteEList, Option.some.injEq] at hxs
    subst hxs; rfl
  | cons x xs ih =>
    intro xsP hxs h hP hh
    simp only [denoteEList] at hxs
    cases hx : Store.decodeE st x with
    | none => rw [hx] at hxs; simp at hxs
    | some y =>
      cases hr : denoteEList st xs with
      | none => rw [hx, hr] at hxs; simp at hxs
      | some ys =>
        rw [hx, hr] at hxs
        obtain rfl := (Option.some.inj hxs).symm
        rw [List.contains_cons, List.contains_cons, ih hr hh, beq_decodeE hwf hh hx]

theorem checkStructFieldSortsI_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env) (isProp large : Bool)
    (s : Handle) (sP : Level) (nP : Nat) (fvs idxArgs : List Handle)
    (fvsP idxArgsP : List Expr) (j : Nat)
    (hws : ∀ i, i < j → ∀ a, fvsP[i]? = some a → Expr.WScoped (nP + i) a.fvarTypeD) :
    CSpec σ Pf env fe
      (fun st => Store.decodeL st s = some sP ∧
        denoteEList st fvs = some fvsP ∧
        denoteEList st idxArgs = some idxArgsP)
      (Ind.checkStructFieldSortsI .verified fe isProp large s nP fvs idxArgs j)
      (fun _ _ =>
        ConLeche.checkStructFieldSortsI (ConLeche.pureOps .verified) env isProp
          large sP nP fvsP idxArgsP j = .ok ()) := by
  induction j with
  | zero =>
    intro s₀ s' r hok _ hrun
    simp only [Ind.checkStructFieldSortsI] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, rfl⟩
  | succ j ih =>
    intro s₀ s' r hok hpre hrun
    obtain ⟨hs, hfvs, hidx⟩ := hpre
    simp only [Ind.checkStructFieldSortsI] at hrun
    obtain ⟨fv, s1, k1, z1⟩ := AM.bind_ok hrun
    cases hfv : fvs[j]? with
    | none =>
      rw [hfv] at k1; simp only [Ind.unwrapOr] at k1; exact absurd k1 (fun h => AM.fail_ok h)
    | some fv' =>
    rw [hfv] at k1; simp only [Ind.unwrapOr] at k1
    obtain ⟨rfl, e1⟩ := AM.pure_ok k1
    rw [e1] at z1
    obtain ⟨aP, haP, hda⟩ := denoteEList_getElem?_sum' hfvs hfv
    obtain ⟨t, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨e2, ht⟩ := fvarTypeD_run_sum' hok.state hda k2
    rw [e2] at z2
    have hwsa := hws j (Nat.lt_succ_self j) aP haP
    obtain ⟨ty, s3, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨c3, tyP, htyP, hwsty, hF1⟩ := infer_crun_sum' henv hok ht hwsa k3
    obtain ⟨u, s4, k4, z4⟩ := AM.bind_ok z3
    obtain ⟨c4', uP, huP, hF2⟩ := ensureSort_crun_sum' henv c3.ok htyP hwsty k4
    have c4 := c3.trans c4'
    have tail : ∀ (s5 : σ), CoreStep Pf env fe s4 s5 →
        Ind.checkStructFieldSortsI .verified fe isProp large s nP fvs idxArgs j s5
          = .ok (r, s') →
        CoreStep Pf env fe s₀ s' ∧
          ConLeche.checkStructFieldSortsI (ConLeche.pureOps .verified) env isProp
            large sP nP fvsP idxArgsP j = .ok () := by
      intro s5 c5 z5
      have c05 := c4.trans c5
      obtain ⟨c6, hF3⟩ := ih (fun i hi => hws i (Nat.lt_succ_of_lt hi))
        s5 s' r c05.ok ⟨denoteL_ext_sum' hs c05.ext, denoteEList_ext_sum' c05.ext _ _ hfvs,
          denoteEList_ext_sum' c05.ext _ _ hidx⟩ z5
      exact ⟨c05.trans c6, hF3⟩
    cases isProp with
    | false =>
      simp only [Bool.not_false, ite_true] at z4
      obtain ⟨lb, s5, k5, z5⟩ := AM.bind_ok z4
      obtain ⟨c5', hlb⟩ := lvlLeq?_crun_nt c4.ok huP (denoteL_ext_sum' hs c4.ext) k5
      rw [hlb] at z5
      obtain ⟨b, s7, k7, z7⟩ := AM.bind_ok z5
      simp only [Ind.liftFueled] at k7
      obtain ⟨hb, e7⟩ := AM.pure_ok k7
      rw [e7, hb] at z7
      cases hleq : Level.leq uP sP with
      | false =>
        rw [hleq] at z7
        simp only [Bool.false_eq_true, ite_false] at z7
        obtain ⟨_, _, k, _⟩ := AM.bind_ok z7
        exact absurd k (fun h => AM.fail_ok h)
      | true =>
      rw [hleq] at z7
      simp only [ite_true] at z7
      obtain ⟨c, e3⟩ := tail _ c5' z7
      refine ⟨c, ?_⟩
      simp only [ConLeche.checkStructFieldSortsI, haP, ConLeche.unwrapOr, hF1, hF2,
        bind, Except.bind, pure, Except.pure]
      simp [hleq, e3, pure, Except.pure]
    | true =>
    cases large with
    | false =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at z4
      obtain ⟨c, e3⟩ := tail _ (CoreStep.refl c4.ok) z4
      refine ⟨c, ?_⟩
      simp only [ConLeche.checkStructFieldSortsI, haP, ConLeche.unwrapOr, hF1, hF2,
        bind, Except.bind, pure, Except.pure]
      simp [e3]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at z4
      obtain ⟨z, s5, k5, z5⟩ := AM.bind_ok z4
      obtain ⟨p5, hz⟩ := zeroLevel_run_sum' c4.ok.state k5
      have c5 := p5.toCore c4.ok
      obtain ⟨vv, s6, k6, z6⟩ := AM.bind_ok z5
      obtain ⟨c6, hvv⟩ := lvlEq_crun_sum' c5.ok (denoteL_ext_sum' huP p5.ext) hz k6
      have x06 := c4.ext.trans (c5.ext.trans c6.ext)
      have hcont : idxArgs.contains fv = idxArgsP.contains aP :=
        denoteEList_contains c6.ok.state.wf (denoteEList_ext_sum' x06 _ _ hidx)
          (denote_ext_sum' hda x06)
      rw [hvv, hcont] at z6
      split at z6
      case isFalse hn =>
        obtain ⟨_, _, k, _⟩ := AM.bind_ok z6; exact absurd k (fun h => AM.fail_ok h)
      case isTrue hy =>
      obtain ⟨c, e3⟩ := tail _ (c5.trans c6) z6
      refine ⟨c, ?_⟩
      simp only [ConLeche.checkStructFieldSortsI, haP, ConLeche.unwrapOr, hF1, hF2,
        bind, Except.bind, pure, Except.pure]
      simp only [Bool.or_eq_true, beq_iff_eq, Option.some.injEq, List.contains_iff_mem] at hy
      simp [e3]
      intro hn
      exact hy.resolve_left (by simp [hn])

/-! ## The constructors' stage -/

theorem fvarTypeDs_run : ∀ (xs : List Handle) (xsP : List Expr) {s₀ s' : σ}
    {r : List Handle}, StateOK s₀ → denoteEList (IndCtx.store s₀) xs = some xsP →
    Ind.fvarTypeDs xs s₀ = .ok (r, s') →
    PStep s₀ s' ∧ denoteEList (IndCtx.store s') r = some (xsP.map Expr.fvarTypeD) 
  | [], xsP, s₀, s', r, hok, hx, hrun => by
    simp only [denoteEList, Option.some.injEq] at hx
    subst hx
    simp only [Ind.fvarTypeDs] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | x :: xs, xsP, s₀, s', r, hok, hx, hrun => by
    simp only [denoteEList] at hx
    cases hx1 : Store.decodeE (IndCtx.store s₀) x with
    | none => rw [hx1] at hx; simp at hx
    | some xP =>
    cases hxs : denoteEList (IndCtx.store s₀) xs with
    | none => rw [hx1, hxs] at hx; simp at hx
    | some rest =>
    rw [hx1, hxs] at hx
    obtain rfl := (Option.some.inj hx).symm
    simp only [Ind.fvarTypeDs] at hrun
    obtain ⟨t, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, ht⟩ := fvarTypeD_run_sum' hok hx1 k1
    obtain ⟨ts, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hts⟩ := fvarTypeDs_run xs rest hok hxs k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p2, ?_⟩
    simp only [denoteEList, denote_ext_sum' ht p2.ext, hts, List.map_cons]

theorem fieldDomsResolve_spec {env₀ : Env} {fe₀ : EnvV} :
    ∀ (xs : List Handle) (xsP : List Expr) {s₀ s' : σ} {b : Bool},
    ReadOK Pf env₀ fe₀ s₀ → denoteEList (IndCtx.store s₀) xs = some xsP →
    Ind.fieldDomsResolve fe₀ xs s₀ = .ok (b, s') →
    PStep s₀ s' ∧ b = xsP.all fun x => resolves env₀ x.fvarTypeD := by
  intro xs xsP s₀ s' b hok hx hrun
  exact fieldDomsResolve_runR_sum' xs xsP hok.toR_sum' hx hrun

theorem idxArgsResolve_spec {env₀ : Env} {fe₀ : EnvV} :
    ∀ (es : List Handle) (esP : List Expr) {s₀ s' : σ} {b : Bool},
    ReadOK Pf env₀ fe₀ s₀ → denoteEList (IndCtx.store s₀) es = some esP →
    Ind.idxArgsResolve fe₀ es s₀ = .ok (b, s') →
    PStep s₀ s' ∧ b = esP.all fun e => resolves env₀ e := by
  intro es esP s₀ s' b hok hx hrun
  exact idxArgsResolve_runR_sum' es esP hok.toR_sum' hx hrun

theorem checkSumCtor_spec_b {env : Env} (fe₀ fe : EnvV)
    (henv : EnvWF env) (T : Handle) (TP : ConLeche.Name)
    (lps : List Handle) (lpsP : List ConLeche.Name) (nP nIdx : Nat)
    (resSort : Handle) (resSortP : Level) (isProp large : Bool)
    (cvC : CValH) (cvCP : ConstantVal) (nF : Nat)
    (cvTa : CValH) (cvTaP : ConstantVal) (env₀ : Env)
    (hws : Expr.WScoped 0 cvTaP.type) (hbase : fe₀.base = fe.base) :
    CSpec σ Pf env fe
      (fun st => Store.decodeN st T = some TP ∧
        denoteNList st lps = some lpsP ∧
        Store.decodeL st resSort = some resSortP ∧
        Store.decCV st cvC = some cvCP ∧
        Store.decCV st cvTa = some cvTaP ∧
        IFEnvOKS env₀ fe₀ st)
      (Ind.checkSumCtor .verified fe₀ fe T lps nP nIdx resSort isProp large cvC nF cvTa)
      (fun _ _ =>
        ConLeche.checkSumCtor (ConLeche.pureOps .verified) env₀ env TP lpsP nP
          nIdx resSortP isProp large cvCP nF cvTaP = .ok () ∧ resolves env cvCP.type = true) := by
  intro s₀ s' r hck hpre hrun
  obtain ⟨hT, hlps, hrs, hcvC, hcvTa, hok₀⟩ := hpre
  have hR₀ : RInv_sum' Pf env₀ fe₀ s₀ := ⟨hck.state, hok₀, ⟨env, fe, hck.kok, hbase.symm⟩⟩
  have hnever : ∀ {α β : Type} {e : Ind.CheckError} {g : α → AM σ β},
      AM.Never ((Ind.fail e : AM σ α) >>= g) := fun {_ _ _ _} => AM.Never.fail_any
  simp only [Ind.checkSumCtor] at hrun
  obtain ⟨u1, s₂, k1, z2⟩ := AM.bind_ok hrun
  cases u1
  obtain ⟨c12, hF₁, hres₁⟩ := checkConstantVal_crun_sum' henv hck hcvC k1
  have hcA : Store.decCV (IndCtx.store s₂) cvC = some cvCP := denoteCV_ext_sum' hcvC c12.ext
  have x1 := c12.ext
  have hwsA : Expr.WScoped 0 cvCP.type :=
    Expr.WScoped.of_not_hasFvar (ConLeche.checkConstantVal_typeWF hF₁).1
  obtain ⟨o3, s₃, k3, z3⟩ := AM.bind_ok z2
  obtain ⟨q3, s₄, k4, z4⟩ := AM.bind_ok z3
  cases o3 with
  | none => simp only [Ind.unwrapOr] at k4; exact absurd k4 (fun h => AM.fail_ok h)
  | some o3' =>
  simp only [Ind.unwrapOr] at k4
  obtain ⟨hq3, hs4⟩ := AM.pure_ok k4
  subst q3
  obtain ⟨cbs, cbody⟩ := o3'
  obtain ⟨hs3, cxs, cbodyP, hsp, -, hcb⟩ := stripPis_some_sum' c12.ok.state (denoteCV_type_sum' hcA) k3
  rw [hs4, hs3] at z4
  dsimp only at z4
  obtain ⟨b5, s₅, k5, z5⟩ := AM.bind_ok z4
  obtain ⟨p5, hb5⟩ := structCtorResidOk_spec T TP lps lpsP nP nF nIdx cbody cbodyP _ _ b5
    c12.ok.state ⟨denoteN_ext_sum' hT x1, denoteNListE_ext_sum' x1 _ _ hlps, hcb⟩ k5
  obtain ⟨hr5, z6⟩ := AM.dunless_ok hnever z5
  rw [hb5] at hr5
  have c5 := c12.trans (p5.toCore c12.ok)
  obtain ⟨o6, s₆, k6, z7⟩ := AM.bind_ok z6
  obtain ⟨p6, ho6⟩ := openPisAtFvarsF_run_sum' c5.ok.state
    (denote_ext_sum' (denoteCV_type_sum' hcA) p5.ext) k6
  obtain ⟨cq, s₇, k7, z8⟩ := AM.bind_ok z7
  cases o6 with
  | none => simp only [Ind.unwrapOr] at k7; exact absurd k7 (fun h => AM.fail_ok h)
  | some o6' =>
  simp only [Ind.unwrapOr] at k7
  obtain ⟨hq6, hs7⟩ := AM.pure_ok k7
  subst cq
  rw [hs7] at z8
  obtain ⟨cfvsP, crestP, hcq, hcfvs, hcrest⟩ := denoteOpen_some_inv_sum' ho6
  have c6 := c5.trans (p6.toCore c5.ok)
  obtain ⟨o8, s₈, k8, z9⟩ := AM.bind_ok z8
  obtain ⟨p8, ho8⟩ := openPisAtFvarsF_run_sum' c6.ok.state
    (denote_ext_sum' (denoteCV_type_sum' hcvTa) (x1.trans (p5.ext.trans p6.ext))) k8
  obtain ⟨tq, s₉, k9, z10⟩ := AM.bind_ok z9
  cases o8 with
  | none => simp only [Ind.unwrapOr] at k9; exact absurd k9 (fun h => AM.fail_ok h)
  | some o8' =>
  simp only [Ind.unwrapOr] at k9
  obtain ⟨hq8, hs9⟩ := AM.pure_ok k9
  subst tq
  rw [hs9] at z10
  obtain ⟨tfvsP, trestP, htq, htfvs, htrest⟩ := denoteOpen_some_inv_sum' ho8
  have c8 := c6.trans (p8.toCore c6.ok)
  obtain ⟨doms, s₁₀, k10, z11⟩ := AM.bind_ok z10
  obtain ⟨p10, hdoms⟩ := fvarTypeDs_run o8'.1 tfvsP c8.ok.state htfvs k10
  have c10 := c8.trans (p10.toCore c8.ok)
  obtain ⟨u11, s₁₁, k11, z12⟩ := AM.bind_ok z11
  have x6_10 : Store.Ext (IndCtx.store s₆) (IndCtx.store s₁₀) := p8.ext.trans p10.ext
  obtain ⟨c11, hF₃⟩ := checkStructDomsAt_spec fe henv 0 o6'.1 doms cfvsP
    (tfvsP.map Expr.fvarTypeD) nP (by
      intro i _ a b ha hb
      refine ⟨openers_typeD_WScoped hcq hwsA i a ha, ?_⟩
      rw [List.getElem?_map] at hb
      cases hti : tfvsP[i]? with
      | none => rw [hti] at hb; exact nomatch hb
      | some t =>
        rw [hti] at hb
        obtain rfl := (Option.some.inj hb).symm
        exact openers_typeD_WScoped htq hws i t hti) _ _ u11 c10.ok
    ⟨denoteEList_ext_sum' x6_10 _ _ hcfvs, hdoms⟩ k11
  have c11' := c10.trans c11
  obtain ⟨o12, s₁₂, k12, z13⟩ := AM.bind_ok z12
  obtain ⟨p12, ho12⟩ := openPisAtFvarsF_run_sum' c11'.ok.state
    (denote_ext_sum' hcrest ((p8.ext.trans p10.ext).trans c11.ext)) k12
  obtain ⟨xq, s₁₃, k13, z14⟩ := AM.bind_ok z13
  cases o12 with
  | none => simp only [Ind.unwrapOr] at k13; exact absurd k13 (fun h => AM.fail_ok h)
  | some o12' =>
  simp only [Ind.unwrapOr] at k13
  obtain ⟨hq12, hs13⟩ := AM.pure_ok k13
  subst xq
  rw [hs13] at z14
  obtain ⟨xfvsP, xrestP, hxq, hxfvs, hxrest⟩ := denoteOpen_some_inv_sum' ho12
  have c12' := c11'.trans (p12.toCore c11'.ok)
  obtain ⟨us, s₁₄, k14, z15⟩ := AM.bind_ok z14
  have x0_12 := c12'.ext
  obtain ⟨p14, hus⟩ := paramLevels_spec lps lpsP _ _ us c12'.ok.state
    (denoteNListE_ext_sum' x0_12 _ _ hlps) k14
  obtain ⟨hd, s₁₅, k15, z16⟩ := AM.bind_ok z15
  obtain ⟨p15, hhd⟩ := internConstE_run_sum' p14.ok
    (denoteN_ext_sum' hT (x0_12.trans p14.ext)) hus k15
  have c15 := c12'.trans ((p14.trans p15).toCore c12'.ok)
  have x12_15 : Store.Ext (IndCtx.store s₁₂) (IndCtx.store s₁₅) := p14.ext.trans p15.ext
  obtain ⟨xfn, s₁₆, k16, z17⟩ := AM.bind_ok z16
  obtain ⟨hs16, hxfn⟩ := getAppFn_run_sum' c15.ok.state (denote_ext_sum' hxrest x12_15) k16
  rw [hs16] at z17
  obtain ⟨xargs, s₁₇, k17, z18⟩ := AM.bind_ok z17
  obtain ⟨hs17, hxargs⟩ := getAppArgs_run_sum' c15.ok.state (denote_ext_sum' hxrest x12_15) k17
  rw [hs17] at z18
  have hwf15 := c15.ok.state.wf
  have x7_15 : Store.Ext (IndCtx.store s₆) (IndCtx.store s₁₅) :=
    (p8.ext.trans p10.ext).trans (c11.ext.trans (p12.ext.trans x12_15))
  have hg := AM.dunless_ok hnever z18
  obtain ⟨hg1, z19⟩ := hg
  rw [← beq_decodeE hwf15 hxfn hhd,
    beq_denoteEList_sum' hwf15 (denoteEList_take_sum' hxargs nP)
      (denoteEList_ext_sum' x7_15 _ _ hcfvs),
    show xargs.length = xrestP.getAppArgs.length from denoteEList_length_sum' hxargs] at hg1
  have hR15 : RInv_sum' Pf env₀ fe₀ s₁₅ :=
    hR₀.mono_gen c15.ok.state c15.ext ⟨env, fe, c15.ok.kok, hbase.symm⟩
  obtain ⟨b20, s₂₀, k20, z20⟩ := AM.bind_ok z19
  obtain ⟨p20, hb20⟩ := fieldDomsResolve_runR_sum' o12'.1 xfvsP hR15
    (denoteEList_ext_sum' x12_15 _ _ hxfvs) k20
  obtain ⟨hg2, z21⟩ := AM.dunless_ok hnever z20
  rw [hb20] at hg2
  have hg2 := all_of_imp_sum' (g := fun x => x.fvarTypeD.constsResolve env₀)
    (fun _ => constsResolve_of_resolves) hg2
  obtain ⟨b22, s₂₂, k22, z22⟩ := AM.bind_ok z21
  obtain ⟨p22, hb22⟩ := idxArgsResolve_runR_sum' (xargs.drop nP) (xrestP.getAppArgs.drop nP)
    (hR15.mono p20) (denoteEList_drop_sum' (denoteEList_ext_sum' p20.ext _ _ hxargs) nP) k22
  obtain ⟨hg3, z23⟩ := AM.dunless_ok hnever z22
  rw [hb22] at hg3
  have hg3 := all_of_imp_sum' (g := fun e => e.constsResolve env₀) (fun _ => constsResolve_of_resolves) hg3
  have c22 := c15.trans ((p20.trans p22).toCore c15.ok)
  have x15_22 : Store.Ext (IndCtx.store s₁₅) (IndCtx.store s₂₂) := p20.ext.trans p22.ext
  have hxpos : ∀ i, i < nF → ∀ a, xfvsP[i]? = some a → Expr.WScoped (nP + i) a.fvarTypeD := by
    intro i _ a ha
    have hwsc : Expr.WScoped nP crestP := by
      have := (ConLeche.openPisAtFvars_WScoped _ _ _ hcq hwsA).2
      simpa using this
    exact openers_typeD_WScoped hxq hwsc i a ha
  obtain ⟨c23, hF₄⟩ := checkStructFieldSortsI_spec fe henv isProp large
    resSort resSortP nP o12'.1 (xargs.drop nP) xfvsP (xrestP.getAppArgs.drop nP) nF hxpos
    _ _ r c22.ok
    ⟨denoteL_ext_sum' hrs (c15.ext.trans x15_22),
      denoteEList_ext_sum' (x12_15.trans x15_22) _ _ hxfvs,
      denoteEList_drop_sum' (denoteEList_ext_sum' x15_22 _ _ hxargs) nP⟩ z23
  refine ⟨c22.trans c23, ?_, hres₁⟩
  have g₁ := hF₁
  have g₃ := hF₃
  have g₄ := hF₄
  simp only [ConLeche.checkSumCtor, bind, Except.bind, g₁, hsp, ConLeche.unwrapOr, pure,
    Except.pure, hr5, ite_true, hcq, htq]
  rw [g₃]
  simp only [hxq]
  rw [ite_eq_left hg1, ite_eq_left hg2, ite_eq_left hg3, g₄]

theorem checkSumCtors_spec_b {env : Env} (fe₀ fe : EnvV)
    (henv : EnvWF env) (T : Handle) (TP : ConLeche.Name)
    (lps : List Handle) (lpsP : List ConLeche.Name) (nP nIdx : Nat)
    (resSort : Handle) (resSortP : Level) (isProp large : Bool)
    (cvTa : CValH) (cvTaP : ConstantVal) (env₀ : Env)
    (cs : List (CValH × Nat)) (csP : List (ConstantVal × Nat))
    (hws : Expr.WScoped 0 cvTaP.type) (hbase : fe₀.base = fe.base) :
    CSpec σ Pf env fe
      (fun st => Store.decodeN st T = some TP ∧
        denoteNList st lps = some lpsP ∧
        Store.decodeL st resSort = some resSortP ∧
        Store.decCV st cvTa = some cvTaP ∧
        denoteCtors st cs = some csP ∧
        IFEnvOKS env₀ fe₀ st)
      (Ind.checkSumCtors .verified fe₀ fe T lps nP nIdx resSort isProp large cvTa cs)
      (fun _ _ =>
        ConLeche.checkSumCtors (ConLeche.pureOps .verified) env₀ env TP lpsP nP
          nIdx resSortP isProp large cvTaP csP = .ok () ∧ ∀ c ∈ csP, resolves env c.1.type = true) := by
  induction cs generalizing csP with
  | nil =>
    intro s₀ s' r hck hpre hrun
    obtain ⟨-, -, -, -, hcs, -⟩ := hpre
    simp only [denoteCtors, Option.some.injEq] at hcs
    subst hcs
    simp only [Ind.checkSumCtors] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hck, rfl, (fun _ h => nomatch h)⟩
  | cons c cs ih =>
    intro s₀ s' r hck hpre hrun
    obtain ⟨hT, hlps, hrs, hcvTa, hcs, hok₀⟩ := hpre
    have hR₀ : RInv_sum' Pf env₀ fe₀ s₀ := ⟨hck.state, hok₀, ⟨env, fe, hck.kok, hbase.symm⟩⟩
    obtain ⟨cv, n⟩ := c
    simp only [denoteCtors] at hcs
    cases hcv : Store.decCV (IndCtx.store s₀) cv with
    | none => rw [hcv] at hcs; simp at hcs
    | some cP =>
    cases hrest : denoteCtors (IndCtx.store s₀) cs with
    | none => rw [hcv, hrest] at hcs; simp at hcs
    | some restP =>
    rw [hcv, hrest] at hcs
    obtain rfl := (Option.some.inj hcs).symm
    simp only [Ind.checkSumCtors] at hrun
    obtain ⟨t1, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨c1, hF₁, hr₁⟩ := checkSumCtor_spec_b fe₀ fe henv T TP
      lps lpsP nP nIdx resSort resSortP isProp large cv cP n cvTa cvTaP env₀ hws hbase s₀ s₁ t1
      hck ⟨hT, hlps, hrs, hcv, hcvTa, hok₀⟩ k1
    have x1 := c1.ext
    have hR₁ : RInv_sum' Pf env₀ fe₀ s₁ :=
      hR₀.mono_gen c1.ok.state x1 ⟨env, fe, c1.ok.kok, hbase.symm⟩
    obtain ⟨c2, hF₂, hr₂⟩ := ih restP s₁ s' r c1.ok
      ⟨denoteN_ext_sum' hT x1, denoteNListE_ext_sum' x1 _ _ hlps, denoteL_ext_sum' hrs x1,
        denoteCV_ext_sum' hcvTa x1, denoteCtors_ext_sum' x1 _ _ hrest, hR₁.ienv⟩ z1
    refine ⟨c1.trans c2, ?_, List.forall_mem_cons.mpr ⟨hr₁, hr₂⟩⟩
    simp only [ConLeche.checkSumCtors, bind, Except.bind, hF₁, hF₂]

/-! ## The constructors consed, and the rules -/

theorem EnvOKV.pushOvl_sum' {st : Store} (hwf : st.WF) {V : EnvV} {env : Env}
    (h : EnvOKV st V env) {c : CInfoH} {ci : ConstantInfo} (hc : st.decCI c = some ci) :
    EnvOKV st (V.pushOvl c) ⟨ci :: env.consts, env.tables⟩ where
  decode := by
    have hd := h.decode
    simp only [EnvV.decode, EnvV.pushOvl] at hd ⊢
    cases hb : V.base.decode st with
    | none => rw [hb] at hd; simp at hd
    | some e =>
      cases ho : V.ovl.mapM st.decCI with
      | none => rw [hb, ho] at hd; simp at hd
      | some os =>
        rw [hb, ho] at hd
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hd
        subst hd
        simp [List.mapM_cons, hc, ho]
  find := by
    intro n N hn
    have hb : (c.cv.name == n) = (ci.name == N) :=
      (beq_decodeN hwf (EnvGrow.decCI_name hc) hn).symm
    have hf := h.find n N hn
    simp only [EnvV.findV, EnvV.pushOvl, List.find?_cons, hb] at hf ⊢
    rw [Env.find?_cons]
    cases hcn : ci.name == N with
    | true =>
      have e : ci.name = N := by simpa using hcn
      simp [e, hc]
    | false =>
      have e : ¬ ci.name = N := by simpa using hcn
      rw [ite_eq_right e]
      exact hf
  wk := h.wk

theorem consSumCtors_envOKV_sum' {st : Store} (hwf : st.WF) (nP : Nat) {T : Handle}
    {TP : ConLeche.Name} (hT : st.decodeN T = some TP) :
    ∀ (cs : List (CValH × Nat)) (csP : List (ConstantVal × Nat)) (fe : EnvV) (env : Env),
      denoteCtors st cs = some csP → EnvOKV st fe env →
      EnvOKV st (Ind.consSumCtors nP T cs fe) (ConLeche.consSumCtors nP TP csP env)
  | [], csP, fe, env, hcs, h => by
    simp only [denoteCtors, Option.some.injEq] at hcs
    subst hcs; exact h
  | (cv, n) :: cs, csP, fe, env, hcs, h => by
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
    exact consSumCtors_envOKV_sum' hwf nP hT cs rest _ _ hr
      (EnvOKV.pushOvl_sum' hwf h (c := .ctorInfo cv nP n T) (by simp [Store.decCI, hcv, hT]))

theorem envExt_consSumCtors_sum' {P : Env} (nP : Nat) (TP : ConLeche.Name) :
    ∀ (csP : List (ConstantVal × Nat)) (env : Env), Kept.EnvExtT P env →
      (∀ c ∈ csP, P.find? c.1.name = none) → Kept.EnvExtT P (ConLeche.consSumCtors nP TP csP env)
  | [], _, h, _ => h
  | c :: cs, env, h, hf => by
    simp only [ConLeche.consSumCtors]
    refine envExt_consSumCtors_sum' nP TP cs _ ?_ (fun c' hc' => hf c' (List.mem_cons_of_mem _ hc'))
    have hc : P.find? c.1.name = none := hf c List.mem_cons_self
    have hne : ∀ n, (P.find? n).isSome = true →
        ¬ (ConstantInfo.ctorInfo c.1 nP c.2 TP).name = n := by
      intro n hn he
      have he' : c.1.name = n := he
      rw [← he', hc] at hn
      exact absurd hn (by simp)
    refine ⟨fun n ci hn => ?_, fun T hT => ?_, h.facts⟩
    · rw [Env.find?_cons, ite_eq_right (hne n (by simp [hn]))]
      exact h.find n ci hn
    · have e : Env.findTable? ⟨.ctorInfo c.1 nP c.2 TP :: env.consts, env.tables⟩ T =
          env.findTable? T := by
        unfold Env.findTable?
        rw [Env.find?_cons, ite_eq_right (hne T hT)]
      rw [e]; exact h.table T hT

theorem consSumCtors_spec_x (st : Store) (nP : Nat) {T : Handle} {TP : ConLeche.Name}
    (hT : Store.decodeN st T = some TP)
    (cs : List (CValH × Nat)) (csP : List (ConstantVal × Nat))
    (fe : EnvV) (env : Env) (hwf : Store.WF st) (hcs : denoteCtors st cs = some csP)
    (hfe : EnvRel Pf env fe st) (hfresh : ∀ c ∈ csP, Pf.find? c.1.name = none) :
    InstRel Pf (fun e => e = ConLeche.consSumCtors nP TP csP env) st
      (Ind.consSumCtors nP T cs fe) :=
  ⟨⟨_, ⟨consSumCtors_envOKV_sum' hwf nP hT cs csP fe env hcs hfe.ienv,
      envExt_consSumCtors_sum' nP TP csP env hfe.ext hfresh⟩, rfl⟩⟩

theorem checkSumTele_specF {env : Env} (fe : EnvV)
    (n : Nat) (cvTa₀ : CValH) (cvTa₀P : ConstantVal)
    (hws : Expr.WScoped 0 cvTa₀P.type) :
    CSpecF σ Pf env fe
      (fun st => Store.decCV st cvTa₀ = some cvTa₀P)
      (Ind.checkSumTele n cvTa₀)
      (fun st r v => Store.decCV st r.1 = some v.1 ∧ Store.decodeL st r.2 = some v.2 ∧
        Expr.WScoped 0 v.1.type)
      (ConLeche.checkSumTele n cvTa₀P) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hstep, sP, hF, h1, h2⟩ :=
    checkSumTele_spec n cvTa₀ cvTa₀P s₀ s' r hok.state hpre hrun
  exact ⟨hstep.toCore hok, (cvTa₀P, sP), ⟨h1, h2, hws⟩, hF⟩

theorem checkStructFieldSortsI_specF {env : Env} (fe : EnvV)
    (henv : EnvWF env) (isProp large : Bool)
    (s : Handle) (sP : Level) (nP : Nat) (fvs idxArgs : List Handle)
    (fvsP idxArgsP : List Expr) (j : Nat)
    (hfvs : ∀ (i : Nat) (x : Expr), fvsP[i]? = some x → Expr.WScoped (nP + i) x.fvarTypeD) :
    CSpecF σ Pf env fe
      (fun st => Store.decodeL st s = some sP ∧
        denoteEList st fvs = some fvsP ∧
        denoteEList st idxArgs = some idxArgsP)
      (Ind.checkStructFieldSortsI .verified fe isProp large s nP fvs idxArgs j)
      (fun _ _ _ => True)
      (ConLeche.checkStructFieldSortsI (pureOps .verified) env isProp large sP nP fvsP idxArgsP j) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hstep, hF⟩ := checkStructFieldSortsI_spec fe henv isProp large s sP nP
    fvs idxArgs fvsP idxArgsP j (fun i _ a ha => hfvs i a ha) s₀ s' r hok hpre hrun
  exact ⟨hstep, (), trivial, hF⟩

theorem checkSumCtors_specF_b {env : Env} (fe₀ fe : EnvV)
    (henv : EnvWF env) (T : Handle) (TP : ConLeche.Name)
    (lps : List Handle) (lpsP : List ConLeche.Name) (nP nIdx : Nat)
    (resSort : Handle) (resSortP : Level) (isProp large : Bool)
    (cvTa : CValH) (cvTaP : ConstantVal) (env₀ : Env)
    (cs : List (CValH × Nat)) (csP : List (ConstantVal × Nat))
    (hTf : cvTaP.type.hasFvar = false) (hbase : fe₀.base = fe.base) :
    CSpecF σ Pf env fe
      (fun st => Store.decodeN st T = some TP ∧
        denoteNList st lps = some lpsP ∧
        Store.decodeL st resSort = some resSortP ∧
        Store.decCV st cvTa = some cvTaP ∧
        denoteCtors st cs = some csP ∧
        IFEnvOKS env₀ fe₀ st)
      (Ind.checkSumCtors .verified fe₀ fe T lps nP nIdx resSort isProp large cvTa cs)
      (fun _ _ _ => ∀ c ∈ csP, resolves env c.1.type = true)
      (ConLeche.checkSumCtors (pureOps .verified) env₀ env TP lpsP nP nIdx resSortP isProp large
        cvTaP csP) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hstep, hF, hr⟩ := checkSumCtors_spec_b fe₀ fe henv T TP
    lps lpsP nP nIdx resSort resSortP isProp large cvTa cvTaP env₀ cs csP
    (Expr.WScoped.of_not_hasFvar hTf) hbase s₀ s' r hok hpre hrun
  exact ⟨hstep, (), hr, hF⟩

end ConLecheX86.Link.Ind
