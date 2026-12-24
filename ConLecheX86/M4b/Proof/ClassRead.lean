-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M4b.Proof.FieldTele
public import ConLeche.Verify.EnvBound
public import ConLecheX86.M4b.Proof.PosWalks
public import ConLecheX86.M4b.Proof.Rel
public import ConLeche.Verify.Inductives.NestScope
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Compat
public import ConLecheX86.M4b.Proof.Sk.Need
public import ConLecheX86.M3a.Inst1Link
public import ConLecheX86.M3a.InstListLink
public import ConLecheX86.M3k.EnvGrow

@[expose] public section

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}

section Base

theorem denoteEList_ext_cr' {st st' : Store} (hx : Store.Ext st st') :
    ∀ (rs : List Handle) (xs : List Expr),
      denoteEList st rs = some xs → denoteEList st' rs = some xs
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
        rw [decodeE_ext hx hb, denoteEList_ext_cr' hx bs ys hr]
        exact h

theorem mapM_option_ext_cr' {α β : Type} {f g : α → Option β}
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
        rw [h x y hx, mapM_option_ext_cr' h xs zs hxs]
        exact hm

theorem DExt.list_cr' {α β : Type} {d : Store → α → Option β} (h : DExt d) :
    DExt (fun st (xs : List α) => xs.mapM (d st)) :=
  fun hx xs ys hm => mapM_option_ext_cr' (fun x y => h hx x y) xs ys hm

theorem mapM_option_congr_cr' {α β : Type} {f g : α → Option β} (h : ∀ x, f x = g x)
    (xs : List α) : xs.mapM f = xs.mapM g := by
  rw [show f = g from funext h]

theorem option_bind_ext_cr' {α β : Type} {o o' : Option α} {f : α → Option β} {y : β}
    (ho : ∀ a, o = some a → o' = some a) (h : o >>= f = some y) : o' >>= f = some y := by
  cases hc : o with
  | none => rw [hc] at h; exact nomatch h
  | some a => rw [hc] at h; rw [ho a hc]; exact h

theorem denoteRules_ext_cr' {st st' : Store} (hx : Store.Ext st st') :
    ∀ (rs : List RecRuleH) (xs : List RecRule),
      denoteRules st rs = some xs → denoteRules st' rs = some xs := by
  intro rs xs h
  rw [denoteRules_eq_mapM] at h ⊢
  exact mapM_option_ext_cr' (fun _ _ hd => decRule_ext hx hd) rs xs h

theorem dCtor_ext_cr' : DExt dCtor := by
  intro st st' hx c y h
  simp only [dCtor, Option.map_eq_some_iff] at h ⊢
  obtain ⟨cv, hcv, rfl⟩ := h
  exact ⟨cv, decCV_ext hx hcv, rfl⟩

theorem dCtors_ext_cr' : DExt dCtors := DExt.list_cr' dCtor_ext_cr'

theorem dMember_ext_cr' : DExt dMember := by
  intro st st' hx m y h
  simp only [dMember] at h ⊢
  refine option_bind_ext_cr' (fun a ha => decCV_ext hx ha) ?_
  cases hcv : Store.decCV st m.cvT with
  | none => rw [hcv] at h; exact nomatch h
  | some cv =>
    rw [hcv] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
    refine option_bind_ext_cr' (fun a ha => decCV_ext hx ha) ?_
    cases hdv : Store.decCV st m.declared with
    | none => rw [hdv] at h; exact nomatch h
    | some dv =>
      rw [hdv] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
      exact option_bind_ext_cr' (fun a ha => dCtors_ext_cr' hx _ a ha) h

theorem dRec_ext_cr' : DExt dRec := by
  intro st st' hx r y h
  simp only [dRec] at h ⊢
  refine option_bind_ext_cr' (fun a ha => decCV_ext hx ha) ?_
  cases hcv : Store.decCV st r.cvR with
  | none => rw [hcv] at h; exact nomatch h
  | some cv =>
    rw [hcv] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
    exact option_bind_ext_cr' (fun a ha => denoteRules_ext_cr' hx _ a ha) h

theorem dShape_ext_cr' : DExt dShape := by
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
  rw [show p.members.mapM (dMember st') = some ms from DExt.list_cr' dMember_ext_cr' hx _ _ h1,
    show p.recs.mapM (dRec st') = some rs from DExt.list_cr' dRec_ext_cr' hx _ _ h2,
    decodeN_ext hx h3, decodeL_ext hx h4]
  exact h

theorem dRec_inv_cr' {st : Store} {r : Ind.RecShape} {rP : ConLeche.RecShape}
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

theorem mapM_option_getElem?_cr' {α β : Type} {f : α → Option β} {st : Store} :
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

theorem mapM_option_getElem?_bind_cr' {α β : Type} {f : α → Option β} :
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

/-! ### Expression-handle lists -/

/-- con-ron `denoteEList_length`. -/
theorem denoteEList_length_cr' {st : Store} {hs : List Handle} {xs : List Expr}
    (h : denoteEList st hs = some xs) : hs.length = xs.length := by
  rw [denoteEList_eq_mapM] at h
  exact (ConLeche.option_mapM_length h).symm

/-- con-ron `denoteEList_getLast?`. -/
theorem denoteEList_getLast?_cr' {st : Store} {hs : List Handle} {xs : List Expr}
    (h : denoteEList st hs = some xs) :
    (hs.getLast? = none → xs.getLast? = none) ∧
      ∀ a, hs.getLast? = some a → ∃ x, xs.getLast? = some x ∧ Store.decodeE st a = some x := by
  have hl := denoteEList_length_cr' h
  rw [denoteEList_eq_mapM] at h
  have hg := mapM_option_getElem?_cr' (st := st) h (hs.length - 1)
  rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, ← hl]
  constructor
  · intro hn; rw [hn] at hg; exact hg
  · intro a ha; rw [ha] at hg; exact hg

/-- con-ron `denoteEList_take`. -/
theorem denoteEList_take_cr' {st : Store} :
    ∀ {hs : List Handle} {xs : List Expr},
      denoteEList st hs = some xs → ∀ (n : Nat),
        denoteEList st (hs.take n) = some (xs.take n) := by
  intro hs
  induction hs with
  | nil =>
    intro xs h n
    simp only [denoteEList] at h
    obtain rfl := Option.some.inj h.symm
    simp [denoteEList]
  | cons a as ih =>
    intro xs h n
    simp only [denoteEList] at h
    cases hx : Store.decodeE st a with
    | none => rw [hx] at h; simp at h
    | some y =>
      cases hxs : denoteEList st as with
      | none => rw [hx, hxs] at h; simp at h
      | some ys =>
        rw [hx, hxs] at h
        obtain rfl := Option.some.inj h.symm
        cases n with
        | zero => simp [denoteEList]
        | succ n => simp [denoteEList, hx, ih hxs n]

theorem denoteEList_append_cr' {st : Store} :
    ∀ {as bs : List Handle} {xs ys : List Expr}, denoteEList st as = some xs →
      denoteEList st bs = some ys → denoteEList st (as ++ bs) = some (xs ++ ys) := by
  intro as
  induction as with
  | nil =>
    intro bs xs ys ha hb
    simp only [denoteEList] at ha
    obtain rfl := Option.some.inj ha.symm
    simpa using hb
  | cons a as ih =>
    intro bs xs ys ha hb
    simp only [denoteEList] at ha
    cases hx : Store.decodeE st a with
    | none => rw [hx] at ha; simp at ha
    | some y =>
      cases hxs : denoteEList st as with
      | none => rw [hx, hxs] at ha; simp at ha
      | some zs =>
        rw [hx, hxs] at ha
        obtain rfl := Option.some.inj ha.symm
        simp [denoteEList, hx, ih hxs hb]

theorem argsDec_of_denoteEList_cr' {st : Store} {hs : List Handle} {xs : List Expr}
    (h : denoteEList st hs = some xs) : ArgsDec st hs.toArray xs.toArray := by
  have hl := denoteEList_length_cr' h
  rw [denoteEList_eq_mapM] at h
  refine ⟨by simp [hl], fun i h1 h2 => ?_⟩
  have e := mapM_option_getElem?_bind_cr' h i
  simp only [List.size_toArray] at h1 h2
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at e
  simp only [Option.bind_some] at e
  simp only [List.getElem_toArray]
  exact e.symm

theorem mapM_option_reverse_cr' {α β : Type} {f : α → Option β} :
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

theorem instLVec_iff_cr' {st : Store} {acc : Array Handle} {ws : List Expr} :
    ExprOps.InstLVec st acc ws ↔ denoteEList st acc.toList = some ws.reverse := by
  rw [denoteEList_eq_mapM]; rfl

theorem argsDec_of_instLVec_cr' {st : Store} {acc : Array Handle} {ws : List Expr}
    (h : ExprOps.InstLVec st acc ws) : ArgsDec st acc.reverse ws.toArray := by
  have h' : denoteEList st acc.toList = some ws.reverse := instLVec_iff_cr'.mp h
  rw [denoteEList_eq_mapM] at h'
  have hr := mapM_option_reverse_cr' h'
  rw [List.reverse_reverse, ← denoteEList_eq_mapM] at hr
  have ha := argsDec_of_denoteEList_cr' hr
  rw [← Array.toList_reverse, Array.toArray_toList] at ha
  exact ha

/-! ### Running the model's reads -/

/-- con-ron `failDanglingE_ok`. -/
theorem failDanglingE_ok_cr' {α : Type} {r : α} {s s' : σ}
    (h : (failDanglingE : AM σ α) s = .ok (r, s')) : False :=
  AM.fail_ok h

theorem getStore_run_cr' {s s' : σ} {st : Store}
    (h : (getStore : AM σ Store) s = .ok (st, s')) : st = IndCtx.store s ∧ s' = s := by
  have e : (getStore : AM σ Store) s = .ok (IndCtx.store s, s) := rfl
  rw [e] at h
  have he := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem getStore_bind_cr' {α : Type} {f : Store → AM σ α} {s s' : σ} {r : α}
    (h : ((getStore : AM σ Store) >>= f) s = .ok (r, s')) :
    f (IndCtx.store s) s = .ok (r, s') := by
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok h
  obtain ⟨rfl, rfl⟩ := getStore_run_cr' h1
  exact h2

/-- con-ron `ENodeView.tagOf`: the tag of an expression node. -/
def tagE_cr' : NodeE → ETag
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

theorem tagOf_run_cr' {s s' : σ} {h : Handle} {t : ETag}
    (hrun : tagOf h s = .ok (t, s')) :
    s' = s ∧ ∃ v, (IndCtx.store s).viewE? h = some v ∧ t = tagE_cr' v := by
  unfold tagOf at hrun
  have h2 := getStore_bind_cr' hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => rw [hv] at h2; exact absurd h2 (fun hc => failDanglingE_ok_cr' hc)
  | some v =>
    rw [hv] at h2
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, _, rfl, rfl⟩)

theorem view_run_cr' {s s' : σ} {h : Handle} {v : NodeE}
    (hrun : view h s = .ok (v, s')) : s' = s ∧ (IndCtx.store s).viewE? h = some v := by
  unfold view at hrun
  have h2 := getStore_bind_cr' hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => rw [hv] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some w => rw [hv] at h2; obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; exact ⟨rfl, rfl⟩

/-- con-ron `viewApp_run`. -/
theorem viewApp_run_cr' {s s' : σ} {h : Handle} {r : Option (Handle × Handle)}
    (hrun : viewApp h s = .ok (r, s')) :
    s' = s ∧ ∀ f a, (IndCtx.store s).viewE? h = some (.app f a) → r = some (f, a) := by
  unfold viewApp at hrun
  have h2 := getStore_bind_cr' hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none =>
    rw [hv] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨rfl, fun _ _ hh => nomatch hh⟩
  | some v =>
    rw [hv] at h2
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; refine ⟨rfl, ?_⟩; intro f a hh; simp_all)

/-- con-ron `viewBind_run`. -/
theorem viewBind_run_cr' {s s' : σ} {h : Handle} {r : Option (Handle × Handle)}
    (hrun : viewBind h s = .ok (r, s')) :
    s' = s ∧ ∀ ty b, (IndCtx.store s).viewE? h = some (.forallE ty b) → r = some (ty, b) := by
  unfold viewBind at hrun
  have h2 := getStore_bind_cr' hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none =>
    rw [hv] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨rfl, fun _ _ hh => nomatch hh⟩
  | some v =>
    rw [hv] at h2
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; refine ⟨rfl, ?_⟩; intro ty b hh; simp_all)

/-- con-ron `viewConst_run`. -/
theorem viewConst_run_cr' {s s' : σ} {h : Handle} {r : Option (Handle × Handle)}
    (hrun : viewConst h s = .ok (r, s')) :
    s' = s ∧ ∀ n us, (IndCtx.store s).viewE? h = some (.const n us) → r = some (n, us) := by
  unfold viewConst at hrun
  have h2 := getStore_bind_cr' hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none =>
    rw [hv] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨rfl, fun _ _ hh => nomatch hh⟩
  | some v =>
    rw [hv] at h2
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; refine ⟨rfl, ?_⟩; intro n us hh; simp_all)

/-- con-ron `viewFVarIdx_run`. -/
theorem viewFVarIdx_run_cr' {s s' : σ} {h : Handle} {r : Option Nat}
    (hrun : viewFVarIdx h s = .ok (r, s')) :
    s' = s ∧ ∀ i ty, (IndCtx.store s).viewE? h = some (.fvar i ty) → r = some i := by
  unfold viewFVarIdx at hrun
  have h2 := getStore_bind_cr' hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none =>
    rw [hv] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨rfl, fun _ _ hh => nomatch hh⟩
  | some v =>
    rw [hv] at h2
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; refine ⟨rfl, ?_⟩; intro i ty hh; simp_all)

/-- con-ron `viewFVarTy_run`. -/
theorem viewFVarTy_run_cr' {s s' : σ} {h : Handle} {r : Option Handle}
    (hrun : viewFVarTy h s = .ok (r, s')) :
    s' = s ∧ ∀ i ty, (IndCtx.store s).viewE? h = some (.fvar i ty) → r = some ty := by
  unfold viewFVarTy at hrun
  have h2 := getStore_bind_cr' hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none =>
    rw [hv] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨rfl, fun _ _ hh => nomatch hh⟩
  | some v =>
    rw [hv] at h2
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; refine ⟨rfl, ?_⟩; intro i ty hh; simp_all)

/-! ### A decoding handle's node, inverted (con-ron `denote_*_inv`) -/

theorem denote_app_inv_cr' {st : Store} (hwf : st.WF) {h f a : Handle} {hP : Expr}
    (hv : st.viewE? h = some (.app f a)) (hd : st.decodeE h = some hP) :
    ∃ fP aP, hP = .app fP aP ∧ st.decodeE f = some fP ∧ st.decodeE a = some aP := by
  rw [decodeE_of_view hwf hv] at hd
  obtain ⟨x, y, hx, hy, hxy⟩ := opt2_eq_some.mp hd
  exact ⟨x, y, hxy.symm, hx, hy⟩

theorem denote_forallE_inv_cr' {st : Store} (hwf : st.WF) {h ty b : Handle} {hP : Expr}
    (hv : st.viewE? h = some (.forallE ty b)) (hd : st.decodeE h = some hP) :
    ∃ dP bP, hP = .forallE dP bP ∧ st.decodeE ty = some dP ∧ st.decodeE b = some bP := by
  rw [decodeE_of_view hwf hv] at hd
  obtain ⟨x, y, hx, hy, hxy⟩ := opt2_eq_some.mp hd
  exact ⟨x, y, hxy.symm, hx, hy⟩

theorem denote_const_inv_cr' {st : Store} (hwf : st.WF) {h n us : Handle} {hP : Expr}
    (hv : st.viewE? h = some (.const n us)) (hd : st.decodeE h = some hP) :
    ∃ N Us, hP = .const N Us ∧ st.decodeN n = some N ∧ st.decodeLs us = some Us := by
  rw [decodeE_of_view hwf hv] at hd
  obtain ⟨x, y, hx, hy, hxy⟩ := opt2_eq_some.mp hd
  exact ⟨x, y, hxy.symm, hx, hy⟩

theorem denote_fvar_inv_cr' {st : Store} (hwf : st.WF) {h ty : Handle} {i : Nat} {hP : Expr}
    (hv : st.viewE? h = some (.fvar i ty)) (hd : st.decodeE h = some hP) :
    ∃ tP, hP = .fvar (Store.numIn st.ctx h i) tP ∧ st.decodeE ty = some tP := by
  rw [decodeE_of_view hwf hv] at hd
  simp only [Option.map_eq_some_iff] at hd
  obtain ⟨x, hx, rfl⟩ := hd
  exact ⟨x, rfl, hx⟩

theorem denote_sort_inv_cr' {st : Store} (hwf : st.WF) {h u : Handle} {hP : Expr}
    (hv : st.viewE? h = some (.sort u)) (hd : st.decodeE h = some hP) :
    ∃ U, hP = .sort U := by
  rw [decodeE_of_view hwf hv] at hd
  simp only [Option.map_eq_some_iff] at hd
  obtain ⟨x, -, rfl⟩ := hd
  exact ⟨x, rfl⟩

/-! ### The spine and telescope readers -/

/-- con-ron `getAppFn_run`. -/
theorem getAppFn_run_cr' : ∀ {fuel : Nat} {s₀ s' : σ} {h r : Handle} {hP : Expr},
    StateOK s₀ → Store.decodeE (IndCtx.store s₀) h = some hP →
    Ind.getAppFn fuel h s₀ = .ok (r, s') →
    s' = s₀ ∧ Store.decodeE (IndCtx.store s₀) r = some hP.getAppFn := by
  intro fuel
  induction fuel with
  | zero =>
    intro s₀ s' h r hP _ _ hrun
    simp only [Ind.getAppFn] at hrun
    exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ n ih =>
    intro s₀ s' h r hP hok hd hrun
    simp only [Ind.getAppFn] at hrun
    obtain ⟨t, s₁, h0, h1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_cr' h0
    by_cases htg : (tagE_cr' v == ETag.app) = true
    · rw [ite_eq_left htg] at h1
      obtain ⟨f, a, rfl⟩ : ∃ f a, v = .app f a := by cases v <;> simp_all [tagE_cr']
      obtain ⟨o, s₂, h2, h3⟩ := AM.bind_ok h1
      obtain ⟨rfl, ho⟩ := viewApp_run_cr' h2
      rw [ho f a hv] at h3
      obtain ⟨fP, aP, rfl, hf, -⟩ := denote_app_inv_cr' hok.wf hv hd
      obtain ⟨rfl, hr⟩ := ih hok hf h3
      exact ⟨rfl, hr⟩
    · rw [ite_eq_right htg] at h1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h1
      refine ⟨rfl, ?_⟩
      cases hP with
      | app ef ea =>
        obtain ⟨f, a, hv', -⟩ := decodeE_app_inv hd
        rw [hv] at hv'; cases hv'; exact absurd rfl htg
      | _ => exact hd

/-- con-ron `getAppArgs_run`. -/
theorem getAppArgs_run_cr' : ∀ {fuel : Nat} {s₀ s' : σ} {h : Handle} {rs : List Handle}
    {hP : Expr}, StateOK s₀ → Store.decodeE (IndCtx.store s₀) h = some hP →
    Ind.getAppArgs fuel h s₀ = .ok (rs, s') →
    s' = s₀ ∧ denoteEList (IndCtx.store s₀) rs = some hP.getAppArgs := by
  intro fuel
  induction fuel with
  | zero =>
    intro s₀ s' h rs hP _ _ hrun
    simp only [Ind.getAppArgs] at hrun
    exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ n ih =>
    intro s₀ s' h rs hP hok hd hrun
    simp only [Ind.getAppArgs] at hrun
    obtain ⟨t, s₁, h0, h1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_cr' h0
    by_cases htg : (tagE_cr' v == ETag.app) = true
    · rw [ite_eq_left htg] at h1
      obtain ⟨f, a, rfl⟩ : ∃ f a, v = .app f a := by cases v <;> simp_all [tagE_cr']
      obtain ⟨o, s₂, h2, h3⟩ := AM.bind_ok h1
      obtain ⟨rfl, ho⟩ := viewApp_run_cr' h2
      rw [ho f a hv] at h3
      obtain ⟨fP, aP, rfl, hf, ha⟩ := denote_app_inv_cr' hok.wf hv hd
      dsimp only at h3
      obtain ⟨as, s₃, h4, h5⟩ := AM.bind_ok h3
      obtain ⟨rfl, has⟩ := ih hok hf h4
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h5
      refine ⟨rfl, ?_⟩
      show denoteEList _ (as ++ [a]) = some (fP.getAppArgs ++ [aP])
      exact denoteEList_append_cr' has (by simp [denoteEList, ha])
    · rw [ite_eq_right htg] at h1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h1
      refine ⟨rfl, ?_⟩
      cases hP with
      | app ef ea =>
        obtain ⟨f, a, hv', -⟩ := decodeE_app_inv hd
        rw [hv] at hv'; cases hv'; exact absurd rfl htg
      | _ => rfl

/-- con-ron `piResult_run`. -/
theorem piResult_run_cr' : ∀ {fuel : Nat} {s₀ s' : σ} {h r : Handle} {hP : Expr},
    StateOK s₀ → Store.decodeE (IndCtx.store s₀) h = some hP →
    Ind.piResult fuel h s₀ = .ok (r, s') →
    s' = s₀ ∧ Store.decodeE (IndCtx.store s₀) r = some hP.piResult := by
  intro fuel
  induction fuel with
  | zero =>
    intro s₀ s' h r hP _ _ hrun
    simp only [Ind.piResult] at hrun
    exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ n ih =>
    intro s₀ s' h r hP hok hd hrun
    simp only [Ind.piResult] at hrun
    obtain ⟨t, s₁, h0, h1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_cr' h0
    by_cases htg : (tagE_cr' v == ETag.forallE) = true
    · rw [ite_eq_left htg] at h1
      obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = .forallE ty b := by cases v <;> simp_all [tagE_cr']
      obtain ⟨o, s₂, h2, h3⟩ := AM.bind_ok h1
      obtain ⟨rfl, ho⟩ := viewBind_run_cr' h2
      rw [ho ty b hv] at h3
      obtain ⟨dP, bP, rfl, -, hb⟩ := denote_forallE_inv_cr' hok.wf hv hd
      obtain ⟨rfl, hr⟩ := ih hok hb h3
      exact ⟨rfl, hr⟩
    · rw [ite_eq_right htg] at h1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h1
      refine ⟨rfl, ?_⟩
      cases hP with
      | forallE ef ea =>
        obtain ⟨f, a, hv', -⟩ := decodeE_forallE_inv hd
        rw [hv] at hv'; cases hv'; exact absurd rfl htg
      | _ => exact hd

/-- con-ron `fvarTypeD_run`. -/
theorem fvarTypeD_run_cr' {s₀ s' : σ} {h r : Handle} {hP : Expr}
    (hok : StateOK s₀) (hd : Store.decodeE (IndCtx.store s₀) h = some hP)
    (hrun : Ind.fvarTypeD h s₀ = .ok (r, s')) :
    s' = s₀ ∧ Store.decodeE (IndCtx.store s₀) r = some hP.fvarTypeD := by
  unfold Ind.fvarTypeD at hrun
  obtain ⟨t, s₁, h0, h1⟩ := AM.bind_ok hrun
  obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_cr' h0
  by_cases htg : (tagE_cr' v == ETag.fvar) = true
  · rw [ite_eq_left htg] at h1
    obtain ⟨i, ty, rfl⟩ : ∃ i ty, v = .fvar i ty := by cases v <;> simp_all [tagE_cr']
    obtain ⟨o, s₂, h2, h3⟩ := AM.bind_ok h1
    obtain ⟨rfl, ho⟩ := viewFVarTy_run_cr' h2
    rw [ho i ty hv] at h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h3
    obtain ⟨tP, rfl, ht⟩ := denote_fvar_inv_cr' hok.wf hv hd
    exact ⟨rfl, ht⟩
  · rw [ite_eq_right htg] at h1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h1
    refine ⟨rfl, ?_⟩
    cases hP with
    | fvar k t =>
      obtain ⟨_, ty, -, hv', -⟩ := decodeE_fvar_inv hd
      rw [hv] at hv'; cases hv'; exact absurd rfl htg
    | _ => exact hd

/-- con-ron `piBinders_run`. -/
theorem piBinders_run_cr' : ∀ (fuel : Nat) {h : Handle} {hP : Expr} {s₀ s' : σ}
    {r : List Handle × Handle},
    StateOK s₀ → Store.decodeE (IndCtx.store s₀) h = some hP →
    Ind.piBinders fuel h s₀ = .ok (r, s') →
    s' = s₀ ∧ denoteEList (IndCtx.store s₀) r.1 = some hP.piBinders.1 ∧
      Store.decodeE (IndCtx.store s₀) r.2 = some hP.piBinders.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro h hP s₀ s' r _ _ hrun
    simp only [Ind.piBinders] at hrun
    exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ n ih =>
    intro h hP s₀ s' r hok hd hrun
    simp only [Ind.piBinders] at hrun
    obtain ⟨t, s₁, h0, h1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_cr' h0
    by_cases htg : (tagE_cr' v == ETag.forallE) = true
    · rw [ite_eq_left htg] at h1
      obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = .forallE ty b := by cases v <;> simp_all [tagE_cr']
      obtain ⟨o, s₂, h2, h3⟩ := AM.bind_ok h1
      obtain ⟨rfl, ho⟩ := viewBind_run_cr' h2
      rw [ho ty b hv] at h3
      obtain ⟨dP, bP, rfl, hdd, hbd⟩ := denote_forallE_inv_cr' hok.wf hv hd
      dsimp only at h3
      obtain ⟨q, s₃, h4, h5⟩ := AM.bind_ok h3
      obtain ⟨rfl, hq1, hq2⟩ := ih hok hbd h4
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h5
      refine ⟨rfl, ?_, hq2⟩
      simp [denoteEList, hdd, hq1, Expr.piBinders]
    · rw [ite_eq_right htg] at h1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h1
      refine ⟨rfl, ?_⟩
      cases hP with
      | forallE d b =>
        obtain ⟨ty, b', hv', -⟩ := decodeE_forallE_inv hd
        rw [hv] at hv'; cases hv'; exact absurd rfl htg
      | _ => exact ⟨rfl, hd⟩

/-- con-ron `addWord_run`. -/
theorem addWord_run_cr' {a b r : Nat} {s s' : σ}
    (hrun : (addWord a b : AM σ Nat) s = .ok (r, s')) : s' = s ∧ r = a + b := by
  unfold addWord at hrun
  split at hrun
  · exact absurd hrun (fun hc => AM.fail_ok hc)
  · obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun; exact ⟨rfl, rfl⟩

/-! ### The interns and walks: a pure step that also keeps the name words (`Kept.Grows`) -/

structure KStep_cr' (s s' : σ) : Prop where
  p : PStep s s'
  g : Kept.Grows (IndCtx.store s) (IndCtx.store s')

theorem KStep_cr'.refl {s : σ} (h : StateOK s) : KStep_cr' s s :=
  ⟨PStep.refl h, Kept.Grows.refl _⟩

theorem KStep_cr'.trans {a b c : σ} (h₁ : KStep_cr' a b) (h₂ : KStep_cr' b c) : KStep_cr' a c :=
  ⟨h₁.p.trans h₂.p, h₁.g.trans h₂.g⟩

theorem KStep_cr'.of_grows {s : σ} {st' : Store} (hok : StateOK s) (hwf' : st'.WF)
    (hg : Kept.Grows (IndCtx.store s) st') : KStep_cr' s (IndCtx.setStore s st') := by
  have e := (hI (σ := σ)).store_set s st'
  refine ⟨⟨⟨?_, ?_⟩, ?_, fun P env V hk => (hI (σ := σ)).grow hk hg hwf'⟩, ?_⟩
  · rw [e]; exact hwf'
  · rw [e]; exact hg.ext.ctx.trans hok.ctx
  · rw [e]; exact hg.ext
  · rw [e]; exact hg

theorem runStoreW_run_cr' {α : Type} {f : Store → Option (α × Store)} {s s' : σ} {a : α}
    (hrun : (runStoreW f : AM σ α) s = .ok (a, s')) :
    ∃ st', f (IndCtx.store s) = some (a, st') ∧ s' = IndCtx.setStore s st' := by
  unfold runStoreW at hrun
  have h2 := getStore_bind_cr' hrun
  cases hf : f (IndCtx.store s) with
  | none => rw [hf] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨a', st'⟩ := p
    rw [hf] at h2
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
    have e3 := AM.modify_ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨st', rfl, e3⟩

theorem intern_run_cr' {v : Node} {s s' : σ} {h : Handle}
    (hrun : (intern v : AM σ Handle) s = .ok (h, s')) :
    ∃ st', (IndCtx.store s).intern v = some (h, st') ∧ s' = IndCtx.setStore s st' := by
  unfold intern at hrun
  have h2 := getStore_bind_cr' hrun
  cases hf : (IndCtx.store s).intern v with
  | none => rw [hf] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨a', st'⟩ := p
    rw [hf] at h2
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
    have e3 := AM.modify_ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨st', rfl, e3⟩

/-- con-ron `internFVarE_run`. -/
theorem internFVarE_run_cr' {s s' : σ} {k : Nat} {ty : Handle} {tyP : Expr} {h : Handle}
    (hok : StateOK s) (hty : Store.decodeE (IndCtx.store s) ty = some tyP)
    (hrun : internFVarE k ty s = .ok (h, s')) :
    KStep_cr' s s' ∧ Store.decodeE (IndCtx.store s') h = some (.fvar k tyP) := by
  obtain ⟨st', hi, rfl⟩ := intern_run_cr' (internFVarE_inv hrun).2
  have h3 := mkFVar_spec hok.ctx hok.wf hty ((mkFVar_eq (internFVarE_inv hrun).1).trans hi)
  have hg := Kept.intern_grows hok.wf (by simp only [Store.KidsOK, hty, Option.isSome_some]) hi
  refine ⟨KStep_cr'.of_grows hok h3.1 hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact h3.2.2

/-- con-ron `ExprOps.instantiate1Fast_run`, on our model (M3a's `inst1W_spec`). -/
theorem instantiate1Fast_run_cr' {fuel : Nat} {s s' : σ} {e v r : Handle} {E V : Expr} {d : Nat}
    (hok : StateOK s) (he : Store.decodeE (IndCtx.store s) e = some E)
    (hv : Store.decodeE (IndCtx.store s) v = some V)
    (hrun : instantiate1Fast fuel e v d s = .ok (r, s')) :
    KStep_cr' s s' ∧ Store.decodeE (IndCtx.store s') r = some (E.instantiate1 V d) := by
  unfold instantiate1Fast at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run_cr' hrun
  obtain ⟨hwf', hg, hr⟩ := inst1W_spec hok.wf he hv hf
  refine ⟨KStep_cr'.of_grows hok hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hr

/-- con-ron `ExprOps.instantiateListFast_run`, on our model (M3a's `instListW_spec'`): the
push-order vector `acc` is `InstLVec` of con-leche's list `ws`. -/
theorem instantiateListFastSh_run_cr' {fuel : Nat} {s s' : σ} {e r : Handle} {E : Expr}
    {acc : Array Handle} {ws : List Expr} {d : Nat}
    (hok : StateOK s) (hacc : ExprOps.InstLVec (IndCtx.store s) acc ws)
    (he : Store.decodeE (IndCtx.store s) e = some E)
    (hrun : instantiateListFastSh fuel e acc d s = .ok (r, s')) :
    KStep_cr' s s' ∧ Store.decodeE (IndCtx.store s') r = some (Expr.instantiateListC E ws d) := by
  unfold instantiateListFastSh at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run_cr' hrun
  obtain ⟨hwf', hg, hr⟩ := instListW_spec' hok.wf he (argsDec_of_instLVec_cr' hacc) hf
  refine ⟨KStep_cr'.of_grows hok hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]
  simpa only [List.toList_toArray] using hr

/-! ### The telescope opener -/

/-- con-ron `denoteOpen_some`. -/
theorem denoteOpen_some_cr' {st : Store} {fvs : List Handle} {e : Handle}
    {xs : List Expr} {x : Expr} (h1 : denoteEList st fvs = some xs)
    (h2 : Store.decodeE st e = some x) : denoteOpen st (some (fvs, e)) = some (some (xs, x)) := by
  simp [denoteOpen, h1, h2]

/-- con-ron `denoteOpen_some_inv`. -/
theorem denoteOpen_some_inv_cr' {st : Store} {fvs : List Handle} {e : Handle}
    {o : Option (List Expr × Expr)} (h : denoteOpen st (some (fvs, e)) = some o) :
    ∃ xs x, o = some (xs, x) ∧ denoteEList st fvs = some xs ∧
      Store.decodeE st e = some x := by
  simp only [denoteOpen, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨xs, h1, x, h2, rfl⟩ := h
  exact ⟨xs, x, rfl, h1, h2⟩

/-- con-ron `denoteRaw_some_inv`. -/
theorem denoteRaw_some_inv_cr' {st : Store} {fvs : List Handle} {acc : Array Handle} {e : Handle}
    {o : Option (List Expr × List Expr × Expr)}
    (h : denoteRaw st (some (fvs, acc, e)) = some o) :
    ∃ xs ws x, o = some (xs, ws, x) ∧ denoteEList st fvs = some xs ∧
      ExprOps.InstLVec st acc ws ∧ Store.decodeE st e = some x := by
  simp only [denoteRaw, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨xs, h1, ws, h2, x, h3, rfl⟩ := h
  exact ⟨xs, ws.reverse, x, rfl, h1, instLVec_iff_cr'.mpr (by simp [h2]), h3⟩

/-- con-ron `openPisRawGo_run`, on our model. -/
theorem openPisRawGoSh_run_cr' : ∀ (n : Nat) {acc : Array Handle} {ws : List Expr}
    {i : Nat} {h : Handle} {hP : Expr} {s₀ s' : σ}
    {r : Option (List Handle × Array Handle × Handle)},
    StateOK s₀ → ExprOps.InstLVec (IndCtx.store s₀) acc ws →
    Store.decodeE (IndCtx.store s₀) h = some hP →
    Ind.openPisRawGoSh acc n h i s₀ = .ok (r, s') →
    KStep_cr' s₀ s' ∧ denoteRaw (IndCtx.store s') r = some (ConLeche.openPisRawGoC ws n hP i) := by
  intro n
  induction n with
  | zero =>
    intro acc ws i h hP s₀ s' r hok hacc hh hrun
    simp only [Ind.openPisRawGoSh] at hrun
    have hacc' : denoteEList (IndCtx.store s₀) acc.toList = some ws.reverse :=
      instLVec_iff_cr'.mp hacc
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨KStep_cr'.refl hok, ?_⟩
    simp [denoteRaw, denoteEList, hacc', hh, ConLeche.openPisRawGoC]
  | succ n ih =>
    intro acc ws i h hP s₀ s' r hok hacc hh hrun
    simp only [Ind.openPisRawGoSh] at hrun
    obtain ⟨t, s₁, h0, h1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_cr' h0
    by_cases htg : (tagE_cr' v == ETag.forallE) = true
    · rw [ite_eq_left htg] at h1
      obtain ⟨dom, body, rfl⟩ : ∃ a b, v = .forallE a b := by cases v <;> simp_all [tagE_cr']
      obtain ⟨w, s₂, h2, h3⟩ := AM.bind_ok h1
      obtain ⟨rfl, hw⟩ := view_run_cr' h2
      rw [hv] at hw
      cases hw
      obtain ⟨domP, bodyP, rfl, hd, hb⟩ := denote_forallE_inv_cr' hok.wf hv hh
      dsimp only at h3
      obtain ⟨dd, s₃, h4, h5⟩ := AM.bind_ok h3
      obtain ⟨p4, hdd⟩ := instantiateListFastSh_run_cr' hok hacc hd h4
      obtain ⟨fv, s₄, h6, h7⟩ := AM.bind_ok h5
      obtain ⟨p6, hfv⟩ := internFVarE_run_cr' p4.p.ok hdd h6
      have hacc2 : ExprOps.InstLVec (IndCtx.store s₄) (acc.push fv)
          (.fvar i (Expr.instantiateListC domP ws 0) :: ws) := by
        rw [instLVec_iff_cr', Array.toList_push, List.reverse_cons]
        exact denoteEList_append_cr'
          (denoteEList_ext_cr' (p4.p.ext.trans p6.p.ext) _ _ (instLVec_iff_cr'.mp hacc))
          (by simp [denoteEList, hfv])
      obtain ⟨o, s₅, h8, h9⟩ := AM.bind_ok h7
      obtain ⟨p8, ho⟩ := ih p6.p.ok hacc2 (decodeE_ext (p4.p.ext.trans p6.p.ext) hb) h8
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
        obtain ⟨xs, ws', x, hx, k1, k2, k3⟩ := denoteRaw_some_inv_cr' ho
        have k2' : denoteEList (IndCtx.store s₅) acc'.toList = some ws'.reverse :=
          instLVec_iff_cr'.mp k2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h9
        refine ⟨p48, ?_⟩
        rw [hx]
        simp [denoteRaw, denoteEList, decodeE_ext p8.p.ext hfv, k1, k2', k3]
    · rw [ite_eq_right htg] at h1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h1
      refine ⟨KStep_cr'.refl hok, ?_⟩
      cases hP with
      | forallE a b =>
        obtain ⟨ty, b', hv', -⟩ := decodeE_forallE_inv hh
        rw [hv] at hv'; cases hv'; exact absurd rfl htg
      | _ => rfl

/-- con-ron `openPisAtFvarsF_run`, on our model: the one-pass opener answers con-leche's
binder-at-a-time `openPisAtFvars` (con-leche's `openPisAtFvarsC_eq`). -/
theorem openPisAtFvarsF_run_cr' {n i : Nat} {h : Handle} {hP : Expr} {s₀ s' : σ}
    {r : Option (List Handle × Handle)} (hok : StateOK s₀)
    (hh : Store.decodeE (IndCtx.store s₀) h = some hP)
    (hrun : Ind.openPisAtFvarsF n h i s₀ = .ok (r, s')) :
    KStep_cr' s₀ s' ∧ denoteOpen (IndCtx.store s') r = some (ConLeche.openPisAtFvars n hP i) := by
  rw [← ConLeche.Cached.openPisAtFvarsC_eq]
  simp only [Ind.openPisAtFvarsF] at hrun
  obtain ⟨o, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, ho⟩ := openPisRawGoSh_run_cr' n hok
    (show ExprOps.InstLVec (IndCtx.store s₀) #[] [] from rfl) hh k1
  simp only [ConLeche.openPisAtFvarsC, ConLeche.openPisAtFvarsGoC]
  cases o with
  | some q =>
    obtain ⟨fvs, acc, e⟩ := q
    obtain ⟨xs, ws, x, hx, h1, h2, h3⟩ := denoteRaw_some_inv_cr' ho
    rw [hx]
    dsimp only at z1
    obtain ⟨b, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hb⟩ := instantiateListFastSh_run_cr' p1.p.ok h2 h3 k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1.trans p2, ?_⟩
    exact denoteOpen_some_cr' (denoteEList_ext_cr' p2.p.ext _ _ h1) hb
  | none =>
    have hn : ConLeche.openPisRawGoC [] n hP i = none := (Option.some.inj ho).symm
    rw [hn]
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    exact ⟨p1, rfl⟩

/-! ### Names, records and the index -/

/-- con-ron `contains_handle_eq`: a name-handle list's membership is the names'. -/
theorem contains_handle_eq_cr' {st : Store} (hwf : st.WF) {n : Handle}
    {nm : ConLeche.Name} (hn : st.decodeN n = some nm) :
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
        obtain rfl := Option.some.inj h.symm
        simp only [List.contains_cons, beq_decodeN hwf hn ha, ih has]

/-- con-ron `denoteCV_name`. -/
theorem denoteCV_name_cr' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) : Store.decodeN st cv.name = some c.name := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, d, hd, rfl⟩ := h
  exact ha

/-- con-ron `denoteCV_type`. -/
theorem denoteCV_type_cr' {st : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) : Store.decodeE st cv.type = some c.type := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, d, hd, rfl⟩ := h
  exact hd

theorem findV_dec_cr' {st : Store} {V : EnvV} {env : Env} (hd : V.decode st = some env)
    {n : Handle} {c : CInfoH} (hc : V.findV st n = some c) : (st.decCI c).isSome := by
  simp only [EnvV.decode, EnvT.decode, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at hd
  obtain ⟨envb, ⟨cs, hcs, ts, hts, rfl⟩, os, hos, rfl⟩ := hd
  unfold EnvV.findV at hc
  split at hc
  · rename_i c' hc'
    cases hc
    exact EnvGrow.mapM_some_isSome hos (List.mem_of_find?_eq_some hc')
  · unfold EnvT.findH at hc
    split at hc
    · exact EnvGrow.mapM_some_isSome hcs (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hc))
    · cases hc

/-! ### Constant names at a store (what carries the index lookup along a run) -/

def NamesAt_cr' (st : Store) : Expr → Prop
  | .bvar _ => True
  | .fvar _ ty => NamesAt_cr' st ty
  | .sort _ => True
  | .const n _ => ∃ h, st.decodeN h = some n
  | .app f a => NamesAt_cr' st f ∧ NamesAt_cr' st a
  | .lam ty b => NamesAt_cr' st ty ∧ NamesAt_cr' st b
  | .forallE ty b => NamesAt_cr' st ty ∧ NamesAt_cr' st b
  | .letE t v b => NamesAt_cr' st t ∧ NamesAt_cr' st v ∧ NamesAt_cr' st b
  | .lit _ => True
  | .proj _ _ e => NamesAt_cr' st e

/-- A decoded term's names have handles at the store it was decoded at. -/
theorem namesAt_of_decode_cr' {st : Store} :
    ∀ {e : Expr} {h : Handle}, st.decodeE h = some e → NamesAt_cr' st e := by
  intro e
  induction e with
  | bvar i => intro _ _; trivial
  | fvar k t ih =>
    intro h hd
    obtain ⟨_, ty, -, -, -, hty⟩ := decodeE_fvar_inv hd
    exact ih hty
  | sort u => intro _ _; trivial
  | const n us =>
    intro h hd
    obtain ⟨nh, ush, -, -, -, hn, -⟩ := decodeE_const_inv hd
    exact ⟨nh, hn⟩
  | app f a ihf iha =>
    intro h hd
    obtain ⟨x, y, -, -, -, hx, hy⟩ := decodeE_app_inv hd
    exact ⟨ihf hx, iha hy⟩
  | lam t b iht ihb =>
    intro h hd
    obtain ⟨x, y, -, -, -, hx, hy⟩ := decodeE_lam_inv hd
    exact ⟨iht hx, ihb hy⟩
  | forallE t b iht ihb =>
    intro h hd
    obtain ⟨x, y, -, -, -, hx, hy⟩ := decodeE_forallE_inv hd
    exact ⟨iht hx, ihb hy⟩
  | letE t v b iht ihv ihb =>
    intro h hd
    obtain ⟨x, y, z, -, -, -, -, hx, hy, hz⟩ := decodeE_letE_inv hd
    exact ⟨iht hx, ihv hy, ihb hz⟩
  | lit l => intro _ _; trivial
  | proj s i e ih =>
    intro h hd
    obtain ⟨nh, eh, -, -, -, -, he⟩ := decodeE_proj_inv hd
    exact ih he

/-- Instantiation keeps the names (copy of con-leche's `ConstsBound.instantiate1`). -/
theorem NamesAt_cr'.instantiate1 {st : Store} {v : Expr} (hv : NamesAt_cr' st v) :
    ∀ (e : Expr) (d : Nat), NamesAt_cr' st e → NamesAt_cr' st (e.instantiate1 v d) := by
  intro e
  induction e with
  | bvar i =>
    intro d _
    rw [ConLeche.Expr.instantiate1]
    split
    · exact hv
    · split <;> trivial
  | sort u => intro d _; rw [ConLeche.Expr.instantiate1]; trivial
  | const n us => intro d h; rw [ConLeche.Expr.instantiate1]; exact h
  | fvar idx ty => intro d h; rw [ConLeche.Expr.instantiate1]; exact h
  | lit l => intro d _; rw [ConLeche.Expr.instantiate1]; trivial
  | app f a ihf iha =>
    intro d h
    rw [ConLeche.Expr.instantiate1]
    exact ⟨ihf d h.1, iha d h.2⟩
  | lam ty b ihty ihb =>
    intro d h
    rw [ConLeche.Expr.instantiate1]
    exact ⟨ihty d h.1, ihb (d + 1) h.2⟩
  | forallE ty b ihty ihb =>
    intro d h
    rw [ConLeche.Expr.instantiate1]
    exact ⟨ihty d h.1, ihb (d + 1) h.2⟩
  | letE t val b iht ihval ihb =>
    intro d h
    rw [ConLeche.Expr.instantiate1]
    exact ⟨iht d h.1, ihval d h.2.1, ihb (d + 1) h.2.2⟩
  | proj s i e ih =>
    intro d h
    rw [ConLeche.Expr.instantiate1]
    exact ih d h

theorem NamesAt_cr'.getAppFn {st : Store} : ∀ {e : Expr}, NamesAt_cr' st e →
    NamesAt_cr' st e.getAppFn := by
  intro e
  induction e with
  | app f a ihf _ => intro h; exact ihf h.1
  | _ => intro h; exact h

theorem NamesAt_cr'.piBinders {st : Store} : ∀ {e : Expr}, NamesAt_cr' st e →
    ∀ x ∈ e.piBinders.1, NamesAt_cr' st x := by
  intro e
  induction e with
  | forallE t b _ ihb =>
    intro h x hx
    simp only [Expr.piBinders, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact ihb h.2 x hx
  | _ => intro _ x hx; simp [Expr.piBinders] at hx

theorem NamesAt_cr'.openPisAtFvars {st : Store} : ∀ (n : Nat) {e : Expr} {i : Nat}
    {fvs : List Expr} {c : Expr},
    ConLeche.openPisAtFvars n e i = some (fvs, c) → NamesAt_cr' st e → NamesAt_cr' st c := by
  intro n
  induction n with
  | zero =>
    intro e i fvs c h he
    simp only [ConLeche.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact he
  | succ n ih =>
    intro e i fvs c h he
    cases e with
    | forallE dom body =>
      simp only [ConLeche.openPisAtFvars] at h
      split at h
      · rename_i fvs' c' hq
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ih hq (NamesAt_cr'.instantiate1 (v := .fvar i dom) he.1 body 0 he.2)
      · exact nomatch h
    | _ => simp [ConLeche.openPisAtFvars] at h

end Base

/-! ## The records, denoted -/

@[expose] def dClassKey (st : Store) (k : Ind.ClassKey) : Option ConLeche.ClassKey := do
  let ind ← Store.decodeN st k.ind
  let lvls ← Store.decodeLs st k.lvls
  let ds ← denoteEList st k.ds
  pure ⟨ind, lvls, ds⟩

@[expose] def dSlot (st : Store) : Ind.ClassSlot → Option ConLeche.ClassSlot
  | .motive k => (dClassKey st k).map .motive
  | .minor c ctor ihs => (Store.decodeN st ctor).map fun n => .minor c n ihs

@[expose] def dClassRead (st : Store) (r : Ind.ClassRead) : Option ConLeche.ClassRead :=
  (r.slots.mapM (dSlot st)).map fun slots => ⟨slots, r.recCls⟩

theorem dClassKey_ext : DExt dClassKey := by
  intro st st' hx k y h
  simp only [dClassKey] at h ⊢
  cases h1 : Store.decodeN st k.ind with
  | none => rw [h1] at h; exact nomatch h
  | some c =>
  cases h2 : Store.decodeLs st k.lvls with
  | none => rw [h1, h2] at h; exact nomatch h
  | some us =>
  cases h3 : denoteEList st k.ds with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some ds =>
  rw [h1, h2, h3] at h
  rw [decodeN_ext hx h1, decodeLs_ext hx h2, denoteEList_ext_cr' hx _ _ h3]
  exact h

theorem dSlot_ext : DExt dSlot := by
  intro st st' hx k y h
  cases k with
  | motive k =>
    simp only [dSlot, Option.map_eq_some_iff] at h ⊢
    obtain ⟨q, hq, rfl⟩ := h
    exact ⟨q, dClassKey_ext hx _ _ hq, rfl⟩
  | minor c n ihs =>
    simp only [dSlot, Option.map_eq_some_iff] at h ⊢
    obtain ⟨q, hq, rfl⟩ := h
    exact ⟨q, decodeN_ext hx hq, rfl⟩

theorem dClassRead_ext : DExt dClassRead := by
  intro st st' hx k y h
  simp only [dClassRead, Option.map_eq_some_iff] at h ⊢
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, DExt.list_cr' dSlot_ext hx _ _ hq, rfl⟩

/-! ## Local helpers -/

/-! ## `classOfMotiveVar`, `fvarHead` -/

theorem classOfMotiveVar_eq : Ind.classOfMotiveVar = ConLeche.classOfMotiveVar := by
  rfl

def fvarHeadP (e : Expr) : Option Nat :=
  match e.getAppFn with
  | .fvar p _ => some p
  | _ => none

/-- The number `r` that stands in a node and con-leche's number `p` of the same variable: one number below
`2 ^ 29`, both at least `2 ^ 29` otherwise. -/
def NumRel : Option Nat → Option Nat → Prop
  | none, none => True
  | some k, some p => (k < 2 ^ 29 ∧ p = k) ∨ (2 ^ 29 ≤ k ∧ 2 ^ 29 ≤ p)
  | _, _ => False

theorem NumRel.of_numIn {ctx : List Handle} (hctx : ctx = []) (h k : Nat) :
    NumRel (some k) (some (Store.numIn ctx h k)) := by
  subst hctx
  by_cases hk : k < 2 ^ 29
  · exact Or.inl ⟨hk, Store.numIn_nil hk⟩
  · exact Or.inr ⟨Nat.le_of_not_lt hk, numIn_nil_ge (Nat.le_of_not_lt hk)⟩

/-- **The motive's ordinal is con-leche's**, when every motive's variable has a number below `2 ^ 29`: no other
variable is a motive in either reading. -/
theorem NumRel.classOf {nP : Nat} {motPos : List Nat} (hm : ∀ m ∈ motPos, nP + m < 2 ^ 29) {k p : Nat}
    (h : NumRel (some k) (some p)) :
    ConLeche.classOfMotiveVar nP motPos k = ConLeche.classOfMotiveVar nP motPos p := by
  rcases h with ⟨-, rfl⟩ | ⟨hk, hp⟩
  · rfl
  · have none_of : ∀ q, 2 ^ 29 ≤ q → ConLeche.classOfMotiveVar nP motPos q = none := by
      intro q hq
      unfold ConLeche.classOfMotiveVar
      split
      · rw [List.findIdx?_eq_none_iff]
        intro m hmem
        have := hm m hmem
        simp only [beq_eq_false_iff_ne, ne_eq]
        omega
      · rfl
    rw [none_of k hk, none_of p hp]

theorem fvarHead_run {e : Handle} {eP : Expr} {s₀ s' : σ} {r : Option Nat}
    (hok : StateOK s₀) (hd : Store.decodeE (IndCtx.store s₀) e = some eP)
    (hrun : Ind.fvarHead e s₀ = .ok (r, s')) : s' = s₀ ∧ NumRel r (fvarHeadP eP) := by
  simp only [Ind.fvarHead] at hrun
  obtain ⟨hdh, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hhd⟩ := getAppFn_run_cr' hok hd h1
  obtain ⟨t, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_cr' h3
  by_cases htg : (tagE_cr' v == ETag.fvar) = true
  · rw [ite_eq_left htg] at h4
    obtain ⟨k, ty, rfl⟩ : ∃ k ty, v = .fvar k ty := by cases v <;> simp_all [tagE_cr']
    obtain ⟨o, s₃, h5, h6⟩ := AM.bind_ok h4
    obtain ⟨rfl, ho⟩ := viewFVarIdx_run_cr' h5
    rw [ho k ty hv] at h6
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
    obtain ⟨tP, hP, -⟩ := denote_fvar_inv_cr' hok.wf hv hhd
    refine ⟨rfl, ?_⟩
    simp only [fvarHeadP, hP]
    exact NumRel.of_numIn hok.ctx _ _
  · rw [ite_eq_right htg] at h4
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    refine ⟨rfl, ?_⟩
    unfold fvarHeadP
    split
    · rename_i p t hg
      rw [hg] at hhd
      obtain ⟨_, ty, -, hv', -, -⟩ := decodeE_fvar_inv hhd
      rw [hv] at hv'
      cases hv'
      exact absurd rfl htg
    · trivial

/-! ## `classReadMinor` -/

def ihP (nP : Nat) (motPos : List Nat) (d : Nat) (x : Expr) : Option (Nat × Nat) :=
  (fvarHeadP x.fvarTypeD.piResult).bind fun p2 =>
    (ConLeche.classOfMotiveVar nP motPos p2).bind fun t =>
      x.fvarTypeD.piResult.getAppArgs.getLast?.bind fun a =>
        (fvarHeadP a).bind fun f => if d ≤ f then some (f - d, t) else none

theorem range_filterMap {α β : Type} [Inhabited α] :
    ∀ (l : List α) (F : Nat → Option β) (G : α → Option β),
      (∀ q, q < l.length → F q = G (l.getD q default)) →
      (List.range l.length).filterMap F = l.filterMap G := by
  intro l
  induction l with
  | nil => intro F G _; rfl
  | cons a l ih =>
    intro F G h
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map,
      List.filterMap_cons,
      ih (F ∘ Nat.succ) G (fun q hq => by
        simpa using h (q + 1) (by simp [hq]))]
    rw [h 0 (by simp)]
    rfl

def classReadMinorP (nP : Nat) (motPos : List Nat) (d : Nat) (dom : Expr) :
    Option ConLeche.ClassSlot :=
  (ConLeche.openPisAtFvars dom.piBinders.1.length dom d).bind fun (fvs, concl) =>
    (fvarHeadP concl).bind fun p =>
      (ConLeche.classOfMotiveVar nP motPos p).bind fun c =>
        concl.getAppArgs.getLast?.bind fun last =>
          match last.getAppFn with
          | .const C _ => some (.minor c C (fvs.filterMap (ihP nP motPos d)))
          | _ => none

theorem classReadMinor_eq (nP : Nat) (motPos : List Nat) (d : Nat) (dom : Expr) :
    ConLeche.classReadMinor nP motPos d dom = classReadMinorP nP motPos d dom := by
  unfold ConLeche.classReadMinor classReadMinorP
  cases ho : ConLeche.openPisAtFvars dom.piBinders.1.length dom d with
  | none => simp [ho]
  | some q =>
    obtain ⟨fvs, concl⟩ := q
    simp only [ho, Option.bind_eq_bind, Option.bind_some]
    cases hg : concl.getAppFn with
    | fvar p t =>
      simp only [fvarHeadP, hg, Option.bind_some]
      cases hc : ConLeche.classOfMotiveVar nP motPos p with
      | none => rfl
      | some c =>
        simp only [Option.bind_some]
        cases hl : concl.getAppArgs.getLast? with
        | none => rfl
        | some last =>
          simp only [Option.bind_some]
          cases hlg : last.getAppFn with
          | const C us =>
            simp only [pure, Option.some.injEq, ConLeche.ClassSlot.minor.injEq, true_and]
            apply range_filterMap
            intro q _
            generalize fvs.getD q default = x
            unfold ihP fvarHeadP
            split
            · rename_i p' t' hx
              simp only [hx, Option.bind_some]
              cases ConLeche.classOfMotiveVar nP motPos p' with
              | none => rfl
              | some tt =>
                simp only [Option.bind_some]
                cases x.fvarTypeD.piResult.getAppArgs.getLast? with
                | none => rfl
                | some a =>
                  simp only [Option.bind_some]
                  split <;> simp_all
            · rename_i hx
              split
              · rename_i p' t' hx'
                exact absurd hx' (hx p' t')
              · rfl
          | _ => rfl
    | _ => simp [fvarHeadP, hg]

theorem filterMapM_run {β : Type} {f : Handle → AM σ (Option β)} {g : Expr → Option β}
    (hf : ∀ x xP s s' o, StateOK s → Store.decodeE (IndCtx.store s) x = some xP → f x s = .ok (o, s') →
      PStep s s' ∧ o = g xP) :
    ∀ (xs : List Handle) (xsP : List Expr) (s s' : σ) (r : List β), StateOK s →
      denoteEList (IndCtx.store s) xs = some xsP → xs.filterMapM f s = .ok (r, s') →
      PStep s s' ∧ r = xsP.filterMap g := by
  intro xs
  induction xs with
  | nil =>
    intro xsP s s' r hok hd hrun
    simp only [denoteEList, Option.some.injEq] at hd
    subst hd
    rw [List.filterMapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons a as ih =>
    intro xsP s s' r hok hd hrun
    simp only [denoteEList] at hd
    cases ha : Store.decodeE (IndCtx.store s) a with
    | none => rw [ha] at hd; simp at hd
    | some aP =>
    cases has : denoteEList (IndCtx.store s) as with
    | none => rw [ha, has] at hd; simp at hd
    | some asP =>
    rw [ha, has] at hd
    obtain rfl := Option.some.inj hd
    rw [List.filterMapM_cons] at hrun
    obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, rfl⟩ := hf a aP s s₁ o hok ha h1
    have has' := denoteEList_ext_cr' p1.ext _ _ has
    cases hg : g aP with
    | none =>
      rw [hg] at h2
      obtain ⟨p2, rfl⟩ := ih asP s₁ s' r p1.ok has' h2
      exact ⟨p1.trans p2, by simp [hg]⟩
    | some b =>
      rw [hg] at h2
      obtain ⟨rs, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨p2, rfl⟩ := ih asP s₁ s₂ rs p1.ok has' h3
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
      exact ⟨p1.trans p2, by simp [hg]⟩

theorem filterMapM_ro_cr' {β : Type} {f : Handle → AM σ (Option β)} {g : Expr → Option β}
    (hf : ∀ x xP s s' o, StateOK s → Store.decodeE (IndCtx.store s) x = some xP →
      f x s = .ok (o, s') → s' = s ∧ o = g xP) :
    ∀ (xs : List Handle) (xsP : List Expr) (s s' : σ) (r : List β), StateOK s →
      denoteEList (IndCtx.store s) xs = some xsP → xs.filterMapM f s = .ok (r, s') →
      s' = s ∧ r = xsP.filterMap g := by
  intro xs
  induction xs with
  | nil =>
    intro xsP s s' r hok hd hrun
    simp only [denoteEList, Option.some.injEq] at hd
    subst hd
    rw [List.filterMapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, rfl⟩
  | cons a as ih =>
    intro xsP s s' r hok hd hrun
    simp only [denoteEList] at hd
    cases ha : Store.decodeE (IndCtx.store s) a with
    | none => rw [ha] at hd; simp at hd
    | some aP =>
    cases has : denoteEList (IndCtx.store s) as with
    | none => rw [ha, has] at hd; simp at hd
    | some asP =>
    rw [ha, has] at hd
    obtain rfl := Option.some.inj hd
    rw [List.filterMapM_cons] at hrun
    obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨hs1, rfl⟩ := hf a aP s s₁ o hok ha h1
    subst hs1
    cases hg : g aP with
    | none =>
      rw [hg] at h2
      obtain ⟨hs2, rfl⟩ := ih asP _ s' r hok has h2
      exact ⟨hs2, by simp [hg]⟩
    | some b =>
      rw [hg] at h2
      obtain ⟨rs, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨hs2, rfl⟩ := ih asP _ s₂ rs hok has h3
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
      exact ⟨hs2, by simp [hg]⟩

theorem classReadMinor_aux_cr' (nP : Nat) (motPos : List Nat) (d : Nat) (dom : Handle)
    (domP : Expr) (hm : ∀ m ∈ motPos, nP + m < 2 ^ 29) {s₀ s' : σ} {r : Option Ind.ClassSlot} (hok : StateOK s₀)
    (hd : Store.decodeE (IndCtx.store s₀) dom = some domP)
    (hrun : Ind.classReadMinor nP motPos d dom s₀ = .ok (r, s')) :
    KStep_cr' s₀ s' ∧ ROp (fun q st r => dSlot st r = some q)
      (ConLeche.classReadMinor nP motPos d domP) (IndCtx.store s') r := by
  rw [classReadMinor_eq]
  unfold classReadMinorP
  simp only [Ind.classReadMinor] at hrun
  obtain ⟨⟨bs, e⟩, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hbs, -⟩ := piBinders_run_cr' _ hok hd h1
  try dsimp only at h2
  rw [denoteEList_length_cr' hbs] at h2
  obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨p3, ho⟩ := openPisAtFvarsF_run_cr' hok hd h3
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    refine ⟨p3, ?_⟩
    have hn := (Option.some.inj ho).symm
    simp [ROp, hn]
  | some q =>
  obtain ⟨fvs, concl⟩ := q
  obtain ⟨fvsP, conclP, hq, hfvs, hconcl⟩ := denoteOpen_some_inv_cr' ho
  rw [hq]
  simp only [Option.bind_some]
  dsimp only at h4
  obtain ⟨hp, s₃, h5, h6⟩ := AM.bind_ok h4
  obtain ⟨rfl, hrel⟩ := fvarHead_run p3.p.ok hconcl h5
  cases hfp : fvarHeadP conclP with
  | none =>
    rw [hfp] at hrel
    cases hp with
    | some _ => exact hrel.elim
    | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
    exact ⟨p3, rfl⟩
  | some p =>
  rw [hfp] at hrel
  cases hp with
  | none => exact hrel.elim
  | some k =>
  simp only [Option.bind_some]
  dsimp only at h6
  rw [classOfMotiveVar_eq, hrel.classOf hm] at h6
  cases hc : ConLeche.classOfMotiveVar nP motPos p with
  | none =>
    rw [hc] at h6
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
    exact ⟨p3, rfl⟩
  | some c =>
  rw [hc] at h6
  simp only [Option.bind_some]
  dsimp only at h6
  obtain ⟨args, s₄, h7, h8⟩ := AM.bind_ok h6
  obtain ⟨rfl, hargs⟩ := getAppArgs_run_cr' p3.p.ok hconcl h7
  obtain ⟨hl1, hl2⟩ := denoteEList_getLast?_cr' hargs
  cases hl : args.getLast? with
  | none =>
    rw [hl] at h8
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h8
    refine ⟨p3, ?_⟩
    simp [ROp, hl1 hl]
  | some last =>
  rw [hl] at h8
  obtain ⟨lastP, hlP, hlast⟩ := hl2 last hl
  rw [hlP]
  simp only [Option.bind_some]
  dsimp only at h8
  obtain ⟨hdh, s₅, h9, h10⟩ := AM.bind_ok h8
  obtain ⟨rfl, hhd⟩ := getAppFn_run_cr' p3.p.ok hlast h9
  obtain ⟨t, s₆, h11, h12⟩ := AM.bind_ok h10
  obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_cr' h11
  by_cases htg : (tagE_cr' v == ETag.const) = true
  · rw [ite_eq_left htg] at h12
    obtain ⟨cn0, us0, rfl⟩ : ∃ a b, v = .const a b := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd htg (by simp [tagE_cr'])
    obtain ⟨o, s₇, h13, h14⟩ := AM.bind_ok h12
    obtain ⟨rfl, ho⟩ := viewConst_run_cr' h13
    rw [ho cn0 us0 hv] at h14
    obtain ⟨nm, ls, hgl, hn, -⟩ := denote_const_inv_cr' p3.p.ok.wf hv hhd
    rw [hgl]
    dsimp only at h14
    obtain ⟨ihs, s₈, h15, h16⟩ := AM.bind_ok h14
    obtain ⟨hs8, rfl⟩ := filterMapM_ro_cr' (g := ihP nP motPos d) (by
      intro x xP s s'' o hs hx hrun'
      obtain ⟨ty, t1, k1, z1⟩ := AM.bind_ok hrun'
      obtain ⟨rfl, hty⟩ := fvarTypeD_run_cr' hs hx k1
      obtain ⟨rr, t2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨rfl, hrr⟩ := piResult_run_cr' hs hty k2
      obtain ⟨o2, t3, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨rfl, hrel2⟩ := fvarHead_run hs hrr k3
      unfold ihP
      cases hf1 : fvarHeadP xP.fvarTypeD.piResult with
      | none =>
        rw [hf1] at hrel2
        cases o2 with
        | some _ => exact hrel2.elim
        | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
        exact ⟨rfl, rfl⟩
      | some p2 =>
      rw [hf1] at hrel2
      cases o2 with
      | none => exact hrel2.elim
      | some k2' =>
      simp only [Option.bind_some]
      dsimp only at z3
      rw [hrel2.classOf hm] at z3
      cases hc2 : ConLeche.classOfMotiveVar nP motPos p2 with
      | none =>
        rw [hc2] at z3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
        exact ⟨rfl, rfl⟩
      | some t =>
      rw [hc2] at z3
      simp only [Option.bind_some]
      dsimp only at z3
      obtain ⟨rargs, t4, k4, z4⟩ := AM.bind_ok z3
      obtain ⟨rfl, hra⟩ := getAppArgs_run_cr' hs hrr k4
      obtain ⟨hr1, hr2⟩ := denoteEList_getLast?_cr' hra
      cases hrl : rargs.getLast? with
      | none =>
        rw [hrl] at z4
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z4
        exact ⟨rfl, by simp [hr1 hrl]⟩
      | some a =>
      rw [hrl] at z4
      obtain ⟨aP, haP, ha⟩ := hr2 a hrl
      rw [haP]
      simp only [Option.bind_some]
      dsimp only at z4
      obtain ⟨o5, t5, k5, z5⟩ := AM.bind_ok z4
      obtain ⟨rfl, hrel5⟩ := fvarHead_run hs ha k5
      cases hf5 : fvarHeadP aP with
      | none =>
        rw [hf5] at hrel5
        cases o5 with
        | some _ => exact hrel5.elim
        | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z5
        exact ⟨rfl, rfl⟩
      | some f =>
        rw [hf5] at hrel5
        cases o5 with
        | none => exact hrel5.elim
        | some k5' =>
        obtain ⟨hlow, z5⟩ := AM.dunless_ok (AM.Never.fail _) z5
        obtain rfl : f = k5' := by
          rcases hrel5 with ⟨-, h⟩ | ⟨h, -⟩
          · exact h
          · omega
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z5
        exact ⟨rfl, rfl⟩) fvs fvsP _ _ _ p3.p.ok hfvs h15
    subst hs8
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h16
    refine ⟨p3, ?_⟩
    exact ⟨_, rfl, by simp [dSlot, hn]⟩
  · rw [ite_eq_right htg] at h12
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h12
    refine ⟨p3, ?_⟩
    show _ = none
    split
    · rename_i C us hg
      rw [hg] at hhd
      obtain ⟨nh, ush, hv', -, -, -, -⟩ := decodeE_const_inv hhd
      rw [hv] at hv'
      cases hv'
      exact absurd rfl htg
    · rfl

theorem classReadMinor_spec (nP : Nat) (motPos : List Nat) (d : Nat) (dom : Handle)
    (domP : Expr) (hm : ∀ m ∈ motPos, nP + m < 2 ^ 29) :
    PSpec σ (fun st => Store.decodeE st dom = some domP) (Ind.classReadMinor nP motPos d dom)
      (ROp (fun q st r => dSlot st r = some q) (ConLeche.classReadMinor nP motPos d domP)) := by
  intro s₀ s' r hok hd hrun
  obtain ⟨k, h⟩ := classReadMinor_aux_cr' nP motPos d dom domP hm hok hd hrun
  exact ⟨k.p, h⟩

/-! ## `ClassRead.classes`, `ClassRead.motiveSlot` -/

theorem classes_denote {st : Store} (rc : List Nat) :
    ∀ {slots : List Ind.ClassSlot} {slotsP : List ConLeche.ClassSlot},
      slots.mapM (dSlot st) = some slotsP →
      (Ind.ClassRead.classes slots).mapM (dClassKey st) =
        some (ConLeche.ClassRead.classes ⟨slotsP, rc⟩) := by
  intro slots
  simp only [Ind.ClassRead.classes, ConLeche.ClassRead.classes]
  induction slots with
  | nil =>
    intro slotsP h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | cons x xs ih =>
    intro slotsP h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hx : dSlot st x with
    | none => rw [hx] at h; simp at h
    | some y =>
    rw [hx] at h
    cases hxs : xs.mapM (dSlot st) with
    | none => rw [hxs] at h; simp at h
    | some ys =>
    rw [hxs] at h
    simp only [Option.bind_some, Option.some.injEq] at h
    subst h
    have ih' := ih hxs
    cases x with
    | motive k =>
      simp only [dSlot, Option.map_eq_some_iff] at hx
      obtain ⟨kP, hk, rfl⟩ := hx
      simp only [List.filterMap_cons, List.mapM_cons, hk, ih', Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
    | minor c n ihs =>
      simp only [dSlot, Option.map_eq_some_iff] at hx
      obtain ⟨nP, -, rfl⟩ := hx
      simpa only [List.filterMap_cons] using ih'

theorem motive_filter_eq {st : Store} {slots : List Ind.ClassSlot}
    {slotsP : List ConLeche.ClassSlot} (h : slots.mapM (dSlot st) = some slotsP)
    (pA : Option Ind.ClassSlot → Bool) (pC : Option ConLeche.ClassSlot → Bool)
    (hA : ∀ o, pA o = match o with | some (.motive _) => true | _ => false)
    (hC : ∀ o, pC o = match o with | some (.motive _) => true | _ => false) :
    (List.range slots.length).filter (fun s => pA slots[s]?) =
      (List.range slotsP.length).filter (fun s => pC slotsP[s]?) := by
  rw [ConLeche.option_mapM_length h]
  apply List.filter_congr
  intro j _
  have hj := mapM_option_getElem?_cr' (st := st) h j
  rw [hA, hC]
  cases hs : slots[j]? with
  | none =>
    rw [hs] at hj
    simp only [ROp] at hj
    rw [hj]
  | some x =>
    rw [hs] at hj
    obtain ⟨y, hy, hxy⟩ := hj
    rw [hy]
    cases x with
    | motive k =>
      simp only [dSlot, Option.map_eq_some_iff] at hxy
      obtain ⟨_, _, rfl⟩ := hxy
      rfl
    | minor c n ihs =>
      simp only [dSlot, Option.map_eq_some_iff] at hxy
      obtain ⟨_, _, rfl⟩ := hxy
      rfl

theorem motiveSlot_eq {st : Store} {slots : List Ind.ClassSlot}
    {slotsP : List ConLeche.ClassSlot} (rc : List Nat)
    (h : slots.mapM (dSlot st) = some slotsP) (c : Nat) :
    Ind.ClassRead.motiveSlot slots c = ConLeche.ClassRead.motiveSlot ⟨slotsP, rc⟩ c := by
  simp only [Ind.ClassRead.motiveSlot, ConLeche.ClassRead.motiveSlot]
  congr 1
  exact motive_filter_eq h (fun o => match o with | some (.motive _) => true | _ => false)
    (fun o => match o with | some (.motive _) => true | _ => false)
    (fun _ => rfl) (fun _ => rfl)

/-! ## `classNPcOf` -/

theorem memberNames_denote {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    (h : dShape st p = some pP) :
    denoteNList st p.memberNames = some pP.memberNames ∧ pP.nP = p.nP := by
  simp only [dShape, Option.bind_eq_bind] at h
  cases h1 : p.members.mapM (dMember st) with
  | none => rw [h1] at h; exact nomatch h
  | some ms =>
  rw [h1] at h
  simp only [Option.bind_some] at h
  cases h2 : p.recs.mapM (dRec st) with
  | none => rw [h2] at h; exact nomatch h
  | some rs =>
  rw [h2] at h
  simp only [Option.bind_some] at h
  cases h3 : Store.decodeN st p.elim with
  | none => rw [h3] at h; exact nomatch h
  | some el =>
  rw [h3] at h
  simp only [Option.bind_some] at h
  cases h4 : Store.decodeL st p.resSort with
  | none => rw [h4] at h; exact nomatch h
  | some so =>
  rw [h4] at h
  simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h
  subst h
  refine ⟨?_, rfl⟩
  simp only [Ind.BlockShape.memberNames, ConLeche.BlockShape.memberNames]
  clear h2 h3 h4
  generalize p.members = xs at h1
  induction xs generalizing ms with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h1
    subst h1; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h1
    cases hx : dMember st x with
    | none => rw [hx] at h1; simp at h1
    | some y =>
    rw [hx] at h1
    cases hxs : xs.mapM (dMember st) with
    | none => rw [hxs] at h1; simp at h1
    | some ys =>
    rw [hxs] at h1
    simp only [Option.bind_some, Option.some.injEq] at h1
    subst h1
    simp only [dMember, Option.bind_eq_bind] at hx
    cases hcv : Store.decCV st x.cvT with
    | none => rw [hcv] at hx; simp at hx
    | some cv =>
    rw [hcv] at hx
    simp only [Option.bind_some] at hx
    cases hdv : Store.decCV st x.declared with
    | none => rw [hdv] at hx; simp at hx
    | some dv =>
    rw [hdv] at hx
    simp only [Option.bind_some] at hx
    cases hcs : dCtors st x.ctors with
    | none => rw [hcs] at hx; simp at hx
    | some cs =>
    rw [hcs] at hx
    simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hx
    subst hx
    simp only [List.map_cons, denoteNList, denoteCV_name_cr' hcv, ih ys hxs]

theorem classNPcOf_aux_cr' {env : Env} {fe : EnvV} {st₀ : Store} {s : σ} {p : Ind.BlockShape}
    {pP : ConLeche.BlockShape} {i : Handle} {I : ConLeche.Name} (hok : StateOK s)
    (hfe : EnvOKV st₀ fe env) (hg : Kept.Grows st₀ (IndCtx.store s))
    (hp : dShape (IndCtx.store s) p = some pP) (hi0 : Store.decodeN st₀ i = some I) :
    Ind.classNPcOf p fe i s = .ok (ConLeche.classNPcOf pP (mkFEnv env) I, s) := by
  have hi : Store.decodeN (IndCtx.store s) i = some I := decodeN_ext hg.ext hi0
  obtain ⟨hmn, hnP⟩ := memberNames_denote hp
  have hc := contains_handle_eq_cr' hok.wf hi hmn
  unfold Ind.classNPcOf ConLeche.classNPcOf
  rw [hc, mkFEnv_find?]
  by_cases hm : pP.memberNames.contains I = true
  · (simp only [hm, ↓reduceIte, hnP]) <;> rfl
  · simp only [Bool.not_eq_true] at hm
    simp only [hm, Bool.false_eq_true, ↓reduceIte]
    have e1 : ∀ {β : Type} (f : Option CInfoH → AM σ β),
        (EnvV.find? fe i >>= f) s = f (EnvV.findV (IndCtx.store s) fe i) s := fun _ => rfl
    rw [e1, EnvV.findV_eq hg.decl fe i]
    have hdec : ∀ c, EnvV.findV st₀ fe i = some c → (st₀.decCI c).isSome :=
      fun c hc => findV_dec_cr' hfe.decode hc
    have hfind := hfe.find i I hi0
    revert hdec hfind
    generalize EnvV.findV st₀ fe i = o
    intro hdec hfind
    rw [← hfind]
    rcases o with _ | c
    · rfl
    · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hdec c rfl)
      rw [Option.bind_some, hci]
      cases c <;> simp only [Store.decCI, Store.decCaps, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hci
      all_goals first
        | (obtain ⟨_, _, rfl⟩ := hci; rfl)
        | (obtain ⟨_, _, _, _, rfl⟩ := hci; rfl)
        | (obtain ⟨_, _, _, ⟨_, _, _, _, rfl⟩, rfl⟩ := hci; rfl)

theorem classNPcOf_eq {env : Env} {fe : EnvV} {s : σ} {p : Ind.BlockShape}
    {pP : ConLeche.BlockShape} {i : Handle} {I : ConLeche.Name} (hok : StateOK s)
    (hfe : IFEnvOK env fe s) (hp : dShape (IndCtx.store s) p = some pP)
    (hi : Store.decodeN (IndCtx.store s) i = some I) :
    Ind.classNPcOf p fe i s = .ok (ConLeche.classNPcOf pP (mkFEnv env) I, s) := by
  exact classNPcOf_aux_cr' hok hfe.view (Kept.Grows.refl _) hp hi

/-! ## `classReadSlot` -/

def slotP (nPc : ConLeche.Name → Nat) (np : Nat) (motPos : List Nat) (d : Nat)
    (dom : Expr) : Option ConLeche.ClassSlot :=
  match dom.piResult with
  | .sort _ => do
    let (bs, _) := dom.piBinders
    let mdom ← bs.getLast?
    let .const I us := mdom.getAppFn | none
    pure (ConLeche.ClassSlot.motive ⟨I, us, mdom.getAppArgs.take (nPc I)⟩)
  | _ => ConLeche.classReadMinor np motPos d dom

def motPosP (motPos : List Nat) (d np : Nat) : ConLeche.ClassSlot → List Nat
  | .motive _ => motPos ++ [d - np]
  | _ => motPos

theorem classReadSlots_succ (nPc : ConLeche.Name → Nat) (np n : Nat) (motPos : List Nat)
    (d : Nat) (dom body : Expr) :
    ConLeche.classReadSlots nPc np (n + 1) motPos d (.forallE dom body) =
      (slotP nPc np motPos d dom).bind fun slot =>
        (ConLeche.classReadSlots nPc np n (motPosP motPos d np slot) (d + 1)
          (body.instantiate1 (.fvar d dom))).bind fun rest => some (slot :: rest) := by
  rw [ConLeche.classReadSlots]
  unfold slotP
  split
  · rename_i hu
    rw [hu]
    obtain ⟨bs, e⟩ := dom.piBinders
    dsimp only
    cases bs.getLast? with
    | none => rfl
    | some mdom =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases mdom.getAppFn <;> rfl
  · rename_i hu
    split
    · rename_i hu'; exact absurd hu' (hu _)
    · rfl

theorem classReadSlot_aux_cr' (p : Ind.BlockShape) (pP : ConLeche.BlockShape) (env : Env)
    (fe : EnvV) (np : Nat) (motPos : List Nat) (d : Nat) (dom : Handle) (domP : Expr)
    (hm : ∀ m ∈ motPos, np + m < 2 ^ 29) {st₀ : Store} {s₀ s' : σ} {r : Option Ind.ClassSlot} (hok : StateOK s₀)
    (hfe : EnvOKV st₀ fe env) (hg : Kept.Grows st₀ (IndCtx.store s₀))
    (hsh : dShape (IndCtx.store s₀) p = some pP)
    (hd : Store.decodeE (IndCtx.store s₀) dom = some domP) (hna : NamesAt_cr' st₀ domP)
    (hrun : Ind.classReadSlot p fe np motPos d dom s₀ = .ok (r, s')) :
    KStep_cr' s₀ s' ∧ ROp (fun q st r => dSlot st r = some q)
      (slotP (ConLeche.classNPcOf pP (mkFEnv env)) np motPos d domP) (IndCtx.store s') r := by
  simp only [Ind.classReadSlot] at hrun
  obtain ⟨rr, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hrr⟩ := piResult_run_cr' hok hd h1
  obtain ⟨t, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_cr' h3
  by_cases htg : (tagE_cr' v == ETag.sort) = true
  · rw [ite_eq_left htg] at h4
    obtain ⟨uh, rfl⟩ : ∃ u, v = .sort u := by cases v <;> simp_all [tagE_cr']
    obtain ⟨u, hu⟩ := denote_sort_inv_cr' hok.wf hv hrr
    unfold slotP
    rw [hu]
    simp only
    obtain ⟨⟨bs, e⟩, s₃, h5, h6⟩ := AM.bind_ok h4
    obtain ⟨rfl, hbs, -⟩ := piBinders_run_cr' _ hok hd h5
    obtain ⟨hl1, hl2⟩ := denoteEList_getLast?_cr' hbs
    dsimp only at h6
    cases hl : bs.getLast? with
    | none =>
      rw [hl] at h6
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
      refine ⟨KStep_cr'.refl hok, ?_⟩
      simp [ROp, hl1 hl]
    | some mdom =>
    rw [hl] at h6
    obtain ⟨mdomP, hlP, hmd⟩ := hl2 mdom hl
    have hnm : NamesAt_cr' st₀ mdomP :=
      NamesAt_cr'.piBinders hna mdomP (List.mem_of_getLast? hlP)
    rw [hlP]
    simp only [Option.bind_eq_bind, Option.bind_some]
    dsimp only at h6
    obtain ⟨hdh, s₄, h7, h8⟩ := AM.bind_ok h6
    obtain ⟨rfl, hhd⟩ := getAppFn_run_cr' hok hmd h7
    obtain ⟨t2, s₅, h9, h10⟩ := AM.bind_ok h8
    obtain ⟨rfl, v2, hv2, rfl⟩ := tagOf_run_cr' h9
    by_cases htc : (tagE_cr' v2 == ETag.const) = true
    · rw [ite_eq_left htc] at h10
      obtain ⟨cn, us, rfl⟩ : ∃ a b, v2 = .const a b := by cases v2 <;> simp_all [tagE_cr']
      obtain ⟨o, s₆, h11, h12⟩ := AM.bind_ok h10
      obtain ⟨rfl, ho⟩ := viewConst_run_cr' h11
      rw [ho cn us hv2] at h12
      obtain ⟨nm, ls, hgl, hn, hls⟩ := denote_const_inv_cr' hok.wf hv2 hhd
      have hnc : ∃ h₀, st₀.decodeN h₀ = some nm := by
        have hx := NamesAt_cr'.getAppFn hnm
        rw [hgl] at hx
        exact hx
      obtain ⟨h₀, hh₀⟩ := hnc
      have hi0 : Store.decodeN st₀ cn = some nm := by
        rw [decodeN_inj hok.wf hn (decodeN_ext hg.ext hh₀)]
        exact hh₀
      rw [hgl]
      dsimp only at h12
      obtain ⟨args, s₇, h13, h14⟩ := AM.bind_ok h12
      obtain ⟨rfl, hargs⟩ := getAppArgs_run_cr' hok hmd h13
      obtain ⟨k, s₈, h15, h16⟩ := AM.bind_ok h14
      rw [classNPcOf_aux_cr' hok hfe hg hsh hi0] at h15
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h15)
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h16
      refine ⟨KStep_cr'.refl hok, ?_⟩
      refine ⟨_, rfl, ?_⟩
      simp [dSlot, dClassKey, hn, hls, denoteEList_take_cr' hargs]
    · rw [ite_eq_right htc] at h10
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h10
      refine ⟨KStep_cr'.refl hok, ?_⟩
      show _ = none
      split
      · rename_i C us hg'
        rw [hg'] at hhd
        obtain ⟨nh, ush, hv', -, -, -, -⟩ := decodeE_const_inv hhd
        rw [hv2] at hv'
        cases hv'
        exact absurd rfl htc
      · rfl
  · rw [ite_eq_right htg] at h4
    have hns : ∀ u, domP.piResult ≠ .sort u := by
      intro u hu
      rw [hu] at hrr
      obtain ⟨uh, hv', -, -⟩ := decodeE_sort_inv hrr
      rw [hv] at hv'
      cases hv'
      exact htg rfl
    have e : slotP (ConLeche.classNPcOf pP (mkFEnv env)) np motPos d domP =
        ConLeche.classReadMinor np motPos d domP := by
      unfold slotP
      split
      · rename_i u hu; exact absurd hu (hns u)
      · rfl
    rw [e]
    exact classReadMinor_aux_cr' np motPos d dom domP hm hok hd h4

theorem classReadSlot_spec (p : Ind.BlockShape) (pP : ConLeche.BlockShape) (env : Env)
    (fe : EnvV) (np : Nat) (motPos : List Nat) (d : Nat) (dom : Handle) (domP : Expr)
    (hm : ∀ m ∈ motPos, np + m < 2 ^ 29) :
    PSpec σ (fun st => dShape st p = some pP ∧ IFEnvOKS env fe st ∧ Store.decodeE st dom = some domP)
      (Ind.classReadSlot p fe np motPos d dom)
      (ROp (fun q st r => dSlot st r = some q)
        (slotP (ConLeche.classNPcOf pP (mkFEnv env)) np motPos d domP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hsh, hfe, hd⟩ := hp
  obtain ⟨k, h⟩ := classReadSlot_aux_cr' p pP env fe np motPos d dom domP hm (st₀ := IndCtx.store s₀)
    hok hfe (Kept.Grows.refl _) hsh hd (namesAt_of_decode_cr' hd) hrun
  exact ⟨k.p, h⟩

/-! ## `classReadSlots` -/

theorem motPos_step {st : Store} {slot : Ind.ClassSlot} {q : ConLeche.ClassSlot}
    (h : dSlot st slot = some q) (motPos : List Nat) (d np : Nat) :
    (match (generalizing := false) slot with
      | .motive _ => motPos ++ [d - np]
      | .minor _ _ _ => motPos) = motPosP motPos d np q := by
  cases slot with
  | motive k =>
    simp only [dSlot, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl
  | minor c n ihs =>
    simp only [dSlot, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl

theorem classReadSlots_aux_cr' (p : Ind.BlockShape) (pP : ConLeche.BlockShape) (env : Env)
    (fe : EnvV) (np : Nat) {st₀ : Store} (hfe : EnvOKV st₀ fe env) :
    ∀ (n : Nat) (motPos : List Nat) (d : Nat) (e : Handle) (eP : Expr) (s₀ s' : σ)
      (r : Option (List Ind.ClassSlot)), (∀ m ∈ motPos, np + m < 2 ^ 29) → np ≤ d → StateOK s₀ → Kept.Grows st₀ (IndCtx.store s₀) →
      dShape (IndCtx.store s₀) p = some pP → Store.decodeE (IndCtx.store s₀) e = some eP →
      NamesAt_cr' st₀ eP → Ind.classReadSlots p fe np n motPos d e s₀ = .ok (r, s') →
      KStep_cr' s₀ s' ∧ ROp (fun q st r => r.mapM (dSlot st) = some q)
        (ConLeche.classReadSlots (ConLeche.classNPcOf pP (mkFEnv env)) np n motPos d eP)
        (IndCtx.store s') r ∧ ∀ l, r = some l → l ≠ [] → d + l.length ≤ 2 ^ 29 := by
  intro n
  induction n with
  | zero =>
    intro motPos d e eP s₀ s' r _ _ hok _ _ _ _ hrun
    simp only [Ind.classReadSlots] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨KStep_cr'.refl hok, ⟨[], by simp [ConLeche.classReadSlots], rfl⟩, fun l hl h => absurd (Option.some.inj hl).symm h⟩
  | succ n ih =>
    intro motPos d e eP s₀ s' r hm hnd hok hg hsh hd hna hrun
    simp only [Ind.classReadSlots] at hrun
    obtain ⟨t, s₁, h0, h1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_cr' h0
    by_cases htg : (tagE_cr' v == ETag.forallE) = true
    · rw [ite_eq_left htg] at h1
      obtain ⟨dom, body, rfl⟩ : ∃ a b, v = .forallE a b := by cases v <;> simp_all [tagE_cr']
      obtain ⟨o, s₂, h2, h3⟩ := AM.bind_ok h1
      obtain ⟨rfl, ho⟩ := viewBind_run_cr' h2
      rw [ho dom body hv] at h3
      obtain ⟨domP, bodyP, rfl, hdd, hbd⟩ := denote_forallE_inv_cr' hok.wf hv hd
      rw [classReadSlots_succ]
      dsimp only at h3
      obtain ⟨os, s₃, h4, h5⟩ := AM.bind_ok h3
      obtain ⟨p4, hos⟩ := classReadSlot_aux_cr' p pP env fe np motPos d dom domP hm hok hfe hg hsh
        hdd hna.1 h4
      cases os with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h5
        refine ⟨p4, ?_, fun _ h => nomatch h⟩
        simp only [ROp] at hos
        simp [ROp, hos]
      | some slot =>
      obtain ⟨q, hq, hsl⟩ := hos
      rw [hq]
      simp only [Option.bind_some]
      dsimp only at h5
      have hmp := motPos_step hsl motPos d np
      obtain ⟨mp, rfl, h5⟩ : ∃ mp, motPosP motPos d np q = mp ∧
          (internFVarE d dom >>= fun fv => instantiate1Fast coreWalkFuel body fv 0 >>= fun b2 =>
            Ind.classReadSlots p fe np n mp (d + 1) b2 >>= fun o =>
            match o with
            | none => pure none
            | some rest => pure (some (slot :: rest))) s₃ = .ok (r, s') := by
        cases slot <;> exact ⟨_, hmp.symm, h5⟩
      obtain ⟨fv, s₄, h6, h7⟩ := AM.bind_ok h5
      have hd29 := (internFVarE_inv h6).1
      have hm' : ∀ m ∈ motPosP motPos d np q, np + m < 2 ^ 29 := by
        intro m hmem
        cases q with
        | motive k =>
          simp only [motPosP, List.mem_append, List.mem_singleton] at hmem
          rcases hmem with h | rfl
          · exact hm m h
          · omega
        | minor c n ihs => exact hm m hmem
      obtain ⟨p6, hfv⟩ := internFVarE_run_cr' p4.p.ok (decodeE_ext p4.p.ext hdd) h6
      obtain ⟨b2, s₅, h8, h9⟩ := AM.bind_ok h7
      have hb3 : Store.decodeE (IndCtx.store s₄) body = some bodyP :=
        decodeE_ext (p4.p.ext.trans p6.p.ext) hbd
      obtain ⟨p8, hb2⟩ := instantiate1Fast_run_cr' p6.p.ok hb3 hfv h8
      have p48 := p4.trans (p6.trans p8)
      obtain ⟨o2, s₆, h10, h11⟩ := AM.bind_ok h9
      have hna2 : NamesAt_cr' st₀ (bodyP.instantiate1 (.fvar d domP) 0) :=
        NamesAt_cr'.instantiate1 (v := .fvar d domP) hna.1 bodyP 0 hna.2
      obtain ⟨p10, ho2, hlow⟩ := ih (motPosP motPos d np q) (d + 1) b2 _ _ _ _ hm' (by omega) p8.p.ok (hg.trans p48.g)
        (dShape_ext_cr' p48.p.ext _ _ hsh) hb2 hna2 h10
      cases o2 with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h11
        refine ⟨p48.trans p10, ?_, fun _ h => nomatch h⟩
        simp only [ROp] at ho2
        simp [ROp, ho2]
      | some rest =>
      obtain ⟨qs, hqs, hrest⟩ := ho2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h11
      refine ⟨p48.trans p10, ?_, fun l hl _ => ?_⟩
      rotate_left
      · obtain rfl := Option.some.inj hl
        simp only [List.length_cons]
        rcases Nat.eq_zero_or_pos rest.length with h0 | h0
        · omega
        · have := hlow rest rfl (List.ne_nil_of_length_pos h0)
          omega
      refine ⟨q :: qs, by rw [hqs]; rfl, ?_⟩
      simp only [List.mapM_cons, dSlot_ext (p6.p.ext.trans (p8.p.ext.trans p10.p.ext)) _ _ hsl,
        hrest, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    · rw [ite_eq_right htg] at h1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h1
      refine ⟨KStep_cr'.refl hok, ?_, fun _ h => nomatch h⟩
      show _ = none
      cases eP with
      | forallE a b =>
        obtain ⟨ty, b', hv', -, -, -, -⟩ := decodeE_forallE_inv hd
        rw [hv] at hv'
        cases hv'
        exact absurd rfl htg
      | _ => simp [ConLeche.classReadSlots]

theorem classReadSlots_spec (p : Ind.BlockShape) (pP : ConLeche.BlockShape) (env : Env)
    (fe : EnvV) (np : Nat) :
    ∀ (n : Nat) (motPos : List Nat) (d : Nat) (e : Handle) (eP : Expr),
    (∀ m ∈ motPos, np + m < 2 ^ 29) → np ≤ d → PSpec σ (fun st => dShape st p = some pP ∧ IFEnvOKS env fe st ∧ Store.decodeE st e = some eP)
      (Ind.classReadSlots p fe np n motPos d e)
      (ROp (fun q st r => r.mapM (dSlot st) = some q)
        (ConLeche.classReadSlots (ConLeche.classNPcOf pP (mkFEnv env)) np n motPos d eP)) := by
  intro n motPos d e eP hm hnd s₀ s' r hok hp hrun
  obtain ⟨hsh, hfe, hd⟩ := hp
  obtain ⟨k, h, -⟩ := classReadSlots_aux_cr' p pP env fe np (st₀ := IndCtx.store s₀) hfe n motPos d e eP
    s₀ s' r hm hnd hok (Kept.Grows.refl _) hsh hd (namesAt_of_decode_cr' hd) hrun
  exact ⟨k.p, h⟩

/-! ## `classReadRecCls` -/

def recClsP (nP : Nat) (motPos : List Nat) (rc : ConLeche.RecShape) : Option Nat :=
  (ConLeche.openPisAtFvars (rc.mI + 1) rc.cvR.type 0).bind fun (_, concl) =>
    (fvarHeadP concl).bind fun p => ConLeche.classOfMotiveVar nP motPos p

theorem classReadRecCls_spec (nP : Nat) (motPos : List Nat) (hm : ∀ m ∈ motPos, nP + m < 2 ^ 29) :
    ∀ (recs : List Ind.RecShape) (recsP : List ConLeche.RecShape),
    PSpec σ (fun st => recs.mapM (dRec st) = some recsP)
      (Ind.classReadRecCls nP motPos recs) (RV (recsP.mapM (recClsP nP motPos))) := by
  intro recs
  induction recs with
  | nil =>
    intro recsP s₀ s' r hok hp hrun
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hp
    subst hp
    simp only [Ind.classReadRecCls] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons rc rest ih =>
    intro recsP s₀ s' r hok hp hrun
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hp
    cases hx : dRec (IndCtx.store s₀) rc with
    | none => rw [hx] at hp; simp at hp
    | some rcP =>
    rw [hx] at hp
    cases hxs : rest.mapM (dRec (IndCtx.store s₀)) with
    | none => rw [hxs] at hp; simp at hp
    | some restP =>
    rw [hxs] at hp
    simp only [Option.bind_some, Option.some.injEq] at hp
    subst hp
    obtain ⟨hcv, -, hmI, -, -⟩ := dRec_inv_cr' hx
    have hty := denoteCV_type_cr' hcv
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
    simp only [Ind.classReadRecCls] at hrun
    replace hrun := AM.bind_ok hrun
    obtain ⟨m1, s₀', hm1, hrun⟩ := hrun
    obtain ⟨rfl, rfl⟩ := addWord_run_cr' hm1
    obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1k, ho⟩ := openPisAtFvarsF_run_cr' hok hty h1
    have p1 := p1k.p
    rw [hmI] at ho
    cases o with
    | none =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      refine ⟨p1, ?_⟩
      have hn := (Option.some.inj ho).symm
      simp [RV, recClsP, hn]
    | some q =>
    obtain ⟨fvs, concl⟩ := q
    obtain ⟨fvsP, conclP, hq, -, hconcl⟩ := denoteOpen_some_inv_cr' ho
    dsimp only at h2
    obtain ⟨hp, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨rfl, hrel⟩ := fvarHead_run p1.ok hconcl h3
    have hrc : recClsP nP motPos rcP = (fvarHeadP conclP).bind fun p =>
        ConLeche.classOfMotiveVar nP motPos p := by
      simp [recClsP, hq]
    rw [hrc]
    cases hfp : fvarHeadP conclP with
    | none =>
      rw [hfp] at hrel
      cases hp with
      | some _ => exact hrel.elim
      | none =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
      exact ⟨p1, by simp [RV]⟩
    | some p =>
    rw [hfp] at hrel
    cases hp with
    | none => exact hrel.elim
    | some k =>
    dsimp only at h4
    rw [classOfMotiveVar_eq, hrel.classOf hm] at h4
    simp only [Option.bind_some]
    cases hc : ConLeche.classOfMotiveVar nP motPos p with
    | none =>
      rw [hc] at h4
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
      exact ⟨p1, by simp [RV]⟩
    | some c =>
    rw [hc] at h4
    dsimp only at h4
    obtain ⟨o2, s₃, h5, h6⟩ := AM.bind_ok h4
    obtain ⟨p5, ho2⟩ := ih restP _ _ _ p1.ok (DExt.list_cr' dRec_ext_cr' p1.ext _ _ hxs) h5
    simp only [RV] at ho2
    subst ho2
    simp only [Option.bind_some]
    cases hrs : restP.mapM (recClsP nP motPos) with
    | none =>
      rw [hrs] at h6
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
      exact ⟨p1.trans p5, by simp [RV]⟩
    | some cs =>
      rw [hrs] at h6
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
      exact ⟨p1.trans p5, by simp [RV]⟩

/-! ## The headline: `classRead` -/

theorem classRead_spec (p : Ind.BlockShape) (pP : ConLeche.BlockShape) (env : Env)
    (fe : EnvV) (nP : Nat) (recs : List Ind.RecShape) (recsP : List ConLeche.RecShape) :
    PSpec σ (fun st => dShape st p = some pP ∧ IFEnvOKS env fe st ∧
        recs.mapM (dRec st) = some recsP)
      (Ind.classRead p fe nP recs)
      (ROp (fun q st r => dClassRead st r = some q)
        (ConLeche.classRead nP (ConLeche.classNPcOf pP (mkFEnv env)) recsP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hsh, hfe, hrecs⟩ := hp
  unfold ConLeche.classRead
  simp only [Ind.classRead] at hrun
  cases recs with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hrecs
    subst hrecs
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons rc0 rest =>
  have hrecs' := hrecs
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hrecs'
  cases hx : dRec (IndCtx.store s₀) rc0 with
  | none => rw [hx] at hrecs'; simp at hrecs'
  | some rc0P =>
  rw [hx] at hrecs'
  cases hxs : rest.mapM (dRec (IndCtx.store s₀)) with
  | none => rw [hxs] at hrecs'; simp at hrecs'
  | some restP =>
  rw [hxs] at hrecs'
  simp only [Option.bind_some, Option.some.injEq] at hrecs'
  subst hrecs'
  obtain ⟨hcv, hrP, -, -, -⟩ := dRec_inv_cr' hx
  have hty := denoteCV_type_cr' hcv
  replace hrP := hrP.symm
  simp only [List.head?_cons, Option.bind_eq_bind, Option.bind_some]
  dsimp only at hrun
  obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, ho⟩ := openPisAtFvarsF_run_cr' hok hty h1
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    refine ⟨p1.p, ?_⟩
    have hn := (Option.some.inj ho).symm
    simp [ROp, hn]
  | some q =>
  obtain ⟨fvs, body⟩ := q
  obtain ⟨fvsP, bodyP, hq, -, hbody⟩ := denoteOpen_some_inv_cr' ho
  rw [hq]
  simp only [Option.bind_some]
  dsimp only at h2
  obtain ⟨os, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨p3, hos, hlow⟩ := classReadSlots_aux_cr' p pP env fe nP (st₀ := IndCtx.store s₀) hfe
    (rc0.rP - nP) [] nP body bodyP _ _ _ (fun _ h => nomatch h) (Nat.le_refl _) p1.p.ok p1.g (dShape_ext_cr' p1.p.ext _ _ hsh) hbody
    (NamesAt_cr'.openPisAtFvars nP hq (namesAt_of_decode_cr' hty)) h3
  rw [hrP]
  cases os with
  | none =>
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    refine ⟨p1.p.trans p3.p, ?_⟩
    simp only [ROp] at hos
    simp [ROp, hos]
  | some slots =>
  obtain ⟨slotsP, hsP, hsl⟩ := hos
  rw [hsP]
  simp only [Option.bind_some]
  dsimp only at h4
  generalize hT : List.filter _ (List.range slots.length) = mT at h4
  generalize hU : List.filter _ (List.range slotsP.length) = mU
  have hmT : mT = mU := by
    rw [← hT, ← hU]
    exact motive_filter_eq hsl (fun o => match o with | some (.motive _) => true | _ => false)
      (fun o => match o with | some (.motive _) => true | _ => false)
      (fun _ => rfl) (fun _ => rfl)
  have hm : ∀ m ∈ mT, nP + m < 2 ^ 29 := by
    intro m hmem
    rw [← hT] at hmem
    have hlt := List.mem_range.mp (List.mem_filter.mp hmem).1
    have := hlow slots rfl (List.ne_nil_of_length_pos (by omega))
    omega
  subst hmT
  rw [mapM_option_congr_cr' (g := recClsP nP mT) ?_]
  · obtain ⟨o2, s₃, h5, h6⟩ := AM.bind_ok h4
    have p13 := p1.p.trans p3.p
    obtain ⟨p5, ho2⟩ := classReadRecCls_spec nP mT hm (rc0 :: rest) (rc0P :: restP) _ _ _
      p3.p.ok (DExt.list_cr' dRec_ext_cr' p13.ext _ _ hrecs) h5
    simp only [RV] at ho2
    subst ho2
    have p15 := p13.trans p5
    cases hrc : (rc0P :: restP).mapM (recClsP nP mT) with
    | none =>
      rw [hrc] at h6
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
      exact ⟨p15, by simp [ROp]⟩
    | some cs =>
      rw [hrc] at h6
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
      refine ⟨p15, _, rfl, ?_⟩
      simp [dClassRead, DExt.list_cr' dSlot_ext p5.ext _ _ hsl]
  · intro rc
    unfold recClsP
    cases ConLeche.openPisAtFvars (rc.mI + 1) rc.cvR.type 0 with
    | none => rfl
    | some q =>
      obtain ⟨_, concl⟩ := q
      simp only [Option.bind_some, fvarHeadP]
      cases concl.getAppFn <;> rfl

end ConLecheX86.Link.Ind
