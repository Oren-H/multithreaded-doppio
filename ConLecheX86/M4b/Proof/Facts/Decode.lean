-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module

public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Lit
public import ConLecheX86.M4b.Shim
public import ConLecheX86.M1.Link
public import ConLecheX86.M3k.EnvGrow
public import Std.WP

@[expose] public section

namespace ConLecheX86.Link.Ind.Facts

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link
open Std.WP
open scoped Lean.Order

/-! ## 0. Helpers: the pure projections, the tag, the one-step denotation -/

namespace DecodeAux

/-- con-ron `EStore.viewApp`: the `app` node's two fields. -/
def viewApp (st : Store) (i : Handle) : Option (Handle × Handle) :=
  match st.viewE? i with | some (.app f a) => some (f, a) | _ => none
/-- con-ron `EStore.viewBVar`. -/
def viewBVar (st : Store) (i : Handle) : Option Nat :=
  match st.viewE? i with | some (.bvar k) => some k | _ => none
/-- con-ron `EStore.viewSort`. -/
def viewSort (st : Store) (i : Handle) : Option Handle :=
  match st.viewE? i with | some (.sort u) => some u | _ => none
/-- con-ron `EStore.viewConst`. -/
def viewConst (st : Store) (i : Handle) : Option (Handle × Handle) :=
  match st.viewE? i with | some (.const n us) => some (n, us) | _ => none
/-- con-ron `EStore.viewFVarIdx`. -/
def viewFVarIdx (st : Store) (i : Handle) : Option Nat :=
  match st.viewE? i with | some (.fvar k _) => some k | _ => none
/-- con-ron `EStore.viewFVarTy`. -/
def viewFVarTy (st : Store) (i : Handle) : Option Handle :=
  match st.viewE? i with | some (.fvar _ t) => some t | _ => none
/-- con-ron `EStore.viewBind`: a `lam` or a `forallE`. -/
def viewBind (st : Store) (i : Handle) : Option (Handle × Handle) :=
  match st.viewE? i with
  | some (.lam t b) => some (t, b)
  | some (.forallE t b) => some (t, b)
  | _ => none
/-- con-ron `EStore.viewLet`. -/
def viewLet (st : Store) (i : Handle) : Option (Handle × Handle × Handle) :=
  match st.viewE? i with | some (.letE t v b) => some (t, v, b) | _ => none
/-- con-ron `EStore.viewProj`. -/
def viewProj (st : Store) (i : Handle) : Option (Handle × Nat × Handle) :=
  match st.viewE? i with | some (.proj n k e) => some (n, k, e) | _ => none

/-- con-ron `ENodeView.tagOf`: the kind of a node (Shim's `tagOf` table). -/
def nodeTag : NodeE → ETag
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

/-- con-ron `EIdx.tag`: the kind of the node at `i` (`.lit` at a dangling handle, where Shim's `tagOf`
fails). -/
def tag (st : Store) (i : Handle) : ETag :=
  match st.viewE? i with
  | some v => nodeTag v
  | none => .lit

/-- con-ron `eBindView`: the binder node a tag names. -/
def eBindView (t : ETag) (ty b : Handle) : NodeE :=
  if t = .lam then .lam ty b else .forallE ty b

/-- con-ron `denoteEView`: a node's denotation from its children's (the right
side of M1's `decodeE_of_view`). -/
def denoteEView (st : Store) : NodeE → Option Expr
  | .bvar i => some (.bvar i)
  | .fvar idx ty => (st.decodeE ty).map (.fvar idx)
  | .sort u => (st.decodeL u).map .sort
  | .const n us => opt2 Expr.const (st.decodeN n) (st.decodeLs us)
  | .app f a => opt2 Expr.app (st.decodeE f) (st.decodeE a)
  | .lam ty b => opt2 Expr.lam (st.decodeE ty) (st.decodeE b)
  | .forallE ty b => opt2 Expr.forallE (st.decodeE ty) (st.decodeE b)
  | .letE ty w b => opt3 Expr.letE (st.decodeE ty) (st.decodeE w) (st.decodeE b)
  | .natLit n => some (.lit (.natVal n))
  | .strLit x => if x < byteMark then (st.decodeS x).map (fun s => .lit (.strVal s))
    else (st.decodeB (x - byteMark)).map (fun b => .lit (.byteArrayVal b))
  | .proj sn i e => opt2 (fun n x => Expr.proj n i x) (st.decodeN sn) (st.decodeE e)

/-- con-ron `exprBVar`. -/
def exprBVar : Expr → Nat | .bvar i => i | _ => 0
/-- con-ron `exprFVarIdx`. -/
def exprFVarIdx : Expr → Nat | .fvar k _ => k | _ => 0
/-- con-ron `exprFVarType`. -/
def exprFVarType : Expr → Expr | .fvar _ t => t | e => e
/-- con-ron `exprLit`. -/
def exprLit : Expr → Literal | .lit l => l | _ => .natVal 0

/-- **Shim's `tagOf`, as a run**: it answers the node's kind and moves nothing. -/
theorem tagOf_run {σ : Type} [IndCtx σ] {h : Handle} {s s' : σ} {t : ETag}
    (hrun : (tagOf h : AM σ ETag) s = .ok (t, s')) :
    s' = s ∧ t = tag (IndCtx.store s) h ∧ ((IndCtx.store s).viewE? h).isSome = true := by
  simp only [tagOf, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.bind, Except.pure] at hrun
  unfold tag
  cases hv : (IndCtx.store s).viewE? h with
  | none => rw [hv] at hrun; exact nomatch hrun
  | some v =>
    rw [hv] at hrun
    cases v <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
                 obtain ⟨rfl, rfl⟩ := hrun; exact ⟨rfl, rfl, rfl⟩)

/-- a temporary push conses onto the overlay. -/
theorem push_ovl (fe : EnvV) (ci : CInfoH) : (fe.push ci).ovl = ci :: fe.ovl := rfl
/-- a push keeps the well-known names. -/
theorem push_wk (fe : EnvV) (ci : CInfoH) : (fe.push ci).wk = fe.wk := rfl
/-- a pop drops the newest overlay entry. -/
theorem popTemp_ovl (fe : EnvV) (n : Handle) (prev : Option CInfoH) :
    (fe.popTemp n prev).ovl = fe.ovl.tail := rfl
/-- a pop keeps the well-known names. -/
theorem popTemp_wk (fe : EnvV) (n : Handle) (prev : Option CInfoH) :
    (fe.popTemp n prev).wk = fe.wk := rfl
/-- **a pop after a push is the view itself**. -/
theorem popTemp_push (fe : EnvV) (ci : CInfoH) (n : Handle) (prev : Option CInfoH) :
    (fe.push ci).popTemp n prev = fe := rfl

end DecodeAux

open DecodeAux (tag)

/-! ## 1. Soundness: from the triple back to a run -/

section Run

variable {σ : Type} [IndCtx σ]

theorem AM.of_run {α : Type} {prog : AM σ α} {s s' : σ} {a : α}
    {P : σ → Prop} {Q : α → σ → Prop}
    (hp : P s) (h : prog.run s = .ok (a, s'))
    (hwp : ⦃fun s => P s⦄ prog ⦃fun r s'' => Q r s''; ⊤⦄) : Q a s' := by
  have hs := hwp.le_wp s hp
  rw [Std.WP.StateT.wp_apply_eq, h, Except.wp_apply_eq, Lean.Order.pushExcept_ok] at hs
  exact hs

theorem viewL_run {h : Handle} {s s' : σ} {v : NodeL}
    (hr : (viewL h : AM σ NodeL) s = .ok (v, s')) : s' = s ∧ (IndCtx.store s).viewL? h = some v := by
  simp only [viewL, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.bind, Except.pure] at hr
  cases hv : (IndCtx.store s).viewL? h with
  | none => rw [hv] at hr; exact nomatch hr
  | some w =>
    rw [hv] at hr
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr; exact ⟨rfl, rfl⟩

end Run

/-! ## 2. Transport -/

@[grind →] theorem denote_ext {st st' : Store} {h : Handle} {e : Expr}
    (hd : st.decodeE h = some e) (hx : st.Ext st') : st'.decodeE h = some e :=
  decodeE_ext hx hd

/-- the same for a NAME handle (M1 `decodeN_ext`). -/
@[grind →] theorem denoteN_ext {st st' : Store} {c : Handle} {x : ConLeche.Name}
    (hd : st.decodeN c = some x) (hx : st.Ext st') : st'.decodeN c = some x :=
  decodeN_ext hx hd

/-- the same for a LEVEL handle (M1 `decodeL_ext`). -/
@[grind →] theorem denoteL_ext {st st' : Store} {c : Handle} {u : Level}
    (hd : st.decodeL c = some u) (hx : st.Ext st') : st'.decodeL c = some u :=
  decodeL_ext hx hd

/-- the same for a level-LIST handle (M1 `decodeLs_ext`). -/
@[grind →] theorem denoteLs_ext {st st' : Store} {c : Handle} {us : List Level}
    (hd : st.decodeLs c = some us) (hx : st.Ext st') : st'.decodeLs c = some us :=
  decodeLs_ext hx hd

/-- con-ron `nview_isSome_of_denote`, at `KidsOK`'s spelling (a decoding name child). -/
@[grind →] theorem nview_isSome_of_denote {st : Store} {c : Handle} {x : ConLeche.Name}
    (hd : st.decodeN c = some x) : (st.decodeN c).isSome = true := by
  rw [hd]; rfl

/-- con-ron `lview_isSome_of_denote`, at `KidsOK`'s spelling. -/
@[grind →] theorem lview_isSome_of_denote {st : Store} {c : Handle} {u : Level}
    (hd : st.decodeL c = some u) : (st.decodeL c).isSome = true := by
  rw [hd]; rfl

theorem DecodeAux.decodeLList_eq_mapM (st : Store) :
    ∀ hs : List Handle, st.decodeLList hs = hs.mapM st.decodeL
  | [] => rfl
  | u :: hs => by
    rw [Store.decodeLList, List.mapM_cons, DecodeAux.decodeLList_eq_mapM st hs]
    cases st.decodeL u <;> cases hs.mapM st.decodeL <;> rfl

theorem lsview_isSome_of_denote {st : Store} {c : Handle} {us : List ConLeche.Level}
    (hd : st.decodeLs c = some us) : (st.decodeLs c).isSome = true := by
  rw [hd]; rfl

/-! ## 3. The denote-inversion layer -/

theorem denoteE_view_eq {st : Store} (hwf : st.WF) {h : Handle}
    {w : NodeE} (hw : st.viewE? h = some w) :
    st.decodeE h = DecodeAux.denoteEView st w := by
  rw [decodeE_of_view hwf hw]; cases w <;> rfl

theorem denote_bvar_inv {st : Store} (hwf : st.WF) {h : Handle} {i : Nat}
    {e : Expr} (hw : st.viewE? h = some (.bvar i)) (he : st.decodeE h = some e) :
    e = .bvar i := by
  rw [denoteE_view_eq hwf hw, DecodeAux.denoteEView] at he; exact (Option.some.inj he).symm

theorem denote_fvar_inv {st : Store} (hwf : st.WF) {h : Handle} {k : Nat}
    {ty : Handle} {e : Expr} (hw : st.viewE? h = some (.fvar k ty))
    (he : st.decodeE h = some e) :
    ∃ t, e = .fvar k t ∧ st.decodeE ty = some t := by
  rw [denoteE_view_eq hwf hw, DecodeAux.denoteEView, Option.map_eq_some_iff] at he
  obtain ⟨t, ht, rfl⟩ := he; exact ⟨t, rfl, ht⟩

theorem denote_sort_inv {st : Store} (hwf : st.WF) {h : Handle} {u : Handle}
    {e : Expr} (hw : st.viewE? h = some (.sort u)) (he : st.decodeE h = some e) :
    ∃ l, e = .sort l ∧ st.decodeL u = some l := by
  rw [denoteE_view_eq hwf hw, DecodeAux.denoteEView, Option.map_eq_some_iff] at he
  obtain ⟨l, hl, rfl⟩ := he; exact ⟨l, rfl, hl⟩

theorem denote_const_inv {st : Store} (hwf : st.WF) {h : Handle} {n : Handle}
    {us : Handle} {e : Expr} (hw : st.viewE? h = some (.const n us))
    (he : st.decodeE h = some e) :
    ∃ nm ls, e = .const nm ls ∧ st.decodeN n = some nm ∧
      st.decodeLs us = some ls := by
  rw [denoteE_view_eq hwf hw, DecodeAux.denoteEView, opt2_eq_some] at he
  obtain ⟨nm, ls, hn, hl, rfl⟩ := he; exact ⟨nm, ls, rfl, hn, hl⟩

/-- con-ron's `.lit l` view at M1's `.natLit v` (`l = .natVal v`); the string node is
`DecodeAux.denote_strLit_inv`. -/
theorem denote_lit_inv {st : Store} (hwf : st.WF) {h : Handle}
    {v : Nat} {e : Expr} (hw : st.viewE? h = some (.natLit v))
    (he : st.decodeE h = some e) : e = .lit (.natVal v) := by
  rw [denoteE_view_eq hwf hw, DecodeAux.denoteEView] at he; exact (Option.some.inj he).symm

/-- `denote_lit_inv` at a node over bytes (a string or a byte array literal). -/
theorem DecodeAux.denote_strLit_inv {st : Store} {h x : Handle} {e : Expr}
    (hw : st.viewE? h = some (.strLit x)) (he : st.decodeE h = some e) :
    ∃ l, e = .lit l ∧ IsBytesLit x l := by
  obtain ⟨l, hl, rfl⟩ := decodeE_bytesLit hw he; exact ⟨l, rfl, hl⟩

theorem denote_app_inv {st : Store} (hwf : st.WF) {h f a : Handle}
    {e : Expr} (hw : st.viewE? h = some (.app f a))
    (he : st.decodeE h = some e) :
    ∃ ef ea, e = .app ef ea ∧ st.decodeE f = some ef ∧ st.decodeE a = some ea := by
  rw [denoteE_view_eq hwf hw, DecodeAux.denoteEView, opt2_eq_some] at he
  obtain ⟨x, y, hx, hy, rfl⟩ := he; exact ⟨x, y, rfl, hx, hy⟩

theorem denote_lam_inv {st : Store} (hwf : st.WF) {h ty b : Handle}
    {e : Expr} (hw : st.viewE? h = some (.lam ty b))
    (he : st.decodeE h = some e) :
    ∃ et eb, e = .lam et eb ∧ st.decodeE ty = some et ∧
      st.decodeE b = some eb := by
  rw [denoteE_view_eq hwf hw, DecodeAux.denoteEView, opt2_eq_some] at he
  obtain ⟨x, y, hx, hy, rfl⟩ := he; exact ⟨x, y, rfl, hx, hy⟩

theorem denote_forallE_inv {st : Store} (hwf : st.WF) {h ty b : Handle}
    {e : Expr} (hw : st.viewE? h = some (.forallE ty b))
    (he : st.decodeE h = some e) :
    ∃ et eb, e = .forallE et eb ∧ st.decodeE ty = some et ∧
      st.decodeE b = some eb := by
  rw [denoteE_view_eq hwf hw, DecodeAux.denoteEView, opt2_eq_some] at he
  obtain ⟨x, y, hx, hy, rfl⟩ := he; exact ⟨x, y, rfl, hx, hy⟩

theorem denote_letE_inv {st : Store} (hwf : st.WF) {h ty w b : Handle}
    {e : Expr} (hw : st.viewE? h = some (.letE ty w b))
    (he : st.decodeE h = some e) :
    ∃ et ew eb, e = .letE et ew eb ∧ st.decodeE ty = some et ∧
      st.decodeE w = some ew ∧ st.decodeE b = some eb := by
  rw [denoteE_view_eq hwf hw, DecodeAux.denoteEView, opt3_eq_some] at he
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := he; exact ⟨x, y, z, rfl, hx, hy, hz⟩

theorem denote_proj_inv {st : Store} (hwf : st.WF) {h : Handle} {n : Handle}
    {i : Nat} {sub : Handle} {e : Expr} (hw : st.viewE? h = some (.proj n i sub))
    (he : st.decodeE h = some e) :
    ∃ nm es, e = .proj nm i es ∧ st.decodeN n = some nm ∧
      st.decodeE sub = some es := by
  rw [denoteE_view_eq hwf hw, DecodeAux.denoteEView, opt2_eq_some] at he
  obtain ⟨x, y, hx, hy, rfl⟩ := he; exact ⟨x, y, rfl, hx, hy⟩

theorem denoteL_param_inv {st : Store} (hwf : st.WF) {i : Handle}
    {n : Handle} {x : Level} (hv : st.viewL? i = some (.param n))
    (hd : st.decodeL i = some x) :
    ∃ nm, x = .param nm ∧ st.decodeN n = some nm := by
  have hi := decodeL_inv hd
  cases x with
  | param nm =>
    obtain ⟨nh, hv', _, hn⟩ := hi
    rw [hv] at hv'; cases hv'; exact ⟨nm, rfl, hn⟩
  | zero => rw [hv] at hi; cases hi
  | succ u => obtain ⟨a, hv', _⟩ := hi; rw [hv] at hv'; cases hv'
  | max u w => obtain ⟨a, b, hv', _⟩ := hi; rw [hv] at hv'; cases hv'
  | imax u w => obtain ⟨a, b, hv', _⟩ := hi; rw [hv] at hv'; cases hv'

/-! ## 4. The projections' exactness -/

theorem view_of_viewBVar {st : Store} {i : Handle} {k : Nat}
    (htg : tag st i = ETag.bvar) (h : DecodeAux.viewBVar st i = some k) :
    st.viewE? i = some (.bvar k) := by
  simp only [DecodeAux.viewBVar] at h
  split at h <;> simp_all

theorem view_of_viewSort {st : Store} {i : Handle} {u : Handle}
    (htg : tag st i = ETag.sort) (h : DecodeAux.viewSort st i = some u) :
    st.viewE? i = some (.sort u) := by
  simp only [DecodeAux.viewSort] at h
  split at h <;> simp_all

theorem view_of_viewConst {st : Store} {i : Handle} {n : Handle} {us : Handle}
    (htg : tag st i = ETag.const) (h : DecodeAux.viewConst st i = some (n, us)) :
    st.viewE? i = some (.const n us) := by
  simp only [DecodeAux.viewConst] at h
  split at h <;> simp_all

theorem view_of_viewApp {st : Store} {i f a : Handle}
    (htg : tag st i = ETag.app) (h : DecodeAux.viewApp st i = some (f, a)) :
    st.viewE? i = some (.app f a) := by
  simp only [DecodeAux.viewApp] at h
  split at h <;> simp_all

theorem view_of_viewLet {st : Store} {i ty val b : Handle}
    (htg : tag st i = ETag.letE) (h : DecodeAux.viewLet st i = some (ty, val, b)) :
    st.viewE? i = some (.letE ty val b) := by
  simp only [DecodeAux.viewLet] at h
  split at h <;> simp_all

theorem view_of_viewProj {st : Store} {i : Handle} {n : Handle} {k : Nat}
    {e : Handle} (htg : tag st i = ETag.proj) (h : DecodeAux.viewProj st i = some (n, k, e)) :
    st.viewE? i = some (.proj n k e) := by
  simp only [DecodeAux.viewProj] at h
  split at h <;> simp_all

theorem view_of_viewBind {st : Store} {i ty b : Handle}
    (h : DecodeAux.viewBind st i = some (ty, b)) :
    st.viewE? i = some (DecodeAux.eBindView (tag st i) ty b) := by
  simp only [DecodeAux.viewBind] at h
  split at h <;> simp_all [DecodeAux.tag, DecodeAux.nodeTag, DecodeAux.eBindView]

theorem view_of_viewBind_lam {st : Store} {i ty b : Handle}
    (htg : tag st i = ETag.lam) (h : DecodeAux.viewBind st i = some (ty, b)) :
    st.viewE? i = some (.lam ty b) := by
  rw [view_of_viewBind h, htg]; rfl

@[grind →] theorem view_of_viewApp_tag {st : Store} {i f a : Handle}
    (htg : (tag st i == ETag.app) = true) (h : DecodeAux.viewApp st i = some (f, a)) :
    st.viewE? i = some (.app f a) :=
  view_of_viewApp (by simpa using htg) h

@[grind →] theorem view_of_viewSort_tag {st : Store} {i : Handle} {u : Handle}
    (htg : (tag st i == ETag.sort) = true) (h : DecodeAux.viewSort st i = some u) :
    st.viewE? i = some (.sort u) :=
  view_of_viewSort (by simpa using htg) h

@[grind →] theorem view_of_viewConst_tag {st : Store} {i : Handle} {n : Handle}
    {us : Handle} (htg : (tag st i == ETag.const) = true)
    (h : DecodeAux.viewConst st i = some (n, us)) : st.viewE? i = some (.const n us) :=
  view_of_viewConst (by simpa using htg) h

@[grind →] theorem view_of_viewFVar_tag {st : Store} {i : Handle} {k : Nat}
    {ty : Handle} (htg : (tag st i == ETag.fvar) = true)
    (hk : DecodeAux.viewFVarIdx st i = some k) (hty : DecodeAux.viewFVarTy st i = some ty) :
    st.viewE? i = some (.fvar k ty) := by
  simp only [DecodeAux.viewFVarIdx] at hk
  simp only [DecodeAux.viewFVarTy] at hty
  split at hk <;> simp_all

theorem Store.tagOf_of_view {st : Store} {i : Handle} {v : NodeE}
    (h : st.viewE? i = some v) : tag st i = DecodeAux.nodeTag v := by
  simp only [DecodeAux.tag, h]

/-- con-ron's own name of `Store.tagOf_of_view` (`EStore` is `Store` here). -/
theorem EStore.tagOf_of_view {st : Store} {i : Handle} {v : NodeE}
    (h : st.viewE? i = some v) : tag st i = DecodeAux.nodeTag v :=
  Store.tagOf_of_view h

theorem view_forallE_of_viewBind {st : Store} {h ty b : Handle}
    (htg : (tag st h == ETag.forallE) = true)
    (h1 : DecodeAux.viewBind st h = some (ty, b)) :
    st.viewE? h = some (.forallE ty b) := by
  have hv := view_of_viewBind h1
  have ht : tag st h = ETag.forallE := by simpa using htg
  rw [hv, ht]; rfl

theorem viewFVarTy_of_viewFVarIdx {st : Store} {i : Handle} {k : Nat}
    (h : DecodeAux.viewFVarIdx st i = some k) : ∃ ty, DecodeAux.viewFVarTy st i = some ty := by
  simp only [DecodeAux.viewFVarIdx] at h
  split at h
  · rename_i k' ty heq; exact ⟨ty, by simp [DecodeAux.viewFVarTy, heq]⟩
  · cases h

theorem eBindView_forallE (ty b : Handle) :
    DecodeAux.eBindView ETag.forallE ty b = .forallE ty b := rfl

/-! ## 4c. The record layer's decodes transport -/

theorem denoteEList_ext {st st' : Store} (hx : st.Ext st') :
    ∀ (rs : List Handle) (xs : List Expr),
      rs.mapM st.decodeE = some xs → rs.mapM st'.decodeE = some xs :=
  fun _ _ h => EnvGrow.mapM_some_mono (fun _ _ => decodeE_ext hx) h

theorem denoteNList_ext {st st' : Store} (hx : st.Ext st') :
    ∀ (hs : List Handle) (xs : List ConLeche.Name),
      hs.mapM st.decodeN = some xs → hs.mapM st'.decodeN = some xs :=
  fun _ _ h => EnvGrow.mapM_some_mono (fun _ _ => decodeN_ext hx) h

theorem denoteLList_ext {st st' : Store} (hx : st.Ext st') :
    ∀ (hs : List Handle) (xs : List Level),
      hs.mapM st.decodeL = some xs → hs.mapM st'.decodeL = some xs :=
  fun _ _ h => EnvGrow.mapM_some_mono (fun _ _ => decodeL_ext hx) h

/-- `denoteNList_ext` (one store here: the same statement). -/
theorem denoteNListE_ext {st st' : Store} (hx : st.Ext st')
    (hs : List Handle) (xs : List ConLeche.Name)
    (h : hs.mapM st.decodeN = some xs) : hs.mapM st'.decodeN = some xs :=
  denoteNList_ext hx hs xs h

/-- `denoteLList_ext` (one store here). -/
theorem denoteLListE_ext {st st' : Store} (hx : st.Ext st')
    (hs : List Handle) (xs : List Level)
    (h : hs.mapM st.decodeL = some xs) : hs.mapM st'.decodeL = some xs :=
  denoteLList_ext hx hs xs h

/-- con-ron `denoteEArray` is Frame's `REA` spelling: `hs.toList.mapM st.decodeE = some xs.toList`. -/
theorem denoteEArray_ext {st st' : Store} {hs : Array Handle} {xs : Array Expr}
    (h : hs.toList.mapM st.decodeE = some xs.toList) (hx : st.Ext st') :
    hs.toList.mapM st'.decodeE = some xs.toList :=
  denoteEList_ext hx _ _ h

theorem denoteCV_ext {st st' : Store} {cv : CValH} {c : ConstantVal}
    (h : st.decCV cv = some c) (hx : st.Ext st') : st'.decCV cv = some c :=
  decCV_ext hx h

theorem denoteFire_ext {st st' : Store} {f : RecRuleFireH} {g : RecRuleFire}
    (h : st.decFire f = some g) (hx : st.Ext st') : st'.decFire f = some g :=
  decFire_ext hx h

theorem denoteRule_ext {st st' : Store} {rl : RecRuleH} {r : RecRule}
    (h : st.decRule rl = some r) (hx : st.Ext st') : st'.decRule rl = some r :=
  decRule_ext hx h

theorem denoteRules_ext {st st' : Store} (hx : st.Ext st') :
    ∀ (rs : List RecRuleH) (xs : List RecRule),
      rs.mapM st.decRule = some xs → rs.mapM st'.decRule = some xs :=
  fun _ _ h => EnvGrow.mapM_some_mono (fun _ _ => decRule_ext hx) h

theorem denoteCaps_ext {st st' : Store} {c : IndCapsH} {d : IndCaps}
    (h : st.decCaps c = some d) (hx : st.Ext st') : st'.decCaps c = some d :=
  decCaps_ext hx h

theorem denoteProjTable_ext {st st' : Store} {t : ProjTableH} {p : ProjTable}
    (h : st.decPT t = some p) (hx : st.Ext st') : st'.decPT t = some p :=
  decPT_ext hx h

theorem denoteCIList_mono {st st' : Store} (hx : st.Ext st') :
    ∀ (cs : List CInfoH) (xs : List ConstantInfo),
      cs.mapM st.decCI = some xs → cs.mapM st'.decCI = some xs :=
  fun _ _ h => EnvGrow.mapM_some_mono (fun _ _ => decCI_ext hx) h

theorem denoteEList_len {st : Store} :
    ∀ {hs : List Handle} {xs : List Expr},
      hs.mapM st.decodeE = some xs → xs.length = hs.length
  | [], xs, h => by simp at h; subst h; rfl
  | a :: as, xs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, _, bs, hbs, rfl⟩ := h
    simp [denoteEList_len hbs]

theorem denoteCI_ctorInfo_some {st : Store} {v : CValH} {nP nF : Nat} {T : Handle}
    {c : ConstantInfo} (h : st.decCI (.ctorInfo v nP nF T) = some c) :
    ∃ cv t, st.decCV v = some cv ∧ st.decodeN T = some t ∧
      c = .ctorInfo cv nP nF t := by
  simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨cv, hcv, t, ht, rfl⟩ := h
  exact ⟨cv, t, hcv, ht, rfl⟩

theorem denoteRule_inv {st : Store} {rl : RecRuleH} {R : RecRule}
    (h : st.decRule rl = some R) :
    st.decodeN rl.ctor = some R.ctor ∧
      st.decFire rl.fire = some R.fire ∧
      st.decodeE rl.rhs = some R.rhs ∧ rl.nfields = R.nfields := by
  simp only [Store.decRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
  exact ⟨ha, hb, hc, rfl⟩

/-! ## 5. The answer relations -/

def RelE (f : Expr → Expr) (st : Store) (c : Handle) (st' : Store) (r : Handle) : Prop :=
  ∀ e, st.decodeE c = some e → st'.decodeE r = some (f e)

def RelV {α : Type} (f : Expr → α) (st : Store) (c : Handle) (x : α) : Prop :=
  ∀ e, st.decodeE c = some e → x = f e

def RelEL (f : Expr → List Expr) (st : Store) (c : Handle) (st' : Store) (rs : List Handle) : Prop :=
  ∀ e, st.decodeE c = some e → rs.mapM st'.decodeE = some (f e)

theorem viewOK_bvar {st : Store} {i : Nat} : st.KidsOK (.e (.bvar i)) := trivial

theorem viewOK_fvar {st : Store} {k : Nat} {ty : Handle}
    (ht : (st.decodeE ty).isSome = true) : st.KidsOK (.e (.fvar k ty)) := ht

theorem viewOK_sort {st : Store} {u : Handle}
    (hu : (st.decodeL u).isSome = true) : st.KidsOK (.e (.sort u)) := hu

theorem viewOK_const {st : Store} {n : Handle} {us : Handle}
    (hn : (st.decodeN n).isSome = true) (hu : (st.decodeLs us).isSome = true) :
    st.KidsOK (.e (.const n us)) := ⟨hn, hu⟩

theorem viewOK_app {st : Store} {f a : Handle}
    (hf : (st.decodeE f).isSome = true) (ha : (st.decodeE a).isSome = true) :
    st.KidsOK (.e (.app f a)) := ⟨hf, ha⟩

theorem viewOK_lam {st : Store} {ty b : Handle}
    (ht : (st.decodeE ty).isSome = true) (hb : (st.decodeE b).isSome = true) :
    st.KidsOK (.e (.lam ty b)) := ⟨ht, hb⟩

theorem viewOK_forallE {st : Store} {ty b : Handle}
    (ht : (st.decodeE ty).isSome = true) (hb : (st.decodeE b).isSome = true) :
    st.KidsOK (.e (.forallE ty b)) := ⟨ht, hb⟩

theorem viewOK_letE {st : Store} {ty v b : Handle}
    (ht : (st.decodeE ty).isSome = true) (hv : (st.decodeE v).isSome = true)
    (hb : (st.decodeE b).isSome = true) : st.KidsOK (.e (.letE ty v b)) := ⟨ht, hv, hb⟩

theorem viewOK_proj {st : Store} {n : Handle} {i : Nat} {sub : Handle}
    (hn : (st.decodeN n).isSome = true) (hs : (st.decodeE sub).isSome = true) :
    st.KidsOK (.e (.proj n i sub)) := ⟨hn, hs⟩

/-! ## 7. The view's index operations -/

@[simp] theorem _root_.ConLecheX86.Model.EnvV.push_base (fe : EnvV) (ci : CInfoH) :
    (fe.push ci).base = fe.base := rfl

@[simp] theorem _root_.ConLecheX86.Model.EnvV.popTemp_base (fe : EnvV) (n : Handle)
    (prev : Option CInfoH) : (fe.popTemp n prev).base = fe.base := rfl

@[simp] theorem _root_.ConLecheX86.Model.EnvV.setFlags_find? {σ : Type} [IndCtx σ] (fe : EnvV)
    (a b : Bool) (n : Handle) : ((fe.setFlags a b).find? n : AM σ (Option CInfoH)) = fe.find? n := rfl

/-! ## 8. Grind's vocabulary, as definitions and equations -/

def MapRel {α β : Type} (g : α → β) : Option α → Option β → Prop
  | some a, o => o = some (g a)
  | none, _ => True

theorem MapRel.some_eq {α β : Type} (g : α → β) (a : α) (o : Option β) :
    MapRel g (some a) o = (o = some (g a)) := rfl

def MapRelV {α : Type} (g : Expr → α) : Option Expr → α → Prop
  | some e, x => x = g e
  | none, _ => True

theorem MapRelV.some_eq {α : Type} (g : Expr → α) (e : Expr) (x : α) :
    MapRelV g (some e) x = (x = g e) := rfl

theorem relE_eq_mapRel (g : Expr → Expr) (st : Store) (c : Handle)
    (st' : Store) (r : Handle) :
    RelE g st c st' r = MapRel g (st.decodeE c) (st'.decodeE r) := by
  show (∀ e, st.decodeE c = some e → st'.decodeE r = some (g e)) = _
  generalize st.decodeE c = o
  cases o with
  | none => exact propext ⟨fun _ => trivial, fun _ e he => nomatch he⟩
  | some e => exact propext ⟨fun H => H e rfl, fun H e' he => by cases he; exact H⟩

theorem relV_eq_mapRelV {α : Type} (g : Expr → α) (st : Store) (c : Handle)
    (x : α) : RelV g st c x = MapRelV g (st.decodeE c) x := by
  show (∀ e, st.decodeE c = some e → x = g e) = _
  generalize st.decodeE c = o
  cases o with
  | none => exact propext ⟨fun _ => trivial, fun _ e he => nomatch he⟩
  | some e => exact propext ⟨fun H => H e rfl, fun H e' he => by cases he; exact H⟩

def PairAns (P : Expr → Expr → Bool → Prop) : Option Expr → Option Expr → Bool → Prop
  | some x, some y, r => P x y r
  | _, _, _ => True

theorem PairAns.some_eq (P : Expr → Expr → Bool → Prop) (x y : Expr)
    (r : Bool) : PairAns P (some x) (some y) r = P x y r := rfl

theorem stateOK_eq {σ : Type} [IndCtx σ] [IndLaw σ] (s : σ) :
    StateOK s = (IndCtx.store s).WF :=
  propext ⟨fun h => h.wf, fun h => ⟨h⟩⟩

theorem denote_some_of_isSome {st : Store} {h : Handle}
    (hs : (st.decodeE h).isSome = true) : ∃ e, st.decodeE h = some e :=
  Option.isSome_iff_exists.mp hs

theorem denoteEList_cons_inv {st : Store} {a : Handle} {as : List Handle}
    {xs : List Expr} (h : (a :: as).mapM st.decodeE = some xs) :
    ∃ x xs', st.decodeE a = some x ∧ as.mapM st.decodeE = some xs' ∧ xs = x :: xs' := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
  obtain ⟨b, hb, bs, hbs, rfl⟩ := h
  exact ⟨b, bs, hb, hbs, rfl⟩

theorem denoteNList_contains {st : Store} (hwf : st.WF) :
    ∀ (ns : List Handle) (xs : List ConLeche.Name),
      ns.mapM st.decodeN = some xs →
      ∀ (n : Handle) (x : ConLeche.Name), st.decodeN n = some x →
        ns.contains n = xs.contains x := by
  intro ns
  induction ns with
  | nil => intro xs h n x _; simp at h; subst h; rfl
  | cons a as ih =>
    intro xs h n x hx
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    have hhead : (n == a) = (x == y) := by
      by_cases hae : a = n
      · subst hae
        rw [hx] at hy
        obtain rfl := Option.some.inj hy
        simp
      · have hae' : ¬ n = a := fun hh => hae hh.symm
        have hne' : ¬ x = y := by
          intro hxy; subst hxy
          exact hae (decodeN_inj hwf hy hx)
        rw [beq_eq_false_iff_ne.mpr hae', beq_eq_false_iff_ne.mpr hne']
    simp only [List.contains_cons, hhead, ih ys hys n x hx]

open Classical in
noncomputable def idxOfName (st : Store) (nm : ConLeche.Name) : Handle :=
  if h : ∃ n, st.decodeN n = some nm then Classical.choose h else default

open Classical in
noncomputable def idxOfExpr (st : Store) (e : Expr) : Handle :=
  if h : ∃ n, st.decodeE n = some e then Classical.choose h else default

def EIdxAt (st : Store) (n : Handle) : Option Expr → Prop
  | some e => idxOfExpr st e = n
  | none => True

theorem eIdxAt {st : Store} (hwf : st.WF) (n : Handle) : EIdxAt st n (st.decodeE n) := by
  cases h : st.decodeE n with
  | none => trivial
  | some e =>
    have hex : ∃ n, st.decodeE n = some e := ⟨n, h⟩
    show idxOfExpr _ _ = _
    simp only [idxOfExpr, hex, dite_true]
    exact decodeE_inj hwf (Classical.choose_spec hex) h

theorem DecodeAux.idxOfName_eq {st : Store} (hwf : st.WF) {n : Handle} {nm : ConLeche.Name}
    (h : st.decodeN n = some nm) : idxOfName st nm = n := by
  have hex : ∃ n, st.decodeN n = some nm := ⟨n, h⟩
  simp only [idxOfName, hex, dite_true]
  exact decodeN_inj hwf (Classical.choose_spec hex) h

theorem EIdxAt.some {st : Store} {n : Handle} {e : Expr} (H : EIdxAt st n (some e)) :
    idxOfExpr st e = n := H

def exprFn : Expr → Expr | .app f _ => f | e => e
def exprArg : Expr → Expr | .app _ a => a | e => e
def exprConstName : Expr → ConLeche.Name | .const n _ => n | _ => .anonymous
def exprConstLevels : Expr → List Level | .const _ us => us | _ => []
def exprSort : Expr → Level | .sort u => u | _ => .zero
def exprBinderType : Expr → Expr
  | .lam t _ => t | .forallE t _ => t | .letE t _ _ => t | e => e
def exprBody : Expr → Expr
  | .lam _ b => b | .forallE _ b => b | .letE _ _ b => b | e => e
def exprLetVal : Expr → Expr | .letE _ v _ => v | e => e
def exprProjName : Expr → ConLeche.Name | .proj n _ _ => n | _ => .anonymous
def exprProjIdx : Expr → Nat | .proj _ i _ => i | _ => 0
def exprProjStruct : Expr → Expr | .proj _ _ s => s | e => e

def exprTag : Expr → ETag
  | .bvar _ => ETag.bvar
  | .fvar _ _ => ETag.fvar
  | .sort _ => ETag.sort
  | .const _ _ => ETag.const
  | .app _ _ => ETag.app
  | .lam _ _ => ETag.lam
  | .forallE _ _ => ETag.forallE
  | .letE _ _ _ => ETag.letE
  | .lit _ => ETag.lit
  | .proj _ _ _ => ETag.proj

theorem tag_of_denote {st : Store} (hwf : st.WF) {h : Handle} {e : Expr}
    (hd : st.decodeE h = some e) : tag st h = exprTag e := by
  cases e with
  | bvar i => simp [DecodeAux.tag, decodeE_bvar_inv hd, DecodeAux.nodeTag, exprTag]
  | fvar k t =>
    obtain ⟨_, hv, _⟩ := decodeE_fvar_inv hd; simp [DecodeAux.tag, hv, DecodeAux.nodeTag, exprTag]
  | sort u =>
    obtain ⟨_, hv, _⟩ := decodeE_sort_inv hd; simp [DecodeAux.tag, hv, DecodeAux.nodeTag, exprTag]
  | const n us =>
    obtain ⟨_, _, hv, _⟩ := decodeE_const_inv hd
    simp [DecodeAux.tag, hv, DecodeAux.nodeTag, exprTag]
  | app f a =>
    obtain ⟨_, _, hv, _⟩ := decodeE_app_inv hd; simp [DecodeAux.tag, hv, DecodeAux.nodeTag, exprTag]
  | lam t b =>
    obtain ⟨_, _, hv, _⟩ := decodeE_lam_inv hd; simp [DecodeAux.tag, hv, DecodeAux.nodeTag, exprTag]
  | forallE t b =>
    obtain ⟨_, _, hv, _⟩ := decodeE_forallE_inv hd
    simp [DecodeAux.tag, hv, DecodeAux.nodeTag, exprTag]
  | letE t w b =>
    obtain ⟨_, _, _, hv, _⟩ := decodeE_letE_inv hd
    simp [DecodeAux.tag, hv, DecodeAux.nodeTag, exprTag]
  | lit l =>
    cases l with
    | natVal v => simp [DecodeAux.tag, decodeE_natLit_inv hd, DecodeAux.nodeTag, exprTag]
    | strVal x =>
      obtain ⟨_, hv, _⟩ := decodeE_strLit_inv hd
      simp [DecodeAux.tag, hv, DecodeAux.nodeTag, exprTag]
    | byteArrayVal b =>
      obtain ⟨_, hv⟩ := viewE_of_byteArrayVal hd
      simp [DecodeAux.tag, hv, DecodeAux.nodeTag, exprTag]
  | proj n i e =>
    obtain ⟨_, _, hv, _⟩ := decodeE_proj_inv hd
    simp [DecodeAux.tag, hv, DecodeAux.nodeTag, exprTag]

theorem exprTag_app {e : Expr} (h : exprTag e = ETag.app) :
    e = .app (exprFn e) (exprArg e) := by
  cases e <;> first | rfl | (simp [exprTag] at h)

theorem exprTag_const {e : Expr} (h : exprTag e = ETag.const) :
    e = .const (exprConstName e) (exprConstLevels e) := by
  cases e <;> first | rfl | (simp [exprTag] at h)

theorem exprTag_lam {e : Expr} (h : exprTag e = ETag.lam) :
    e = .lam (exprBinderType e) (exprBody e) := by
  cases e <;> first | rfl | (simp [exprTag] at h)

theorem exprTag_forallE {e : Expr} (h : exprTag e = ETag.forallE) :
    e = .forallE (exprBinderType e) (exprBody e) := by
  cases e <;> first | rfl | (simp [exprTag] at h)

theorem exprTag_letE {e : Expr} (h : exprTag e = ETag.letE) :
    e = .letE (exprBinderType e) (exprLetVal e) (exprBody e) := by
  cases e <;> first | rfl | (simp [exprTag] at h)

theorem exprTag_proj {e : Expr} (h : exprTag e = ETag.proj) :
    e = .proj (exprProjName e) (exprProjIdx e) (exprProjStruct e) := by
  cases e <;> first | rfl | (simp [exprTag] at h)

def nodeFn : NodeE → Handle | .app f _ => f | _ => default
def nodeArg : NodeE → Handle | .app _ a => a | _ => default
def nodeConstName : NodeE → Handle | .const n _ => n | _ => default
def nodeConstLevels : NodeE → Handle | .const _ us => us | _ => default
def nodeBinderType : NodeE → Handle | .forallE t _ => t | .lam t _ => t | _ => default
def nodeBody : NodeE → Handle | .forallE _ b => b | .lam _ b => b | _ => default
def nodeSort : NodeE → Handle | .sort u => u | _ => default
def nodeProjName : NodeE → Handle | .proj n _ _ => n | _ => default
def nodeProjIdx : NodeE → Nat | .proj _ i _ => i | _ => 0
def nodeProjStruct : NodeE → Handle | .proj _ _ s => s | _ => default

def DenoteView (st : Store) : Option NodeE → Option Expr → Prop
  | some v, some e => match v with
    | .bvar i => DecodeAux.exprBVar e = i
    | .fvar k ty => DecodeAux.exprFVarIdx e = k ∧ st.decodeE ty = some (DecodeAux.exprFVarType e)
    | .sort u => st.decodeL u = some (exprSort e)
    | .const c us => st.decodeN c = some (exprConstName e) ∧
        idxOfName st (exprConstName e) = c ∧ st.decodeLs us = some (exprConstLevels e)
    | .app f a => st.decodeE f = some (exprFn e) ∧ st.decodeE a = some (exprArg e)
    | .lam ty b => st.decodeE ty = some (exprBinderType e) ∧ st.decodeE b = some (exprBody e)
    | .forallE ty b =>
      st.decodeE ty = some (exprBinderType e) ∧ st.decodeE b = some (exprBody e)
    | .letE ty w b => st.decodeE ty = some (exprBinderType e) ∧
        st.decodeE w = some (exprLetVal e) ∧ st.decodeE b = some (exprBody e)
    | .natLit n => DecodeAux.exprLit e = .natVal n
    | .strLit x => IsBytesLit x (DecodeAux.exprLit e)
    | .proj n i sub => st.decodeN n = some (exprProjName e) ∧
        idxOfName st (exprProjName e) = n ∧ exprProjIdx e = i ∧
        st.decodeE sub = some (exprProjStruct e)
  | _, _ => True

theorem denote_view {st : Store} (hwf : st.WF) (h : Handle) :
    DenoteView st (st.viewE? h) (st.decodeE h) := by
  cases hv : st.viewE? h with
  | none => trivial
  | some v =>
  cases he : st.decodeE h with
  | none => trivial
  | some e =>
  cases v with
  | bvar i => rw [denote_bvar_inv hwf hv he]; rfl
  | fvar k t => obtain ⟨_, rfl, h1⟩ := denote_fvar_inv hwf hv he; exact ⟨rfl, h1⟩
  | sort u => obtain ⟨_, rfl, h1⟩ := denote_sort_inv hwf hv he; exact h1
  | const n us =>
    obtain ⟨_, _, rfl, h1, h2⟩ := denote_const_inv hwf hv he
    exact ⟨h1, DecodeAux.idxOfName_eq hwf h1, h2⟩
  | app f a => obtain ⟨_, _, rfl, h1, h2⟩ := denote_app_inv hwf hv he; exact ⟨h1, h2⟩
  | lam ty b => obtain ⟨_, _, rfl, h1, h2⟩ := denote_lam_inv hwf hv he; exact ⟨h1, h2⟩
  | forallE ty b =>
    obtain ⟨_, _, rfl, h1, h2⟩ := denote_forallE_inv hwf hv he; exact ⟨h1, h2⟩
  | letE ty w b =>
    obtain ⟨_, _, _, rfl, h1, h2, h3⟩ := denote_letE_inv hwf hv he; exact ⟨h1, h2, h3⟩
  | natLit n => rw [denote_lit_inv hwf hv he]; rfl
  | strLit x =>
    obtain ⟨l, rfl, hl⟩ := DecodeAux.denote_strLit_inv hv he
    exact hl
  | proj n i sub =>
    obtain ⟨_, _, rfl, h1, h2⟩ := denote_proj_inv hwf hv he
    exact ⟨h1, DecodeAux.idxOfName_eq hwf h1, rfl, h2⟩

theorem DenoteView.sort {st : Store} {u : Handle} {e : Expr}
    (H : DenoteView st (some (.sort u)) (some e)) : st.decodeL u = some (exprSort e) := H

theorem DenoteView.const {st : Store} {c : Handle} {us : Handle} {e : Expr}
    (H : DenoteView st (some (.const c us)) (some e)) :
    st.decodeN c = some (exprConstName e) ∧ idxOfName st (exprConstName e) = c ∧
      st.decodeLs us = some (exprConstLevels e) := H

theorem DenoteView.app {st : Store} {f a : Handle} {e : Expr}
    (H : DenoteView st (some (.app f a)) (some e)) :
    st.decodeE f = some (exprFn e) ∧ st.decodeE a = some (exprArg e) := H

theorem DenoteView.lam {st : Store} {ty b : Handle} {e : Expr}
    (H : DenoteView st (some (.lam ty b)) (some e)) :
    st.decodeE ty = some (exprBinderType e) ∧ st.decodeE b = some (exprBody e) := H

theorem DenoteView.forallE {st : Store} {ty b : Handle} {e : Expr}
    (H : DenoteView st (some (.forallE ty b)) (some e)) :
    st.decodeE ty = some (exprBinderType e) ∧ st.decodeE b = some (exprBody e) := H

theorem DenoteView.letE {st : Store} {ty w b : Handle} {e : Expr}
    (H : DenoteView st (some (.letE ty w b)) (some e)) :
    st.decodeE ty = some (exprBinderType e) ∧ st.decodeE w = some (exprLetVal e) ∧
      st.decodeE b = some (exprBody e) := H

theorem DenoteView.proj {st : Store} {n : Handle} {i : Nat} {sub : Handle} {e : Expr}
    (H : DenoteView st (some (.proj n i sub)) (some e)) :
    st.decodeN n = some (exprProjName e) ∧ idxOfName st (exprProjName e) = n ∧
      exprProjIdx e = i ∧ st.decodeE sub = some (exprProjStruct e) := H

end ConLecheX86.Link.Ind.Facts
