-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Lit
public import ConLecheX86.M4b.Shim
public import ConLecheX86.M4b.StructParts
public import ConLecheX86.M1.LinkIntern
public import ConLecheX86.M1.LinkHC
public import ConLecheX86.M2.ResOK
public import ConLecheX86.M3k.EnvGrow
public import ConLecheX86.M4a.NamesLink
public import ConLecheX86.M4b.Proof.Facts.ExprOps
public import ConLecheX86.M4b.Proof.Facts.Run
public import Std.WP

@[expose] public section

namespace ConLecheX86.Link.Ind.Facts

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind
open Std.WP
open scoped Lean.Order

/-! ## Helpers (`SpecsAux`) -/

namespace SpecsAux

/-- con-ron `EStore.viewApp`. -/
def viewAppS (st : Store) (h : Handle) : Option (Handle × Handle) :=
  match st.viewE? h with | some (.app f a) => some (f, a) | _ => none
/-- con-ron `EStore.viewBVar`. -/
def viewBVarS (st : Store) (h : Handle) : Option Nat :=
  match st.viewE? h with | some (.bvar i) => some i | _ => none
/-- con-ron `EStore.viewSort`. -/
def viewSortS (st : Store) (h : Handle) : Option Handle :=
  match st.viewE? h with | some (.sort u) => some u | _ => none
/-- con-ron `EStore.viewConst`. -/
def viewConstS (st : Store) (h : Handle) : Option (Handle × Handle) :=
  match st.viewE? h with | some (.const n us) => some (n, us) | _ => none
/-- con-ron `EStore.viewFVarIdx`. -/
def viewFVarIdxS (st : Store) (h : Handle) : Option Nat :=
  match st.viewE? h with | some (.fvar i _) => some i | _ => none
/-- con-ron `EStore.viewBind`. -/
def viewBindS (st : Store) (h : Handle) : Option (Handle × Handle) :=
  match st.viewE? h with
  | some (.lam t b) | some (.forallE t b) => some (t, b)
  | _ => none
/-- con-ron `EStore.viewLet`. -/
def viewLetS (st : Store) (h : Handle) : Option (Handle × Handle × Handle) :=
  match st.viewE? h with | some (.letE t v b) => some (t, v, b) | _ => none
/-- con-ron `EStore.viewProj`. -/
def viewProjS (st : Store) (h : Handle) : Option (Handle × Nat × Handle) :=
  match st.viewE? h with | some (.proj n i e) => some (n, i, e) | _ => none

/-- con-ron `denoteEView`: the term a node view denotes, children decoded (M1's `decodeE_of_view`). -/
def decodeEView (st : Store) (h : Handle) : NodeE → Option Expr
  | .bvar i => some (.bvar i)
  | .fvar idx ty => (st.decodeE ty).map (.fvar (Store.numIn st.ctx h idx))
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

/-- con-ron `denoteLView`. -/
def decodeLView (st : Store) : NodeL → Option Level
  | .zero => some .zero
  | .succ u => (st.decodeL u).map .succ
  | .max u w => opt2 Level.max (st.decodeL u) (st.decodeL w)
  | .imax u w => opt2 Level.imax (st.decodeL u) (st.decodeL w)
  | .param n => (st.decodeN n).map .param

def decodeNView (st : Store) : NodeN → Option Name
  | .anonymous => some .anonymous
  | .str p x => opt2 Name.str (st.decodeN p) (st.decodeS x)
  | .num p k => (st.decodeN p).map (Name.num · k)

/-- con-ron `denoteNL`: a name-handle list denotes a name list,
pointwise. -/
def denoteNL (st : Store) : List Handle → List Name → Prop
  | [], [] => True
  | h :: hs, x :: xs => st.decodeN h = some x ∧ denoteNL st hs xs
  | _, _ => False

/-! ### `List.mapM` in `Option` -/

theorem mapM_some_cons {α β : Type} {f : α → Option β} {a : α} {as : List α} {zs : List β}
    (h : (a :: as).mapM f = some zs) :
    ∃ x xs, f a = some x ∧ as.mapM f = some xs ∧ zs = x :: xs := by
  cases hx : f a with
  | none => simp [List.mapM_cons, hx] at h
  | some x =>
    cases hxs : as.mapM f with
    | none => simp [List.mapM_cons, hx, hxs] at h
    | some xs =>
      simp [List.mapM_cons, hx, hxs] at h
      exact ⟨x, xs, rfl, rfl, h.symm⟩

theorem mapM_some_nil {α β : Type} {f : α → Option β} {zs : List β}
    (h : ([] : List α).mapM f = some zs) : zs = [] := by
  simp at h; exact h

theorem mapM_cons_some {α β : Type} {f : α → Option β} {a : α} {as : List α} {x : β} {xs : List β}
    (hx : f a = some x) (hxs : as.mapM f = some xs) : (a :: as).mapM f = some (x :: xs) := by
  simp [List.mapM_cons, hx, hxs]

theorem mapM_inj {α β : Type} {f : α → Option β}
    (hinj : ∀ a b y, f a = some y → f b = some y → a = b) :
    ∀ (as bs : List α) (ys : List β), as.mapM f = some ys → bs.mapM f = some ys → as = bs
  | [], bs, ys, ha, hb => by
    have := mapM_some_nil ha; subst this
    cases bs with
    | nil => rfl
    | cons b bt => obtain ⟨_, _, _, _, h⟩ := mapM_some_cons hb; cases h
  | a :: at_, bs, ys, ha, hb => by
    obtain ⟨x, xs, hx, hxs, rfl⟩ := mapM_some_cons ha
    cases bs with
    | nil => have := mapM_some_nil hb; cases this
    | cons b bt =>
      obtain ⟨y, ys', hy, hys, he⟩ := mapM_some_cons hb
      cases he
      rw [hinj a b x hx hy, mapM_inj hinj at_ bt xs hxs hys]

theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ (as : List α) (ys : List β), as.mapM f = some ys → as.length = ys.length
  | [], ys, h => by have := mapM_some_nil h; subst this; rfl
  | a :: as, ys, h => by
    obtain ⟨x, xs, _, hxs, rfl⟩ := mapM_some_cons h
    simp [mapM_length as xs hxs]

/-- a handle is in a decoding name-handle list iff its name is in the decoded list. -/
theorem contains_decodeN {st : Store} (hwf : st.WF) {n : Handle} {x : Name}
    (hx : st.decodeN n = some x) :
    ∀ (ns : List Handle) (xs : List Name), ns.mapM st.decodeN = some xs →
      ns.contains n = xs.contains x
  | [], xs, h => by have := mapM_some_nil h; subst this; rfl
  | m :: ms, xs, h => by
    obtain ⟨y, ys, hy, hys, rfl⟩ := mapM_some_cons h
    rw [List.contains_cons, List.contains_cons, contains_decodeN hwf hx ms ys hys,
      Link.beq_decodeN hwf hx hy]

theorem mapM_any {α β : Type} {f : α → Option β} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ x y, f x = some y → p x = q y) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → xs.any p = ys.any q
  | [], ys, h => by have := mapM_some_nil h; subst this; rfl
  | a :: as, ys, h => by
    obtain ⟨y, ys', hy, hys, rfl⟩ := mapM_some_cons h
    simp only [List.any_cons, hpq a y hy, mapM_any hpq as ys' hys]

theorem decPT_structName {st : Store} {pt : ProjTableH} {t : ProjTable}
    (h : st.decPT pt = some t) : st.decodeN pt.structName = some t.structName := by
  simp only [Store.decPT] at h
  cases h1 : st.decodeN pt.structName with
  | none => simp [h1] at h
  | some n =>
    cases h2 : st.decNs pt.levelParams <;> cases h3 : st.decodeN pt.ctor <;>
      cases h4 : pt.bodies.toList.mapM st.decodeE <;> simp [h1, h2, h3, h4] at h
    subst h; rfl

theorem decodeLList_eq_mapM (st : Store) :
    ∀ hs : List Handle, st.decodeLList hs = hs.mapM st.decodeL
  | [] => rfl
  | h :: hs => by
    simp only [Store.decodeLList, List.mapM_cons, decodeLList_eq_mapM st hs]
    cases st.decodeL h <;> cases hs.mapM st.decodeL <;> rfl

theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ x ∈ xs, (f x).isSome
  | [], _, _, x, hx => nomatch hx
  | a :: as, ys, h, x, hx => by
    obtain ⟨y, ys', hy, hys, rfl⟩ := mapM_some_cons h
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [hy]; rfl
    · exact mapM_some_mem hys x hx'

theorem mapM_mono {α β : Type} {f g : α → Option β} (hfg : ∀ a b, f a = some b → g a = some b) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → xs.mapM g = some ys
  | [], ys, h => by have := mapM_some_nil h; subst this; rfl
  | a :: as, ys, h => by
    obtain ⟨y, ys', hy, hys, rfl⟩ := mapM_some_cons h
    exact mapM_cons_some (hfg a y hy) (mapM_mono hfg hys)

theorem decodeE_node {st : Store} (hwf : st.WF) {h : Handle} {w : NodeE}
    (hn : st.node? h = some (.e w)) : st.decodeE h = decodeEView st h w := by
  rw [Link.decodeE_of_view hwf (Link.viewE_of_node hn)]; cases w <;> rfl

theorem decodeL_node {st : Store} (hwf : st.WF) {h : Handle} {w : NodeL}
    (hn : st.node? h = some (.l w)) : st.decodeL h = decodeLView st w := by
  rw [Link.decodeL_view_lt (Link.viewL_of_node hn) (hwf.kids_lt hn)]; cases w <;> rfl

theorem decodeN_node {st : Store} (hwf : st.WF) {h : Handle} {w : NodeN}
    (hn : st.node? h = some (.n w)) : st.decodeN h = decodeNView st w := by
  rw [Link.decodeN_view_lt (Link.viewN_of_node hn) (hwf.kids_lt hn)]; cases w <;> rfl

theorem decodeLs_node {st : Store} (hwf : st.WF) {h : Handle} {us : List Handle}
    (hn : st.node? h = some (.ls us)) : st.decodeLs h = us.mapM st.decodeL := by
  rw [Link.decodeLs_view_lt (Link.viewLs_of_node hn) (hwf.kids_lt hn), decodeLList_eq_mapM]

theorem decodeS_node {st : Store} {h : Handle} {x : String}
    (hn : st.node? h = some (.s x)) : st.decodeS h = some x := Link.viewS_of_node hn

variable {σ : Type} [IndCtx σ]

/-- con-ron `AM.triple_of_run`: a partial-correctness triple from a statement about every
accepting run. -/
theorem triple_of_run {α : Type} {prog : AM σ α} {P : σ → Prop} {Q : α → σ → Prop}
    (h : ∀ (s : σ) (a : α) (s' : σ), P s → prog.run s = .ok (a, s') → Q a s') :
    ⦃fun s => P s⦄ prog ⦃fun r s'' => Q r s''; ⊤⦄ := by
  refine ⟨fun s hp => ?_⟩
  rw [Std.WP.StateT.wp_apply_eq, Except.wp_apply_eq]
  cases hr : prog.run s with
  | error e => rw [Lean.Order.pushExcept_error, Lean.Order.top_apply, Lean.Order.top_prop_eq]; trivial
  | ok p => exact h s p.1 p.2 hp hr

/-- `triple_of_run` at a fixed pre-state. -/
theorem triple_of_run_at {α : Type} {x : AM σ α} {s₀ : σ} {Q : α → σ → Prop}
    (h : ∀ r s', x s₀ = .ok (r, s') → Q r s') :
    ⦃fun s => s = s₀⦄ x ⦃fun r s' => Q r s'; ⊤⦄ :=
  triple_of_run fun _ r s' hs hx => by subst hs; exact h r s' hx

/-- con-ron `AM.of_run` (here so this file does not depend on group Decode's copy). -/
theorem of_run {α : Type} {prog : AM σ α} {s s' : σ} {a : α} {P : σ → Prop} {Q : α → σ → Prop}
    (hp : P s) (h : prog.run s = .ok (a, s'))
    (hwp : ⦃fun s => P s⦄ prog ⦃fun r s'' => Q r s''; ⊤⦄) : Q a s' := by
  have hs := hwp.le_wp s hp
  rw [Std.WP.StateT.wp_apply_eq, h, Except.wp_apply_eq, Lean.Order.pushExcept_ok] at hs
  exact hs

theorem bind_ok' {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => obtain ⟨a, s₁⟩ := p; intro h; exact ⟨a, s₁, rfl, h⟩

theorem pure_ok' {α : Type} {a b : α} {s s' : σ}
    (h : (pure a : AM σ α) s = .ok (b, s')) : b = a ∧ s' = s := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- con-ron's `EIdx.tag` of a node view. -/
def tagOfNode : NodeE → ETag
  | .bvar _ => .bvar | .fvar _ _ => .fvar | .sort _ => .sort | .const _ _ => .const
  | .app _ _ => .app | .lam _ _ => .lam | .forallE _ _ => .forallE | .letE _ _ _ => .letE
  | .natLit _ | .strLit _ => .lit | .proj _ _ _ => .proj

theorem tagOf_run {s s' : σ} {h : Handle} {t : ETag}
    (hrun : tagOf h s = .ok (t, s')) :
    s' = s ∧ ∃ v, (IndCtx.store s).viewE? h = some v ∧ t = tagOfNode v := by
  simp only [tagOf, failDanglingE, fail, getStore, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => simp only [hv] at hrun; exact nomatch hrun
  | some v =>
    cases v <;> simp only [hv, StateT.pure] at hrun <;> cases hrun <;> exact ⟨rfl, _, rfl, rfl⟩

theorem viewBind_run' {s s' : σ} {h : Handle} {r : Option (Handle × Handle)}
    (hrun : viewBind h s = .ok (r, s')) : s' = s ∧ r = viewBindS (IndCtx.store s) h := by
  simp only [viewBind, viewBindS, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun ⊢
  cases hv : (IndCtx.store s).viewE? h with
  | none => simp only [hv, StateT.pure] at hrun ⊢; cases hrun; exact ⟨rfl, rfl⟩
  | some v => cases v <;> simp only [hv, StateT.pure] at hrun ⊢ <;> cases hrun <;> exact ⟨rfl, rfl⟩

theorem viewSort_run' {s s' : σ} {h : Handle} {r : Option Handle}
    (hrun : viewSort h s = .ok (r, s')) : s' = s ∧ r = viewSortS (IndCtx.store s) h := by
  simp only [viewSort, viewSortS, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun ⊢
  cases hv : (IndCtx.store s).viewE? h with
  | none => simp only [hv, StateT.pure] at hrun ⊢; cases hrun; exact ⟨rfl, rfl⟩
  | some v => cases v <;> simp only [hv, StateT.pure] at hrun ⊢ <;> cases hrun <;> exact ⟨rfl, rfl⟩

/-- `piResult`, as a run: it moves nothing and answers a handle of `e.piResult`. -/
theorem piResult_run : ∀ (fuel : Nat) {h : Handle} {e : Expr} {s s' : σ} {r : Handle},
    (IndCtx.store s).WF → (IndCtx.store s).decodeE h = some e →
    piResult fuel h s = .ok (r, s') → s' = s ∧ (IndCtx.store s).decodeE r = some e.piResult
  | 0, h, e, s, s', r, _, _, hrun => by
    simp only [piResult, fail] at hrun; exact nomatch hrun
  | fuel + 1, h, e, s, s', r, hwf, hd, hrun => by
    simp only [piResult] at hrun
    obtain ⟨t, s1, h1, h2⟩ := bind_ok' hrun
    obtain ⟨e1, v, hv, rfl⟩ := tagOf_run h1
    subst e1
    by_cases hfa : ∃ et eb, e = .forallE et eb
    · obtain ⟨et, eb, rfl⟩ := hfa
      obtain ⟨ty, b, hv', -, -, -, hb⟩ := Link.decodeE_forallE_inv hd
      rw [hv] at hv'; cases hv'
      have ht : (tagOfNode (.forallE ty b) == ETag.forallE) = true := rfl
      rw [if_pos ht] at h2
      obtain ⟨x, s2, h3, h4⟩ := bind_ok' h2
      obtain ⟨e2, rfl⟩ := viewBind_run' h3
      subst e2
      simp only [viewBindS, hv] at h4
      simpa [ConLeche.Expr.piResult] using piResult_run fuel (e := eb) hwf hb h4
    · have hnf : ¬ ((tagOfNode v == ETag.forallE) = true) := by
        intro ht
        cases v <;> simp [tagOfNode] at ht
        have hde := Link.decodeE_of_view hwf hv
        rw [hd] at hde
        obtain ⟨x, y, -, -, hxy⟩ := Link.opt2_eq_some.mp hde.symm
        exact hfa ⟨x, y, hxy.symm⟩
      simp only [hnf, ↓reduceIte] at h2
      obtain ⟨rfl, rfl⟩ := pure_ok' h2
      refine ⟨rfl, ?_⟩
      have : e.piResult = e := by
        cases e <;> simp_all [ConLeche.Expr.piResult]
      rw [this]; exact hd

section Law
variable [IndLaw σ]

theorem readNameM_run {s s' : σ} {h : Handle} {n : Name}
    (hrun : readNameM h s = .ok (n, s')) : (IndCtx.store s).decodeN h = some n ∧ s' = s := by
  simp only [readNameM, getStore, fail, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hv : (IndCtx.store s).decodeN h with
  | none => simp only [hv] at hrun; exact nomatch hrun
  | some w => simp only [hv, StateT.pure] at hrun; cases hrun; exact ⟨rfl, rfl⟩

theorem readExprM_run {s s' : σ} {h : Handle} {e : Expr}
    (hrun : readExprM h s = .ok (e, s')) : (IndCtx.store s).decodeE h = some e ∧ s' = s := by
  simp only [readExprM, failDanglingE, getStore, fail, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hv : (IndCtx.store s).decodeE h with
  | none => simp only [hv] at hrun; exact nomatch hrun
  | some w => simp only [hv, StateT.pure] at hrun; cases hrun; exact ⟨rfl, rfl⟩

theorem readLevelsM_run {s s' : σ} {h : Handle} {us : List Level}
    (hrun : readLevelsM h s = .ok (us, s')) : (IndCtx.store s).decodeLs h = some us ∧ s' = s := by
  simp only [readLevelsM, failDanglingLs, getStore, fail, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hv : (IndCtx.store s).decodeLs h with
  | none => simp only [hv] at hrun; exact nomatch hrun
  | some w => simp only [hv, StateT.pure] at hrun; cases hrun; exact ⟨rfl, rfl⟩

theorem readLevelM_run {s s' : σ} {h : Handle} {u : Level}
    (hrun : readLevelM h s = .ok (u, s')) : (IndCtx.store s).decodeL h = some u ∧ s' = s := by
  simp only [readLevelM, getStore, fail, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hv : (IndCtx.store s).decodeL h with
  | none => simp only [hv] at hrun; exact nomatch hrun
  | some w => simp only [hv, StateT.pure] at hrun; cases hrun; exact ⟨rfl, rfl⟩

theorem mapM_readNameM_run : ∀ {ks : List Handle} {s s' : σ} {xs : List Name},
    ks.mapM readNameM s = .ok (xs, s') → s' = s ∧ ks.mapM (IndCtx.store s).decodeN = some xs
  | [], s, s', xs, h => by
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    exact ⟨rfl, rfl⟩
  | k :: ks, s, s', xs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨x, s1, h1, h2⟩ := AM.bind_ok h
    obtain ⟨d1, rfl⟩ := readNameM_run h1
    obtain ⟨ys, s2, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨rfl, d2⟩ := mapM_readNameM_run h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨rfl, mapM_cons_some d1 d2⟩

/-- **One intern, as a run**: the store grew (`Kept.Grows`), is well formed, the core's invariant
holds after it wherever it held before (`ISpec.grow`), and the node is at the handle. -/
theorem intern_run {s₀ s' : σ} {v : Node} {h : Handle}
    (hwf : (IndCtx.store s₀).WF) (hk : (IndCtx.store s₀).KidsOK v)
    (hrun : intern v s₀ = .ok (h, s')) :
    (IndCtx.store s').WF ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
      Link.Kept.Grows (IndCtx.store s₀) (IndCtx.store s') ∧
      (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
      (IndCtx.store s').node? h = some v := by
  simp only [intern, getStore, setStore, fail, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure, modify, modifyGet,
    MonadStateOf.modifyGet] at hrun
  cases hi : (IndCtx.store s₀).intern v with
  | none => simp only [hi] at hrun; exact nomatch hrun
  | some p =>
    obtain ⟨h', st'⟩ := p
    simp only [hi] at hrun
    cases hrun
    have hs := (hI (σ := σ)).store_set s₀ st'
    obtain ⟨hwf', hx, hn, -⟩ := Link.intern_spec hwf hk hi
    have hg := Link.Kept.intern_grows hwf hk hi
    rw [hs]
    exact ⟨hwf', hx, hg, fun P env V hk0 => by
      have := (hI (σ := σ)).grow hk0 hg hwf'; exact this, hn⟩

structure GStep (s₀ s' : σ) : Prop where
  wf : (IndCtx.store s').WF
  ext : (IndCtx.store s₀).Ext (IndCtx.store s')
  grows : Link.Kept.Grows (IndCtx.store s₀) (IndCtx.store s')
  kok : ∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s'

theorem GStep.refl {s : σ} (hwf : (IndCtx.store s).WF) : GStep s s :=
  ⟨hwf, Store.Ext.refl _, Link.Kept.Grows.refl _, fun _ _ _ h => h⟩

theorem GStep.trans {a b c : σ} (h₁ : GStep a b) (h₂ : GStep b c) : GStep a c :=
  ⟨h₂.wf, h₁.ext.trans h₂.ext, h₁.grows.trans h₂.grows,
    fun P env V h => h₂.kok P env V (h₁.kok P env V h)⟩

theorem GStep.pstep {s s' : σ} (hok : StateOK s) (h : GStep s s') : PStep s s' := ⟨⟨h.wf, h.ext.ctx.trans hok.ctx⟩, h.ext, h.kok⟩

theorem intern_gstep {s₀ s' : σ} {v : Node} {h : Handle}
    (hwf : (IndCtx.store s₀).WF) (hk : (IndCtx.store s₀).KidsOK v)
    (hrun : intern v s₀ = .ok (h, s')) : GStep s₀ s' ∧ (IndCtx.store s').node? h = some v :=
  have r := intern_run hwf hk hrun
  ⟨⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩, r.2.2.2.2⟩

theorem internName_run : ∀ (nm : Name) {s₀ s' : σ} {h : Handle}, (IndCtx.store s₀).WF →
    internName nm s₀ = .ok (h, s') → GStep s₀ s' ∧ (IndCtx.store s').decodeN h = some nm
  | .anonymous, s₀, s', h, hwf, hrun => by
    simp only [Ind.internName] at hrun
    obtain ⟨g, hn⟩ := intern_gstep (v := .n .anonymous) hwf trivial hrun
    exact ⟨g, by rw [decodeN_node g.wf hn]; rfl⟩
  | .str pre x, s₀, s', h, hwf, hrun => by
    simp only [Ind.internName] at hrun
    obtain ⟨p, s1, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨g1, dp⟩ := internName_run pre hwf h1
    obtain ⟨sh, s2, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨g2, hn2⟩ := intern_gstep (v := .s x) g1.wf trivial h3
    have ds := decodeS_node hn2
    have dp2 := Link.decodeN_ext g2.ext dp
    obtain ⟨g3, hn3⟩ := intern_gstep (v := .n (.str p sh)) g2.wf
      (by simp only [Store.KidsOK, dp2, ds, Option.isSome_some, and_self]) h4
    refine ⟨g1.trans (g2.trans g3), ?_⟩
    rw [decodeN_node g3.wf hn3]
    simp only [decodeNView, Link.decodeN_ext g3.ext dp2, Link.decodeS_ext g3.ext ds, opt2]
  | .num pre k, s₀, s', h, hwf, hrun => by
    simp only [Ind.internName] at hrun
    obtain ⟨p, s1, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨g1, dp⟩ := internName_run pre hwf h1
    obtain ⟨g2, hn2⟩ := intern_gstep (v := .n (.num p k)) g1.wf
      (by simp only [Store.KidsOK, dp, Option.isSome_some]) h2
    refine ⟨g1.trans g2, ?_⟩
    rw [decodeN_node g2.wf hn2]
    simp only [decodeNView, Link.decodeN_ext g2.ext dp, Option.map_some]

theorem internLevel_run : ∀ (u : Level) {s₀ s' : σ} {h : Handle}, (IndCtx.store s₀).WF →
    internLevel u s₀ = .ok (h, s') → GStep s₀ s' ∧ (IndCtx.store s').decodeL h = some u
  | .zero, s₀, s', h, hwf, hrun => by
    simp only [Ind.internLevel] at hrun
    obtain ⟨g, hn⟩ := intern_gstep (v := .l .zero) hwf trivial hrun
    exact ⟨g, by rw [decodeL_node g.wf hn]; rfl⟩
  | .succ u, s₀, s', h, hwf, hrun => by
    simp only [Ind.internLevel] at hrun
    obtain ⟨a, s1, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨g1, da⟩ := internLevel_run u hwf h1
    obtain ⟨g2, hn2⟩ := intern_gstep (v := .l (.succ a)) g1.wf
      (by simp only [Store.KidsOK, da, Option.isSome_some]) h2
    refine ⟨g1.trans g2, ?_⟩
    rw [decodeL_node g2.wf hn2]
    simp only [decodeLView, Link.decodeL_ext g2.ext da, Option.map_some]
  | .max u v, s₀, s', h, hwf, hrun => by
    simp only [Ind.internLevel] at hrun
    obtain ⟨a, s1, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨g1, da⟩ := internLevel_run u hwf h1
    obtain ⟨b, s2, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨g2, db⟩ := internLevel_run v g1.wf h3
    have da2 := Link.decodeL_ext g2.ext da
    obtain ⟨g3, hn3⟩ := intern_gstep (v := .l (.max a b)) g2.wf
      (by simp only [Store.KidsOK, da2, db, Option.isSome_some, and_self]) h4
    refine ⟨g1.trans (g2.trans g3), ?_⟩
    rw [decodeL_node g3.wf hn3]
    simp only [decodeLView, Link.decodeL_ext g3.ext da2, Link.decodeL_ext g3.ext db, opt2]
  | .imax u v, s₀, s', h, hwf, hrun => by
    simp only [Ind.internLevel] at hrun
    obtain ⟨a, s1, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨g1, da⟩ := internLevel_run u hwf h1
    obtain ⟨b, s2, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨g2, db⟩ := internLevel_run v g1.wf h3
    have da2 := Link.decodeL_ext g2.ext da
    obtain ⟨g3, hn3⟩ := intern_gstep (v := .l (.imax a b)) g2.wf
      (by simp only [Store.KidsOK, da2, db, Option.isSome_some, and_self]) h4
    refine ⟨g1.trans (g2.trans g3), ?_⟩
    rw [decodeL_node g3.wf hn3]
    simp only [decodeLView, Link.decodeL_ext g3.ext da2, Link.decodeL_ext g3.ext db, opt2]
  | .param n, s₀, s', h, hwf, hrun => by
    simp only [Ind.internLevel] at hrun
    obtain ⟨p, s1, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨g1, dp⟩ := internName_run n hwf h1
    obtain ⟨g2, hn2⟩ := intern_gstep (v := .l (.param p)) g1.wf
      (by simp only [Store.KidsOK, dp, Option.isSome_some]) h2
    refine ⟨g1.trans g2, ?_⟩
    rw [decodeL_node g2.wf hn2]
    simp only [decodeLView, Link.decodeN_ext g2.ext dp, Option.map_some]

theorem mapM_internLevel_run : ∀ (us : List Level) {s₀ s' : σ} {hs : List Handle},
    (IndCtx.store s₀).WF → us.mapM internLevel s₀ = .ok (hs, s') →
      GStep s₀ s' ∧ hs.mapM (IndCtx.store s').decodeL = some us
  | [], s₀, s', hs, hwf, hrun => by
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GStep.refl hwf, rfl⟩
  | u :: us, s₀, s', hs, hwf, hrun => by
    rw [List.mapM_cons] at hrun
    obtain ⟨a, s1, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨g1, da⟩ := internLevel_run u hwf h1
    obtain ⟨as, s2, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨g2, das⟩ := mapM_internLevel_run us g1.wf h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨g1.trans g2, mapM_cons_some (Link.decodeL_ext g2.ext da) das⟩

theorem internLevels_run {us : List Level} {s₀ s' : σ} {h : Handle} (hwf : (IndCtx.store s₀).WF)
    (hrun : internLevels us s₀ = .ok (h, s')) : GStep s₀ s' ∧ (IndCtx.store s').decodeLs h = some us := by
  simp only [Ind.internLevels] at hrun
  obtain ⟨hs, s1, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨g1, dhs⟩ := mapM_internLevel_run us hwf h1
  obtain ⟨g2, hn2⟩ := intern_gstep (v := .ls hs) g1.wf (fun u hu => mapM_some_mem dhs u hu) h2
  refine ⟨g1.trans g2, ?_⟩
  rw [decodeLs_node g2.wf hn2]
  exact mapM_mono (fun _ _ hd => Link.decodeL_ext g2.ext hd) dhs

theorem paramLevels_go_run : ∀ (ns : List Handle) {s₀ s' : σ} {psv : List Name} {hs : List Handle},
    (IndCtx.store s₀).WF → ns.mapM (IndCtx.store s₀).decodeN = some psv →
    paramLevels.go ns s₀ = .ok (hs, s') →
      GStep s₀ s' ∧ hs.mapM (IndCtx.store s').decodeL = some (psv.map Level.param)
  | [], s₀, s', psv, hs, hwf, hd, hrun => by
    have := mapM_some_nil hd; subst this
    simp only [paramLevels.go] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GStep.refl hwf, rfl⟩
  | n :: ns, s₀, s', psv, hs, hwf, hd, hrun => by
    obtain ⟨x, xs, hx, hxs, rfl⟩ := mapM_some_cons hd
    simp only [paramLevels.go] at hrun
    obtain ⟨u, s1, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨g1, hn1⟩ := intern_gstep (v := .l (.param n)) hwf
      (by simp only [Store.KidsOK, hx, Option.isSome_some]) h1
    have du : (IndCtx.store s1).decodeL u = some (.param x) := by
      rw [decodeL_node g1.wf hn1]
      simp only [decodeLView, Link.decodeN_ext g1.ext hx, Option.map_some]
    obtain ⟨rest, s2, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨g2, drest⟩ := paramLevels_go_run ns g1.wf
      (mapM_mono (fun _ _ hd => Link.decodeN_ext g1.ext hd) hxs) h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨g1.trans g2, mapM_cons_some (Link.decodeL_ext g2.ext du) drest⟩

theorem internName_spec (s₀ : σ) (nm : Name) (hwf : (IndCtx.store s₀).WF) :
    ⦃fun s => s = s₀⦄ internName nm
    ⦃fun h s' => (IndCtx.store s').WF ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
        Link.Kept.Grows (IndCtx.store s₀) (IndCtx.store s') ∧
        (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
        (IndCtx.store s').decodeN h = some nm; ⊤⦄ := by
  apply triple_of_run_at
  intro h s' hrun
  obtain ⟨g, hd⟩ := internName_run nm hwf hrun
  exact ⟨g.wf, g.ext, g.grows, g.kok, hd⟩

end Law

end SpecsAux

variable {σ : Type} [IndCtx σ]

/-! ## Store facts (no state) -/

theorem denoteEList_cons {st : Store} {a : Handle} {as : List Handle}
    {zs : List Expr} (h : (a :: as).mapM st.decodeE = some zs) :
    ∃ x xs, st.decodeE a = some x ∧ as.mapM st.decodeE = some xs ∧ zs = x :: xs := by
  exact SpecsAux.mapM_some_cons h

theorem nameNodup_spec {st : Store} (hwf : st.WF) :
    ∀ (ns : List Handle) (xs : List Name),
      ns.mapM st.decodeN = some xs → nameNodup ns = ConLeche.Name.nodup xs := by
  intro ns
  induction ns with
  | nil => intro xs h; have := SpecsAux.mapM_some_nil h; subst this; rfl
  | cons n ns ih =>
    intro xs h
    obtain ⟨x, xs', hx, hxs, rfl⟩ := SpecsAux.mapM_some_cons h
    simp only [nameNodup, ConLeche.Name.nodup, ih xs' hxs, SpecsAux.contains_decodeN hwf hx ns xs' hxs]

theorem denoteNList_inj {st : Store} (hwf : st.WF) :
    ∀ (as bs : List Handle) (xs : List Name),
      as.mapM st.decodeN = some xs → bs.mapM st.decodeN = some xs → as = bs := by
  exact SpecsAux.mapM_inj (fun _ _ _ ha hb => Link.decodeN_inj hwf ha hb)

theorem denoteNList_length {st : Store} :
    ∀ (hs : List Handle) (xs : List Name),
      hs.mapM st.decodeN = some xs → hs.length = xs.length := by
  exact SpecsAux.mapM_length

theorem beq_of_denoteE {st : Store} (hwf : st.WF) {i j : Handle}
    {x y : Expr} (hi : st.decodeE i = some x) (hj : st.decodeE j = some y) :
    (i == j) = (x == y) := by
  exact (Link.beq_decodeE hwf hi hj).symm

theorem beq_handle_eq {st : Store} (hwf : st.WF) {c n : Handle}
    {nm y : Name} (hn : st.decodeN c = some nm)
    (hy : st.decodeN n = some y) : (c == n) = (nm == y) := by
  exact (Link.beq_decodeN hwf hn hy).symm

theorem beq_of_denoteEList {st : Store} (hwf : st.WF)
    {as bs : List Handle} {xs ys : List Expr}
    (ha : as.mapM st.decodeE = some xs)
    (hb : bs.mapM st.decodeE = some ys) : (as == bs) = (xs == ys) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl; rw [ha] at hb; exact Option.some.inj hb
  · rintro rfl; exact SpecsAux.mapM_inj (fun _ _ _ ha hb => Link.decodeE_inj hwf ha hb) _ _ _ ha hb

theorem denoteNL_toList {st : Store} :
    ∀ (hs : List Handle) (xs : List Name),
      SpecsAux.denoteNL st hs xs → hs.mapM st.decodeN = some xs := by
  intro hs
  induction hs with
  | nil => intro xs h; cases xs with | nil => rfl | cons _ _ => exact h.elim
  | cons a as ih =>
    intro xs h
    cases xs with
    | nil => exact h.elim
    | cons y ys => exact SpecsAux.mapM_cons_some h.1 (ih ys h.2)

theorem Core.denoteCV_inv {st : Store} {v : CValH} {c : ConstantVal}
    (h : st.decCV v = some c) :
    st.decodeN v.name = some c.name ∧
      v.levelParams.mapM st.decodeN = some c.levelParams ∧
      st.decodeE v.type = some c.type := by
  simp only [Store.decCV, Store.decNs] at h
  cases h1 : st.decodeN v.name with
  | none => simp [h1] at h
  | some n =>
    cases h2 : v.lps.mapM st.decodeN with
    | none => simp [h1, h2] at h
    | some ls =>
      cases h3 : st.decodeE v.type with
      | none => simp [h1, h2, h3] at h
      | some ty =>
        simp [h1, h2, h3] at h
        subst h
        exact ⟨rfl, h2, rfl⟩

theorem Core.denoteCI_ctorInfo_inv {st : Store} {v : CValH} {nP nF : Nat} {T : Handle}
    {c : ConstantInfo}
    (h : st.decCI (.ctorInfo v nP nF T) = some c) :
    ∃ cv, st.decCV v = some cv ∧
      c = .ctorInfo cv nP nF ((st.decodeN T).getD default) := by
  simp only [Store.decCI] at h
  cases h1 : st.decCV v with
  | none => simp [h1] at h
  | some cv =>
    cases h2 : st.decodeN T with
    | none => simp [h1, h2] at h
    | some t =>
      simp [h1, h2] at h
      exact ⟨cv, rfl, by rw [← h]; rfl⟩

theorem Core.InstLVec.push {st : Store} {acc : Array Handle} {ws : List Expr}
    {a : Handle} {x : Expr} (h : acc.toList.mapM st.decodeE = some ws.reverse)
    (hx : st.decodeE a = some x) : (acc.push a).toList.mapM st.decodeE = some (x :: ws).reverse := by
  simp [Array.toList_push, List.mapM_append, h, hx]

def Core.denoteLO (st : Store) : Option Handle → Option (Option Level)
  | none => some none
  | some j => (st.decodeL j).map some

def FindRel (st : Store) (x : Option CInfoH) (y : Option ConstantInfo) : Prop :=
  (x = none ∧ y = none) ∨
    ∃ ci c, x = some ci ∧ y = some c ∧ st.decCI ci = some c

/-! ## The failure primitives -/

theorem fail_wp {α : Type} (e : Ind.CheckError) (Q : α → σ → Prop) :
    ⦃fun _ => True⦄ (fail e : AM σ α) ⦃Q; ⊤⦄ := by
  refine ⟨fun s _ => ?_⟩
  have hf : (fail e : AM σ α).run s = .error e.exit := rfl
  rw [Std.WP.StateT.wp_apply_eq, hf, Except.wp_apply_eq, Lean.Order.pushExcept_error, Lean.Order.top_apply, Lean.Order.top_prop_eq]; trivial

theorem failDanglingE_wp {α : Type} (Q : α → σ → Prop) :
    ⦃fun _ => True⦄ (failDanglingE : AM σ α) ⦃Q; ⊤⦄ := by
  exact fail_wp _ Q

/-! ## The views -/

theorem view_run {s s' : σ} {h : Handle} {v : NodeE}
    (hrun : view h s = .ok (v, s')) : s' = s ∧ (IndCtx.store s).viewE? h = some v := by
  simp only [view, getStore, fail, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => simp only [hv] at hrun; exact nomatch hrun
  | some w => simp only [hv, StateT.pure] at hrun; cases hrun; exact ⟨rfl, rfl⟩

theorem viewApp_spec (s₀ : σ) (h : Handle) :
    ⦃fun s => s = s₀⦄ viewApp h
    ⦃fun r s' => s' = s₀ ∧ r = SpecsAux.viewAppS (IndCtx.store s₀) h; ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro r s' hrun
  simp only [viewApp, SpecsAux.viewAppS, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun ⊢
  cases hv : (IndCtx.store s₀).viewE? h with
  | none => simp only [hv, StateT.pure] at hrun ⊢; cases hrun; exact ⟨rfl, rfl⟩
  | some v => cases v <;> simp only [hv, StateT.pure] at hrun ⊢ <;> cases hrun <;> exact ⟨rfl, rfl⟩

theorem viewBVar_spec (s₀ : σ) (h : Handle) :
    ⦃fun s => s = s₀⦄ viewBVar h
    ⦃fun r s' => s' = s₀ ∧ r = SpecsAux.viewBVarS (IndCtx.store s₀) h; ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro r s' hrun
  simp only [viewBVar, SpecsAux.viewBVarS, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun ⊢
  cases hv : (IndCtx.store s₀).viewE? h with
  | none => simp only [hv, StateT.pure] at hrun ⊢; cases hrun; exact ⟨rfl, rfl⟩
  | some v => cases v <;> simp only [hv, StateT.pure] at hrun ⊢ <;> cases hrun <;> exact ⟨rfl, rfl⟩

theorem viewSort_spec (s₀ : σ) (h : Handle) :
    ⦃fun s => s = s₀⦄ viewSort h
    ⦃fun r s' => s' = s₀ ∧ r = SpecsAux.viewSortS (IndCtx.store s₀) h; ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro r s' hrun
  simp only [viewSort, SpecsAux.viewSortS, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun ⊢
  cases hv : (IndCtx.store s₀).viewE? h with
  | none => simp only [hv, StateT.pure] at hrun ⊢; cases hrun; exact ⟨rfl, rfl⟩
  | some v => cases v <;> simp only [hv, StateT.pure] at hrun ⊢ <;> cases hrun <;> exact ⟨rfl, rfl⟩

theorem viewConst_spec (s₀ : σ) (h : Handle) :
    ⦃fun s => s = s₀⦄ viewConst h
    ⦃fun r s' => s' = s₀ ∧ r = SpecsAux.viewConstS (IndCtx.store s₀) h; ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro r s' hrun
  simp only [viewConst, SpecsAux.viewConstS, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun ⊢
  cases hv : (IndCtx.store s₀).viewE? h with
  | none => simp only [hv, StateT.pure] at hrun ⊢; cases hrun; exact ⟨rfl, rfl⟩
  | some v => cases v <;> simp only [hv, StateT.pure] at hrun ⊢ <;> cases hrun <;> exact ⟨rfl, rfl⟩

theorem viewFVarIdx_spec (s₀ : σ) (h : Handle) :
    ⦃fun s => s = s₀⦄ viewFVarIdx h
    ⦃fun r s' => s' = s₀ ∧ r = SpecsAux.viewFVarIdxS (IndCtx.store s₀) h; ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro r s' hrun
  simp only [viewFVarIdx, SpecsAux.viewFVarIdxS, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun ⊢
  cases hv : (IndCtx.store s₀).viewE? h with
  | none => simp only [hv, StateT.pure] at hrun ⊢; cases hrun; exact ⟨rfl, rfl⟩
  | some v => cases v <;> simp only [hv, StateT.pure] at hrun ⊢ <;> cases hrun <;> exact ⟨rfl, rfl⟩

theorem viewLet_spec (s₀ : σ) (h : Handle) :
    ⦃fun s => s = s₀⦄ viewLet h
    ⦃fun r s' => s' = s₀ ∧ r = SpecsAux.viewLetS (IndCtx.store s₀) h; ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro r s' hrun
  simp only [viewLet, SpecsAux.viewLetS, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun ⊢
  cases hv : (IndCtx.store s₀).viewE? h with
  | none => simp only [hv, StateT.pure] at hrun ⊢; cases hrun; exact ⟨rfl, rfl⟩
  | some v => cases v <;> simp only [hv, StateT.pure] at hrun ⊢ <;> cases hrun <;> exact ⟨rfl, rfl⟩

theorem viewProj_spec (s₀ : σ) (h : Handle) :
    ⦃fun s => s = s₀⦄ viewProj h
    ⦃fun r s' => s' = s₀ ∧ r = SpecsAux.viewProjS (IndCtx.store s₀) h; ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro r s' hrun
  simp only [viewProj, SpecsAux.viewProjS, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun ⊢
  cases hv : (IndCtx.store s₀).viewE? h with
  | none => simp only [hv, StateT.pure] at hrun ⊢; cases hrun; exact ⟨rfl, rfl⟩
  | some v => cases v <;> simp only [hv, StateT.pure] at hrun ⊢ <;> cases hrun <;> exact ⟨rfl, rfl⟩

theorem viewBind_spec (s₀ : σ) (h : Handle) :
    ⦃fun s => s = s₀⦄ viewBind h
    ⦃fun r s' => s' = s₀ ∧ r = SpecsAux.viewBindS (IndCtx.store s₀) h; ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro r s' hrun
  simp only [viewBind, SpecsAux.viewBindS, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun ⊢
  cases hv : (IndCtx.store s₀).viewE? h with
  | none => simp only [hv, StateT.pure] at hrun ⊢; cases hrun; exact ⟨rfl, rfl⟩
  | some v => cases v <;> simp only [hv, StateT.pure] at hrun ⊢ <;> cases hrun <;> exact ⟨rfl, rfl⟩

theorem viewLs_spec (s₀ : σ) (h : Handle) :
    ⦃fun s => s = s₀⦄ viewLs h
    ⦃fun v s' => s' = s₀ ∧ (IndCtx.store s₀).viewLs? h = some v; ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro r s' hrun
  simp only [viewLs, failDanglingLs, fail, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hv : (IndCtx.store s₀).viewLs? h with
  | none => simp only [hv] at hrun; exact nomatch hrun
  | some w => simp only [hv, StateT.pure] at hrun; cases hrun; exact ⟨rfl, rfl⟩

theorem viewLsLen_spec (s₀ : σ) (h : Handle) :
    ⦃fun s => s = s₀⦄ viewLsLen h
    ⦃fun r s' => s' = s₀ ∧ r = (IndCtx.store s₀).lsLen? h; ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro r s' hrun
  simp only [viewLsLen, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hrun; exact ⟨rfl, rfl⟩

/-! ## Words -/

theorem addWord_run {a b r : Nat} {s s' : σ}
    (hrun : addWord a b s = .ok (r, s')) : s' = s ∧ r = a + b := by
  unfold addWord at hrun
  split at hrun
  · exact nomatch hrun
  · cases hrun; exact ⟨rfl, rfl⟩

/-! ## Read-backs -/

theorem Core.readLevelM_frame {s s' : σ} {h : Handle} {l : Level}
    (hrun : readLevelM h s = .ok (l, s')) :
    IndCtx.store s' = IndCtx.store s ∧ s' = s := by
  simp only [readLevelM, getStore, fail, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hv : (IndCtx.store s).decodeL h with
  | none => simp only [hv] at hrun; exact nomatch hrun
  | some w => simp only [hv, StateT.pure] at hrun; cases hrun; exact ⟨rfl, rfl⟩

theorem Core.readLevelM_denote {s s' : σ} {h : Handle} {l : Level}
    (hrun : readLevelM h s = .ok (l, s')) :
    (IndCtx.store s).decodeL h = some l ∧ s' = s := by
  simp only [readLevelM, getStore, fail, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hv : (IndCtx.store s).decodeL h with
  | none => simp only [hv] at hrun; exact nomatch hrun
  | some w => simp only [hv, StateT.pure] at hrun; cases hrun; exact ⟨rfl, rfl⟩

theorem SpecsAux.readNameM_run' {s s' : σ} {h : Handle} {n : Name}
    (hrun : readNameM h s = .ok (n, s')) : (IndCtx.store s).decodeN h = some n ∧ s' = s := by
  simp only [readNameM, getStore, fail, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hv : (IndCtx.store s).decodeN h with
  | none => simp only [hv] at hrun; exact nomatch hrun
  | some w => simp only [hv, StateT.pure] at hrun; cases hrun; exact ⟨rfl, rfl⟩

theorem SpecsAux.readLevelsM_run' {s s' : σ} {h : Handle} {us : List Level}
    (hrun : readLevelsM h s = .ok (us, s')) : (IndCtx.store s).decodeLs h = some us ∧ s' = s := by
  simp only [readLevelsM, failDanglingLs, getStore, fail, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hv : (IndCtx.store s).decodeLs h with
  | none => simp only [hv] at hrun; exact nomatch hrun
  | some w => simp only [hv, StateT.pure] at hrun; cases hrun; exact ⟨rfl, rfl⟩

theorem SpecsAux.mapM_readNameM_run' : ∀ {ks : List Handle} {s s' : σ} {xs : List Name},
    ks.mapM readNameM s = .ok (xs, s') → s' = s ∧ ks.mapM (IndCtx.store s).decodeN = some xs
  | [], s, s', xs, h => by
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := SpecsAux.pure_ok' h
    exact ⟨rfl, rfl⟩
  | k :: ks, s, s', xs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨x, s1, h1, h2⟩ := SpecsAux.bind_ok' h
    obtain ⟨d1, e1⟩ := SpecsAux.readNameM_run' h1
    subst s1
    obtain ⟨ys, s2, h3, h4⟩ := SpecsAux.bind_ok' h2
    obtain ⟨e2, d2⟩ := SpecsAux.mapM_readNameM_run' h3
    subst s2
    obtain ⟨rfl, e3⟩ := SpecsAux.pure_ok' h4
    subst s'
    exact ⟨rfl, SpecsAux.mapM_cons_some d1 d2⟩

/-- The memo invariant of `allLevelParamsDefinedGoSh`: every entry is the model's answer at a
handle that decodes. -/
def SpecsAux.ALPMemoOK (st : Store) (ks : List Name) (memo : Std.HashMap Handle Bool) : Prop :=
  ∀ k b, memo[k]? = some b → ∃ x, st.decodeE k = some x ∧ b = Expr.allLevelParamsDefined ks x

/-- The memo step of `allLevelParamsDefinedGoSh`: the answer is inserted at `h`. -/
theorem SpecsAux.alp_finish {st : Store} {ks : List Name} {h : Handle} {x : Expr}
    {p : Bool × Std.HashMap Handle Bool} {b : Bool} {memo' : Std.HashMap Handle Bool}
    {s s1 s' : σ} (hd : st.decodeE h = some x)
    (h2 : (pure (p.1, p.2.insert h p.1) : AM σ (Bool × Std.HashMap Handle Bool)) s1 =
      .ok ((b, memo'), s'))
    (hp : s1 = s ∧ p.1 = Expr.allLevelParamsDefined ks x ∧ SpecsAux.ALPMemoOK st ks p.2) :
    s' = s ∧ b = Expr.allLevelParamsDefined ks x ∧ SpecsAux.ALPMemoOK st ks memo' := by
  obtain ⟨hb, e1⟩ := SpecsAux.pure_ok' h2
  simp only [Prod.mk.injEq] at hb
  obtain ⟨e2, e3⟩ := hb
  subst b memo' s'
  obtain ⟨e4, hp1, hp2⟩ := hp
  subst s1
  refine ⟨rfl, hp1, ?_⟩
  intro k c hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hkh
    have hk' : h = k := by simpa using hkh
    subst hk'
    cases hk
    exact ⟨x, hd, hp1⟩
  · exact hp2 k c hk

/-- One run of `allLevelParamsDefinedGoSh`: reads only, answers the model's
`Expr.allLevelParamsDefined`, keeps the memo invariant. -/
theorem SpecsAux.alpGo_run (ks : List Name) : ∀ (fuel : Nat) {memo memo' : Std.HashMap Handle Bool}
    {h : Handle} {x : Expr} {b : Bool} {s s' : σ},
    (IndCtx.store s).WF → SpecsAux.ALPMemoOK (IndCtx.store s) ks memo →
    (IndCtx.store s).decodeE h = some x →
    allLevelParamsDefinedGoSh ks memo fuel h s = .ok ((b, memo'), s') →
    s' = s ∧ b = Expr.allLevelParamsDefined ks x ∧ SpecsAux.ALPMemoOK (IndCtx.store s) ks memo'
  | 0, memo, memo', h, x, b, s, s', _, _, _, hrun => by
    simp only [allLevelParamsDefinedGoSh, fail] at hrun; exact nomatch hrun
  | fuel + 1, memo, memo', h, x, b, s, s', hwf, hm, hd, hrun => by
    simp only [allLevelParamsDefinedGoSh] at hrun
    cases hmh : memo[h]? with
    | some r =>
      simp only [hmh] at hrun
      obtain ⟨hb, e1⟩ := SpecsAux.pure_ok' hrun
      subst s'
      simp only [Prod.mk.injEq] at hb
      obtain ⟨e2, e3⟩ := hb
      subst b memo'
      obtain ⟨x', hx', hr⟩ := hm h r hmh
      rw [hd] at hx'; cases hx'
      exact ⟨rfl, hr, hm⟩
    | none =>
      simp only [hmh] at hrun
      obtain ⟨v, s2, h3, h4⟩ := SpecsAux.bind_ok' hrun
      obtain ⟨e2, hv⟩ := view_run h3
      subst s2
      have hd' := Link.decodeE_of_view hwf hv
      rw [hd] at hd'
      have IH : ∀ {memo memo' : Std.HashMap Handle Bool} {h : Handle} {x : Expr} {b : Bool}
          {s' : σ}, SpecsAux.ALPMemoOK (IndCtx.store s) ks memo →
          (IndCtx.store s).decodeE h = some x →
          allLevelParamsDefinedGoSh ks memo fuel h s = .ok ((b, memo'), s') →
          s' = s ∧ b = Expr.allLevelParamsDefined ks x ∧
            SpecsAux.ALPMemoOK (IndCtx.store s) ks memo' :=
        fun hm1 hd1 hr1 => SpecsAux.alpGo_run ks fuel hwf hm1 hd1 hr1
      cases v with
      | bvar i =>
        dsimp only at hd' h4
        obtain ⟨p, s1, h7, h2⟩ := SpecsAux.bind_ok' h4
        refine SpecsAux.alp_finish hd h2 ?_
        obtain ⟨rfl, e4⟩ := SpecsAux.pure_ok' h7
        subst s1
        cases hd'
        exact ⟨rfl, by simp [ConLeche.Expr.allLevelParamsDefined], hm⟩
      | natLit n =>
        dsimp only at hd' h4
        obtain ⟨p, s1, h7, h2⟩ := SpecsAux.bind_ok' h4
        refine SpecsAux.alp_finish hd h2 ?_
        obtain ⟨rfl, e4⟩ := SpecsAux.pure_ok' h7
        subst s1
        cases hd'
        exact ⟨rfl, by simp [ConLeche.Expr.allLevelParamsDefined], hm⟩
      | strLit y =>
        dsimp only at hd' h4
        obtain ⟨str, -, rfl⟩ := decodeE_bytesLit hv hd
        obtain ⟨p, s1, h7, h2⟩ := SpecsAux.bind_ok' h4
        refine SpecsAux.alp_finish hd h2 ?_
        obtain ⟨rfl, e4⟩ := SpecsAux.pure_ok' h7
        subst s1
        exact ⟨rfl, by simp [ConLeche.Expr.allLevelParamsDefined], hm⟩
      | sort u =>
        dsimp only at hd' h4
        obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hd'.symm
        obtain ⟨l', s3, h5, h6⟩ := SpecsAux.bind_ok' h4
        obtain ⟨hl', e3⟩ := Core.readLevelM_denote h5
        subst s3
        rw [hl] at hl'; cases hl'
        obtain ⟨p, s1, h7, h2⟩ := SpecsAux.bind_ok' h6
        refine SpecsAux.alp_finish hd h2 ?_
        obtain ⟨rfl, e4⟩ := SpecsAux.pure_ok' h7
        subst s1
        exact ⟨rfl, by simp [ConLeche.Expr.allLevelParamsDefined], hm⟩
      | const n us =>
        dsimp only at hd' h4
        obtain ⟨nn, ls, -, hls, rfl⟩ := Link.opt2_eq_some.mp hd'.symm
        obtain ⟨ls', s3, h5, h6⟩ := SpecsAux.bind_ok' h4
        obtain ⟨hls', e3⟩ := SpecsAux.readLevelsM_run' h5
        subst s3
        rw [hls] at hls'; cases hls'
        obtain ⟨p, s1, h7, h2⟩ := SpecsAux.bind_ok' h6
        refine SpecsAux.alp_finish hd h2 ?_
        obtain ⟨rfl, e4⟩ := SpecsAux.pure_ok' h7
        subst s1
        exact ⟨rfl, by simp [ConLeche.Expr.allLevelParamsDefined], hm⟩
      | fvar idx t =>
        dsimp only at hd' h4
        obtain ⟨xt, ht, rfl⟩ := Option.map_eq_some_iff.mp hd'.symm
        obtain ⟨p, s1, h7, h2⟩ := SpecsAux.bind_ok' h4
        refine SpecsAux.alp_finish hd h2 ?_
        obtain ⟨pb, pm⟩ := p
        obtain ⟨e5, hq9, hq10⟩ := IH hm ht h7
        subst s1
        exact ⟨rfl, by simp [ConLeche.Expr.allLevelParamsDefined, hq9], hq10⟩
      | proj sn i y =>
        dsimp only at hd' h4
        obtain ⟨n, xe, -, he, rfl⟩ := Link.opt2_eq_some.mp hd'.symm
        obtain ⟨p, s1, h7, h2⟩ := SpecsAux.bind_ok' h4
        refine SpecsAux.alp_finish hd h2 ?_
        obtain ⟨pb, pm⟩ := p
        obtain ⟨e5, hq9, hq10⟩ := IH hm he h7
        subst s1
        exact ⟨rfl, by simp [ConLeche.Expr.allLevelParamsDefined, hq9], hq10⟩
      | app f a =>
        dsimp only at hd' h4
        obtain ⟨xf, xa, hf, ha, rfl⟩ := Link.opt2_eq_some.mp hd'.symm
        obtain ⟨⟨b1, m1⟩, s3, h5, h6⟩ := SpecsAux.bind_ok' h4
        obtain ⟨e3, hq1, hq2⟩ := IH hm hf h5
        subst s3
        try dsimp only at h6
        cases b1 with
        | false =>
          simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at h6
          obtain ⟨p, s1, h7, h2⟩ := SpecsAux.bind_ok' h6
          refine SpecsAux.alp_finish hd h2 ?_
          obtain ⟨rfl, e4⟩ := SpecsAux.pure_ok' h7
          subst s1
          exact ⟨rfl, by simp [ConLeche.Expr.allLevelParamsDefined, ← hq1], hq2⟩
        | true =>
          simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at h6
          obtain ⟨p, s1, h7, h2⟩ := SpecsAux.bind_ok' h6
          refine SpecsAux.alp_finish hd h2 ?_
          obtain ⟨pb, pm⟩ := p
          obtain ⟨e5, hq9, hq10⟩ := IH hq2 ha h7
          subst s1
          exact ⟨rfl, by simp [ConLeche.Expr.allLevelParamsDefined, ← hq1, hq9], hq10⟩
      | lam t bb =>
        dsimp only at hd' h4
        obtain ⟨xt, xb, ht, hb, rfl⟩ := Link.opt2_eq_some.mp hd'.symm
        obtain ⟨⟨b1, m1⟩, s3, h5, h6⟩ := SpecsAux.bind_ok' h4
        obtain ⟨e3, hq1, hq2⟩ := IH hm ht h5
        subst s3
        try dsimp only at h6
        cases b1 with
        | true =>
          simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at h6
          obtain ⟨p, s1, h7, h2⟩ := SpecsAux.bind_ok' h6
          refine SpecsAux.alp_finish hd h2 ?_
          obtain ⟨pb, pm⟩ := p
          obtain ⟨e5, hq9, hq10⟩ := IH hq2 hb h7
          subst s1
          exact ⟨rfl, by simp [ConLeche.Expr.allLevelParamsDefined, ← hq1, hq9], hq10⟩
        | false =>
          simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at h6
          obtain ⟨p, s1, h7, h2⟩ := SpecsAux.bind_ok' h6
          refine SpecsAux.alp_finish hd h2 ?_
          obtain ⟨rfl, e4⟩ := SpecsAux.pure_ok' h7
          subst s1
          exact ⟨rfl, by simp [ConLeche.Expr.allLevelParamsDefined, ← hq1], hq2⟩
      | forallE t bb =>
        dsimp only at hd' h4
        obtain ⟨xt, xb, ht, hb, rfl⟩ := Link.opt2_eq_some.mp hd'.symm
        obtain ⟨⟨b1, m1⟩, s3, h5, h6⟩ := SpecsAux.bind_ok' h4
        obtain ⟨e3, hq1, hq2⟩ := IH hm ht h5
        subst s3
        try dsimp only at h6
        cases b1 with
        | true =>
          simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at h6
          obtain ⟨p, s1, h7, h2⟩ := SpecsAux.bind_ok' h6
          refine SpecsAux.alp_finish hd h2 ?_
          obtain ⟨pb, pm⟩ := p
          obtain ⟨e5, hq9, hq10⟩ := IH hq2 hb h7
          subst s1
          exact ⟨rfl, by simp [ConLeche.Expr.allLevelParamsDefined, ← hq1, hq9], hq10⟩
        | false =>
          simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at h6
          obtain ⟨p, s1, h7, h2⟩ := SpecsAux.bind_ok' h6
          refine SpecsAux.alp_finish hd h2 ?_
          obtain ⟨rfl, e4⟩ := SpecsAux.pure_ok' h7
          subst s1
          exact ⟨rfl, by simp [ConLeche.Expr.allLevelParamsDefined, ← hq1], hq2⟩
      | letE t w bb =>
        dsimp only at hd' h4
        obtain ⟨xt, xw, xb, ht, hw, hb, rfl⟩ := Link.opt3_eq_some.mp hd'.symm
        obtain ⟨⟨b1, m1⟩, s3, h5, h6⟩ := SpecsAux.bind_ok' h4
        obtain ⟨e3, hq1, hq2⟩ := IH hm ht h5
        subst s3
        try dsimp only at h6
        cases b1 with
        | true =>
          simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at h6
          obtain ⟨⟨b2, m2⟩, s4, h8, h9⟩ := SpecsAux.bind_ok' h6
          obtain ⟨e4, hq3, hq4⟩ := IH hq2 hw h8
          subst s4
          try dsimp only at h9
          cases b2 with
          | true =>
            simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at h9
            obtain ⟨p, s1, h7, h2⟩ := SpecsAux.bind_ok' h9
            refine SpecsAux.alp_finish hd h2 ?_
            obtain ⟨pb, pm⟩ := p
            obtain ⟨e5, hq9, hq10⟩ := IH hq4 hb h7
            subst s1
            exact ⟨rfl, by simp [ConLeche.Expr.allLevelParamsDefined, ← hq1, ← hq3, hq9], hq10⟩
          | false =>
            simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at h9
            obtain ⟨p, s1, h7, h2⟩ := SpecsAux.bind_ok' h9
            refine SpecsAux.alp_finish hd h2 ?_
            obtain ⟨rfl, e4⟩ := SpecsAux.pure_ok' h7
            subst s1
            exact ⟨rfl, by simp [ConLeche.Expr.allLevelParamsDefined, ← hq1, ← hq3], hq4⟩
        | false =>
          simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at h6
          obtain ⟨p, s1, h7, h2⟩ := SpecsAux.bind_ok' h6
          refine SpecsAux.alp_finish hd h2 ?_
          obtain ⟨rfl, e4⟩ := SpecsAux.pure_ok' h7
          subst s1
          exact ⟨rfl, by simp [ConLeche.Expr.allLevelParamsDefined, ← hq1], hq2⟩

theorem allLevelParamsDefined_run {lps : List Handle} {ks : List Name}
    {e : Handle} {x : Expr} {r : Bool} {s s' : σ} (hok : StateOK s)
    (hlps : lps.mapM (IndCtx.store s).decodeN = some ks)
    (hd : (IndCtx.store s).decodeE e = some x)
    (hrun : allLevelParamsDefined lps e s = .ok (r, s')) :
    IndCtx.store s' = IndCtx.store s ∧ s' = s ∧ r = Expr.allLevelParamsDefined ks x := by
  simp only [Ind.allLevelParamsDefined] at hrun
  obtain ⟨xs, s1, h1, h2⟩ := SpecsAux.bind_ok' hrun
  obtain ⟨e1, hxs⟩ := SpecsAux.mapM_readNameM_run' h1
  subst s1
  have e0 : xs = ks := Option.some.inj (hxs.symm.trans hlps)
  subst xs
  obtain ⟨⟨b, m⟩, s2, h3, h4⟩ := SpecsAux.bind_ok' h2
  obtain ⟨e2, hb, -⟩ := SpecsAux.alpGo_run ks coreWalkFuel hok.wf
    (fun k c hk => by simp at hk) hd h3
  subst s2
  obtain ⟨rfl, e3⟩ := SpecsAux.pure_ok' h4
  subst s'
  exact ⟨rfl, rfl, hb⟩

theorem Core.formerResSort_specS (s₀ : σ) (ty : Handle) (tyP : Expr)
    (hok : StateOK s₀) (hty : (IndCtx.store s₀).decodeE ty = some tyP) :
    ⦃fun s => s = s₀⦄ formerResSortSh ty
    ⦃fun r s' => s' = s₀ ∧ r.isSome = (ConLeche.formerResSort tyP).isSome ∧
        Core.denoteLO (IndCtx.store s₀) r = some (ConLeche.formerResSort tyP); ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro r s' hrun
  simp only [formerResSortSh] at hrun
  obtain ⟨pr, s1, h1, h2⟩ := SpecsAux.bind_ok' hrun
  obtain ⟨e1, hpr⟩ := SpecsAux.piResult_run _ hok.wf hty h1
  subst e1
  obtain ⟨t, s2, h3, h4⟩ := SpecsAux.bind_ok' h2
  obtain ⟨e2, v, hv, rfl⟩ := SpecsAux.tagOf_run h3
  subst e2
  have hde := Link.decodeE_of_view hok.wf hv
  rw [hpr] at hde
  by_cases ht : (SpecsAux.tagOfNode v == ETag.sort) = true
  · rw [if_pos ht] at h4
    cases v <;> simp [SpecsAux.tagOfNode] at ht
    rename_i u
    obtain ⟨x, s3, h5, h6⟩ := SpecsAux.bind_ok' h4
    obtain ⟨e3, rfl⟩ := SpecsAux.viewSort_run' h5
    subst e3
    simp only [SpecsAux.viewSortS, hv] at h6
    obtain ⟨rfl, rfl⟩ := SpecsAux.pure_ok' h6
    obtain ⟨lu, hu, hlu⟩ := Option.map_eq_some_iff.mp hde.symm
    have hf : ConLeche.formerResSort tyP = some lu := by
      simp only [ConLeche.formerResSort, ← hlu]
    refine ⟨rfl, by rw [hf]; rfl, ?_⟩
    rw [hf]; simp [Core.denoteLO, hu]
  · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h4
    obtain ⟨rfl, rfl⟩ := SpecsAux.pure_ok' h4
    have hf : ConLeche.formerResSort tyP = none := by
      unfold ConLeche.formerResSort
      split
      · rename_i l hl
        rw [hl] at hpr
        obtain ⟨uh, hv', -, -⟩ := Link.decodeE_sort_inv hpr
        rw [hv] at hv'; cases hv'
        simp [SpecsAux.tagOfNode] at ht
      · rfl
    refine ⟨rfl, by rw [hf]; rfl, by rw [hf]; rfl⟩

/-! ## Environment lookups -/

theorem IFEnvOK.find_isSome {env : Env} {fe : EnvV} {s : σ}
    (hok : StateOK s) (h : EnvOKV (IndCtx.store s) fe env) {n : Handle} {nm : Name}
    (hd : (IndCtx.store s).decodeN n = some nm) :
    (fe.findV (IndCtx.store s) n).isSome = (env.find? nm).isSome := by
  exact Link.findV_isSome_iff h hd

theorem IFEnvOK.findTable_isSome {env : Env} {fe : EnvV} {s : σ}
    (hok : StateOK s) (h : EnvOKV (IndCtx.store s) fe env) {n : Handle} {nm : Name}
    (hd : (IndCtx.store s).decodeN n = some nm) :
    (fe.findTableV (IndCtx.store s) n).isSome = (env.findTable? nm).isSome := by
  have hwf := hok.wf
  simp only [EnvV.findTableV, ConLeche.Env.findTable?, Link.findV_isSome_iff h hd]
  by_cases hc : (env.find? nm).isSome = true
  · simp only [hc, ite_true, List.isSome_find?, List.any_reverse]
    have hd' := h.decode
    simp only [EnvV.decode, EnvT.decode] at hd'
    cases h1 : fe.base.consts.toList.mapM (IndCtx.store s).decCI with
    | none => simp [h1] at hd'
    | some cs =>
      cases h2 : fe.base.tables.toList.mapM (IndCtx.store s).decPT with
      | none => simp [h1, h2] at hd'
      | some ts =>
        cases h3 : fe.ovl.mapM (IndCtx.store s).decCI with
        | none => simp [h1, h2, h3] at hd'
        | some os =>
          simp [h1, h2, h3] at hd'
          subst hd'
          simp only [List.any_reverse]
          exact SpecsAux.mapM_any (fun pt t hpt =>
            (Link.beq_decodeN hwf (SpecsAux.decPT_structName hpt) hd).symm) _ _ h2
  · simp [hc]

theorem IFEnvOK.findRel {env : Env} {fe : EnvV} {s : σ}
    (hok : StateOK s) (h : EnvOKV (IndCtx.store s) fe env) {n : Handle} {nm : Name}
    (hd : (IndCtx.store s).decodeN n = some nm) :
    FindRel (IndCtx.store s) (fe.findV (IndCtx.store s) n) (env.find? nm) := by
  have hf := h.find n nm hd
  cases hc : fe.findV (IndCtx.store s) n with
  | none => rw [hc] at hf; exact Or.inl ⟨rfl, by simpa using hf.symm⟩
  | some ci =>
    have hs := Link.findV_decCI_isSome h hc
    rw [hc] at hf
    obtain ⟨c, hcd⟩ := Option.isSome_iff_exists.mp hs
    rw [Option.bind_some, hcd] at hf
    exact Or.inr ⟨ci, c, rfl, hf.symm, hcd⟩

section Law

variable [IndLaw σ]

/-! ## Interning -/

theorem internE_spec (s₀ : σ) (w : NodeE)
    (hwf : (IndCtx.store s₀).WF) (hv : (IndCtx.store s₀).KidsOK (.e w)) :
    ⦃fun s => s = s₀⦄ internE w
    ⦃fun h s' => (IndCtx.store s').WF ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
        Link.Kept.Grows (IndCtx.store s₀) (IndCtx.store s') ∧
        (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
        (IndCtx.store s').viewE? h = some w ∧
        (IndCtx.store s').decodeE h = SpecsAux.decodeEView (IndCtx.store s') h w; ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro h s' hrun
  obtain ⟨hwf', hx, hg, hk, hn⟩ := SpecsAux.intern_run hwf hv hrun
  have hview := Link.viewE_of_node hn
  refine ⟨hwf', hx, hg, hk, hview, ?_⟩
  rw [Link.decodeE_of_view hwf' hview]
  cases w <;> rfl

theorem internLNode_spec (s₀ : σ) (v : NodeL)
    (hwf : (IndCtx.store s₀).WF) (hv : (IndCtx.store s₀).KidsOK (.l v)) :
    ⦃fun s => s = s₀⦄ internLNode v
    ⦃fun h s' => (IndCtx.store s').WF ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
        Link.Kept.Grows (IndCtx.store s₀) (IndCtx.store s') ∧
        (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
        (IndCtx.store s').viewL? h = some v ∧
        (IndCtx.store s').decodeL h = SpecsAux.decodeLView (IndCtx.store s') v; ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro h s' hrun
  obtain ⟨hwf', hx, hg, hk, hn⟩ := SpecsAux.intern_run hwf hv hrun
  have hview := Link.viewL_of_node hn
  refine ⟨hwf', hx, hg, hk, hview, ?_⟩
  rw [Link.decodeL_view_lt hview (hwf'.kids_lt hn)]
  cases v <;> rfl

theorem internLsNode_spec (s₀ : σ) (v : List Handle)
    (hwf : (IndCtx.store s₀).WF) (hv : (IndCtx.store s₀).KidsOK (.ls v)) :
    ⦃fun s => s = s₀⦄ internLsNode v
    ⦃fun h s' => (IndCtx.store s').WF ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
        Link.Kept.Grows (IndCtx.store s₀) (IndCtx.store s') ∧
        (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
        (IndCtx.store s').viewLs? h = some v ∧
        (IndCtx.store s').decodeLs h = v.mapM (IndCtx.store s').decodeL; ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro h s' hrun
  obtain ⟨hwf', hx, hg, hk, hn⟩ := SpecsAux.intern_run hwf hv hrun
  have hview := Link.viewLs_of_node hn
  refine ⟨hwf', hx, hg, hk, hview, ?_⟩
  rw [Link.decodeLs_view_lt hview (hwf'.kids_lt hn), SpecsAux.decodeLList_eq_mapM]

theorem internNNode_spec (s₀ : σ) (v : NodeN)
    (hwf : (IndCtx.store s₀).WF) (hv : (IndCtx.store s₀).KidsOK (.n v)) :
    ⦃fun s => s = s₀⦄ internNNode v
    ⦃fun h s' => (IndCtx.store s').WF ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
        Link.Kept.Grows (IndCtx.store s₀) (IndCtx.store s') ∧
        (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
        (IndCtx.store s').viewN? h = some v ∧
        (IndCtx.store s').decodeN h = SpecsAux.decodeNView (IndCtx.store s') v; ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro h s' hrun
  obtain ⟨hwf', hx, hg, hk, hn⟩ := SpecsAux.intern_run hwf hv hrun
  have hview := Link.viewN_of_node hn
  refine ⟨hwf', hx, hg, hk, hview, ?_⟩
  rw [Link.decodeN_view_lt hview (hwf'.kids_lt hn)]
  cases v <;> rfl

theorem pinEmptyLevels_spec (s₀ : σ) (hwf : (IndCtx.store s₀).WF) :
    ⦃fun s => s = s₀⦄ pinEmptyLevels
    ⦃fun us s' => (IndCtx.store s').WF ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
        Link.Kept.Grows (IndCtx.store s₀) (IndCtx.store s') ∧
        (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
        (IndCtx.store s').decodeLs us = some []; ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro us s' hrun
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := SpecsAux.of_run (P := fun t => t = s₀) rfl hrun
    (internLsNode_spec s₀ [] hwf (fun u hu => nomatch hu))
  exact ⟨h1, h2, h3, h4, by rw [h6]; rfl⟩

theorem pinZeroLevel_spec (s₀ : σ) (hwf : (IndCtx.store s₀).WF) :
    ⦃fun s => s = s₀⦄ zeroLevel
    ⦃fun u s' => (IndCtx.store s').WF ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
        Link.Kept.Grows (IndCtx.store s₀) (IndCtx.store s') ∧
        (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
        (IndCtx.store s').decodeL u = some .zero; ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro u s' hrun
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := SpecsAux.of_run (P := fun t => t = s₀) rfl hrun
    (internLNode_spec s₀ .zero hwf trivial)
  exact ⟨h1, h2, h3, h4, by rw [h6]; rfl⟩

theorem paramLevels_run {ps : List Handle} {psv : List Name} {us : Handle}
    {s s' : σ} (hok : StateOK s) (hd : ps.mapM (IndCtx.store s).decodeN = some psv)
    (hrun : paramLevels ps s = .ok (us, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeLs us = some (psv.map Level.param) := by
  simp only [paramLevels] at hrun
  obtain ⟨hs, s1, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨g1, dhs⟩ := SpecsAux.paramLevels_go_run ps hok.wf hd h1
  obtain ⟨g2, hn2⟩ := SpecsAux.intern_gstep (v := .ls hs) g1.wf
    (fun u hu => SpecsAux.mapM_some_mem dhs u hu) h2
  refine ⟨(g1.trans g2).pstep hok, ?_⟩
  rw [SpecsAux.decodeLs_node g2.wf hn2]
  exact SpecsAux.mapM_mono (fun _ _ hd => Link.decodeL_ext g2.ext hd) dhs

/-- `EnvV.find?`, as a run: it reads the view at the current store. -/
theorem SpecsAux.find_run {fe : EnvV} {n : Handle} {r : Option CInfoH} {s s' : σ}
    (hrun : (fe.find? n : AM σ (Option CInfoH)) s = .ok (r, s')) :
    s' = s ∧ r = fe.findV (IndCtx.store s) n := by
  simp only [EnvV.find?, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
  exact ⟨hrun.2.symm, hrun.1.symm⟩

/-! ## The core grade -/

variable {P env : Env} {fe : EnvV}

theorem Core.CheckOK.ofInstLP {s₀ s' : σ} (hok : CheckOK P env fe s₀)
    (hst : StateOK s') (hx : (IndCtx.store s₀).Ext (IndCtx.store s'))
    (hk : ∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') :
    CheckOK P env fe s' :=
  ⟨hst, hk _ _ _ hok.kok, hok.ext⟩

theorem Core.lvlEq?_frame {s s' : σ} {u v : Handle} {r : Option Bool}
    (hk : KOK P env fe s) (hu : ((IndCtx.store s).decodeL u).isSome)
    (hv : ((IndCtx.store s).decodeL v).isSome)
    (hrun : lvlEq? u v s = .ok (r, s')) : PStep s s' := by
  obtain ⟨lu, hlu⟩ := Option.isSome_iff_exists.mp hu
  obtain ⟨lv, hlv⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨hk', hx, -⟩ := (hI (σ := σ)).isEquivL hk hlu hlv hrun
  exact ⟨⟨(hI (σ := σ)).wf hk', (hI (σ := σ)).ctx hk'⟩, hx,
    fun P' env' V' hk2 => ((hI (σ := σ)).isEquivL hk2 hlu hlv hrun).1⟩

theorem Core.lvlEq?_spec (s₀ : σ) (u v : Handle) (hok : CheckOK P env fe s₀)
    (hu : ((IndCtx.store s₀).decodeL u).isSome) (hv : ((IndCtx.store s₀).decodeL v).isSome) :
    ⦃fun s => s = s₀⦄ lvlEq? u v
    ⦃fun r s' => CheckOK P env fe s' ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
        ∃ lu lv, (IndCtx.store s₀).decodeL u = some lu ∧
          (IndCtx.store s₀).decodeL v = some lv ∧
          r = some (Level.isEquiv lu lv); ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro r s' hrun
  obtain ⟨lu, hlu⟩ := Option.isSome_iff_exists.mp hu
  obtain ⟨lv, hlv⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨hk', hx, hr⟩ := (hI (σ := σ)).isEquivL hok.kok hlu hlv hrun
  exact ⟨⟨⟨(hI (σ := σ)).wf hk', (hI (σ := σ)).ctx hk'⟩, hk', hok.ext⟩, hx, lu, lv, hlu, hlv, hr⟩

theorem SpecsAux.lvlsEqH?_run :
    ∀ (l1 : List Handle) {l2 : List Handle} {s₀ s' : σ} {L1 L2 : List Level} {r : Option Bool},
      CheckOK P env fe s₀ →
      (IndCtx.store s₀).decodeLList l1 = some L1 → (IndCtx.store s₀).decodeLList l2 = some L2 →
      (lvlsEqH? l1 l2 : AM σ (Option Bool)) s₀ = .ok (r, s') →
      CheckOK P env fe s' ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧ r = some (Level.isEquivList L1 L2)
  | [], l2, s₀, s', L1, L2, r, hok, h1, h2, hrun => by
    simp only [Store.decodeLList] at h1; cases h1
    cases l2 with
    | nil =>
      simp only [Store.decodeLList] at h2; cases h2
      simp only [lvlsEqH?, pure, StateT.pure, Except.pure] at hrun; cases hrun
      exact ⟨hok, Store.Ext.refl _, rfl⟩
    | cons v vs =>
      simp only [Store.decodeLList] at h2
      obtain ⟨x, y, -, -, rfl⟩ := opt2_eq_some.mp h2
      simp only [lvlsEqH?, pure, StateT.pure, Except.pure] at hrun; cases hrun
      exact ⟨hok, Store.Ext.refl _, rfl⟩
  | u :: us, l2, s₀, s', L1, L2, r, hok, h1, h2, hrun => by
    simp only [Store.decodeLList] at h1
    obtain ⟨lu, LU, hlu, hLU, rfl⟩ := opt2_eq_some.mp h1
    cases l2 with
    | nil =>
      simp only [Store.decodeLList] at h2; cases h2
      simp only [lvlsEqH?, pure, StateT.pure, Except.pure] at hrun; cases hrun
      exact ⟨hok, Store.Ext.refl _, rfl⟩
    | cons v vs =>
      simp only [Store.decodeLList] at h2
      obtain ⟨lv, LV, hlv, hLV, rfl⟩ := opt2_eq_some.mp h2
      simp only [lvlsEqH?] at hrun
      obtain ⟨r1, s1, hr1, hrest⟩ := AM.bind_ok hrun
      obtain ⟨hk1, hx1, he1⟩ := (hI (σ := σ)).isEquivL hok.kok hlu hlv hr1
      have hok1 : CheckOK P env fe s1 := ⟨⟨(hI (σ := σ)).wf hk1, (hI (σ := σ)).ctx hk1⟩, hk1, hok.ext⟩
      subst he1
      cases hq : Level.isEquiv lu lv with
      | false =>
        rw [hq] at hrest
        simp only [pure, StateT.pure, Except.pure] at hrest; cases hrest
        refine ⟨hok1, hx1, ?_⟩
        simp only [Level.isEquivList, hq]; rfl
      | true =>
        rw [hq] at hrest
        obtain ⟨hk', hx', hr'⟩ := SpecsAux.lvlsEqH?_run us hok1 (decodeLList_ext hx1 hLU)
          (decodeLList_ext hx1 hLV) hrest
        refine ⟨hk', hx1.trans hx', ?_⟩
        simp only [Level.isEquivList, hq]; exact hr'

theorem Core.lvlsEq?_spec (s₀ : σ) (us vs : Handle) (hok : CheckOK P env fe s₀) :
    ⦃fun s => s = s₀⦄ lvlsEq? us vs
    ⦃fun r s' => CheckOK P env fe s' ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
        ∃ lus lvs, (IndCtx.store s₀).decodeLs us = some lus ∧
          (IndCtx.store s₀).decodeLs vs = some lvs ∧
          r = some (Level.isEquivList lus lvs); ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro r s' hrun
  simp only [lvlsEq?] at hrun
  obtain ⟨l1, s1, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hv1⟩ := viewLs_run h1
  obtain ⟨l2, s2, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨rfl, hv2⟩ := viewLs_run h3
  obtain ⟨lus, hlus⟩ := Option.isSome_iff_exists.mp (decodeLs_isSome_of_view hok.state.wf hv1)
  obtain ⟨lvs, hlvs⟩ := Option.isSome_iff_exists.mp (decodeLs_isSome_of_view hok.state.wf hv2)
  obtain ⟨hs1, hv1', -, hl1⟩ := decodeLs_inv hlus
  rw [hv1] at hv1'; cases hv1'
  obtain ⟨hs2, hv2', -, hl2⟩ := decodeLs_inv hlvs
  rw [hv2] at hv2'; cases hv2'
  obtain ⟨hk, hx, hr⟩ := SpecsAux.lvlsEqH?_run _ hok hl1 hl2 h4
  exact ⟨hk, hx, lus, lvs, hlus, hlvs, hr⟩

theorem Core.readLevelM_specC (s₀ : σ) (h : Handle) (hok : CheckOK P env fe s₀) :
    ⦃fun s => s = s₀⦄ readLevelM h
    ⦃fun u s' => CheckOK P env fe s' ∧ IndCtx.store s' = IndCtx.store s₀ ∧
        (IndCtx.store s₀).decodeL h = some u; ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro u s' hrun
  obtain ⟨hd, rfl⟩ := Core.readLevelM_denote hrun
  exact ⟨hok, rfl, hd⟩

theorem Core.readLevelsM_specC (s₀ : σ) (h : Handle) (hok : CheckOK P env fe s₀) :
    ⦃fun s => s = s₀⦄ readLevelsM h
    ⦃fun us s' => CheckOK P env fe s' ∧ IndCtx.store s' = IndCtx.store s₀ ∧
        (IndCtx.store s₀).decodeLs h = some us; ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro r s' hrun
  simp only [readLevelsM, failDanglingLs, fail, getStore, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases h1 : (IndCtx.store s₀).decodeLs h with
  | none => simp only [h1] at hrun; exact nomatch hrun
  | some lus => simp only [h1, StateT.pure] at hrun; cases hrun; exact ⟨hok, rfl, rfl⟩

theorem Core.formerDefHeaded_spec (s₀ : σ) (cv : CValH) (cvP : ConstantVal)
    (hok : CheckOK P env fe s₀) (hcv : (IndCtx.store s₀).decCV cv = some cvP) :
    ⦃fun s => s = s₀⦄ formerDefHeaded cv
    ⦃fun r s' => s' = s₀ ∧ r = ConLeche.formerDefHeaded cvP; ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro r s' hrun
  simp only [Ind.formerDefHeaded] at hrun
  obtain ⟨x, s1, h1, h2⟩ := SpecsAux.bind_ok' hrun
  obtain ⟨-, -, hty⟩ := Core.denoteCV_inv hcv
  obtain ⟨rfl, hsome, -⟩ := SpecsAux.of_run (P := fun t => t = s₀) rfl h1
    (Core.formerResSort_specS s₀ cv.type cvP.type hok.state hty)
  cases x with
  | none =>
    obtain ⟨rfl, rfl⟩ := SpecsAux.pure_ok' h2
    refine ⟨rfl, ?_⟩
    simp only [ConLeche.formerDefHeaded]
    cases hf : ConLeche.formerResSort cvP.type <;> simp_all
  | some _ =>
    obtain ⟨rfl, rfl⟩ := SpecsAux.pure_ok' h2
    refine ⟨rfl, ?_⟩
    simp only [ConLeche.formerDefHeaded]
    cases hf : ConLeche.formerResSort cvP.type <;> simp_all

theorem Core.instLPFast_specC (s₀ : σ) (ks : List Handle) (us : Handle) (e : Handle)
    (ksv : List Name) (usv : List Level) (x : Expr)
    (hok : CheckOK P env fe s₀) (hks : ks.mapM (IndCtx.store s₀).decodeN = some ksv)
    (hus : (IndCtx.store s₀).decodeLs us = some usv) (he : (IndCtx.store s₀).decodeE e = some x) :
    ⦃fun s => s = s₀⦄ instLPFast coreWalkFuel ks us e
    ⦃fun r s' => CheckOK P env fe s' ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
        (IndCtx.store s').decodeE r = some (x.instantiateLevelParams ksv usv); ⊤⦄ := by
  apply SpecsAux.triple_of_run_at
  intro r s' hrun
  obtain ⟨hst, hx, hkok, hd⟩ := ExprOpsAux.instLPFast_run coreWalkFuel s₀ s' ks us e ksv usv r
    hok.state hks hus (by rw [he]; rfl) hrun
  exact ⟨⟨hst, hkok _ _ _ hok.kok, hok.ext⟩, hx, hd x he⟩

end Law

end ConLecheX86.Link.Ind.Facts
