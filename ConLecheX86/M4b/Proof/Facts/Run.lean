-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Shim
public import ConLecheX86.M4b.Proof.Facts.Decode
public import ConLecheX86.M4b.Proof.Facts.Env
public import ConLecheX86.M4b.Proof.Facts.Knot
public import ConLecheX86.M4b.Proof.Facts.ExprOps
public import ConLecheX86.M1.LinkIntern
public import ConLecheX86.M1.LinkHC
public import ConLecheX86.M2.ResOK

@[expose] public section

namespace ConLecheX86.Link.Ind.Facts

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

/-! ## Helpers -/

namespace RunAux

/-- con-ron `Arena.denoteLView`: a level node's denotation from its children's (the right side of M1's
`decodeL_view_lt`; group Specs' `SpecsAux.decodeLView` has the same body). -/
def denoteLView (st : Store) : NodeL → Option Level
  | .zero => some .zero
  | .succ u => (st.decodeL u).map .succ
  | .max u w => opt2 Level.max (st.decodeL u) (st.decodeL w)
  | .imax u w => opt2 Level.imax (st.decodeL u) (st.decodeL w)
  | .param n => (st.decodeN n).map .param

/-- con-ron `denoteE_view`: a decoding handle has an expression node. -/
theorem denoteE_view {st : Store} {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    ∃ v, st.viewE? h = some v := by
  cases hv : st.viewE? h with
  | some v => exact ⟨v, rfl⟩
  | none => rw [Store.decodeE.eq_def] at hd; simp [hv] at hd

/-- an `Option`-`mapM` over an empty list. -/
theorem mapM_nil_inv {α β : Type} {f : α → Option β} {xs : List β}
    (h : ([] : List α).mapM f = some xs) : xs = [] := by
  simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; exact h.symm

/-- an `Option`-`mapM` over a cons. -/
theorem mapM_cons_inv {α β : Type} {f : α → Option β} {a : α} {as : List α} {xs : List β}
    (h : (a :: as).mapM f = some xs) :
    ∃ x xs', f a = some x ∧ as.mapM f = some xs' ∧ xs = x :: xs' := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨b, hb, bs, hbs, rfl⟩ := h
  exact ⟨b, bs, hb, hbs, rfl⟩

/-- an `Option`-`mapM` over a cons, built. -/
theorem mapM_cons_some {α β : Type} {f : α → Option β} {a : α} {as : List α} {x : β} {xs : List β}
    (ha : f a = some x) (hs : as.mapM f = some xs) : (a :: as).mapM f = some (x :: xs) := by
  simp [List.mapM_cons, ha, hs]

/-- an injective `Option` function's `mapM` is injective. -/
theorem mapM_inj {α β : Type} {f : α → Option β}
    (hf : ∀ {a b : α} {x : β}, f a = some x → f b = some x → a = b) :
    ∀ {as bs : List α} {xs : List β}, as.mapM f = some xs → bs.mapM f = some xs → as = bs
  | [], bs, xs, ha, hb => by
    have := mapM_nil_inv ha; subst this
    cases bs with
    | nil => rfl
    | cons b bs => obtain ⟨y, ys, -, -, h⟩ := mapM_cons_inv hb; cases h
  | a :: as, bs, xs, ha, hb => by
    obtain ⟨x, xs', hx, hxs, rfl⟩ := mapM_cons_inv ha
    cases bs with
    | nil => have := mapM_nil_inv hb; cases this
    | cons b bs =>
      obtain ⟨y, ys, hy, hys, he⟩ := mapM_cons_inv hb
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      rw [hf hx hy, mapM_inj hf hxs hys]

end RunAux

/-! ## The pure frame -/

section Frame

variable {σ : Type} [IndCtx σ] [IndLaw σ]

theorem _root_.ConLecheX86.Link.Ind.PStep.of_caches {s s' : σ} (hok : StateOK s')
    (hx : (IndCtx.store s).Ext (IndCtx.store s'))
    (hk : ∀ (P env : Env) (V : EnvV), KOK P env V s → KOK P env V s') : PStep s s' :=
  ⟨hok, hx, hk⟩

theorem RunAux.intern_step {s s' : σ} {v : Node} {h : Handle}
    (hok : StateOK s) (hk : (IndCtx.store s).KidsOK v)
    (hrun : (intern v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').node? h = some v := by
  simp only [intern, getStore, setStore, fail, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure, modify, modifyGet,
    MonadStateOf.modifyGet] at hrun
  cases hi : (IndCtx.store s).intern v with
  | none => simp only [hi] at hrun; exact nomatch hrun
  | some p =>
    obtain ⟨h', st'⟩ := p
    simp only [hi] at hrun
    cases hrun
    have hs := (hI (σ := σ)).store_set s st'
    obtain ⟨hwf', hx, hn, -⟩ := Link.intern_spec hok.wf hk hi
    have hg := Link.Kept.intern_grows hok.wf hk hi
    exact ⟨⟨⟨by rw [hs]; exact hwf', by rw [hs]; exact hx.ctx.trans hok.ctx⟩, by rw [hs]; exact hx,
      fun P env V hk0 => (hI (σ := σ)).grow hk0 hg hwf'⟩, by rw [hs]; exact hn⟩

end Frame

/-! ## The constructor lists -/

def denoteCtors (st : Store) :
    List (CValH × Nat) → Option (List (ConstantVal × Nat))
  | [] => some []
  | (cv, n) :: cs =>
    match st.decCV cv, denoteCtors st cs with
    | some c, some rest => some ((c, n) :: rest)
    | _, _ => none

/-- con-ron `denoteCtors3`: `blockSplitCtors`' constructor list denotes. -/
def denoteCtors3 (st : Store) :
    List (CValH × Nat × Nat) → Option (List (ConstantVal × Nat × Nat))
  | [] => some []
  | (cv, a, b) :: cs =>
    match st.decCV cv, denoteCtors3 st cs with
    | some c, some rest => some ((c, a, b) :: rest)
    | _, _ => none

/-- con-ron `denoteCtors_ext`. -/
theorem denoteCtors_ext {st st' : Store} (hx : st.Ext st') :
    ∀ (cs : List (CValH × Nat)) (xs : List (ConstantVal × Nat)),
      denoteCtors st cs = some xs → denoteCtors st' cs = some xs := by
  intro cs
  induction cs with
  | nil => intro xs h; exact h
  | cons a as ih =>
    intro xs h
    obtain ⟨cv, n⟩ := a
    simp only [denoteCtors] at h ⊢
    cases hc : st.decCV cv with
    | none => rw [hc] at h; simp at h
    | some c =>
      cases has : denoteCtors st as with
      | none => rw [hc, has] at h; simp at h
      | some ys =>
        rw [hc, has] at h
        rw [denoteCV_ext hc hx, ih ys has]
        exact h

/-- con-ron `denoteCtors3_length`: a three-tuple constructor list's denotation keeps
its length. -/
theorem denoteCtors3_length {st : Store} :
    ∀ {cs : List (CValH × Nat × Nat)} {csP : List (ConstantVal × Nat × Nat)},
      denoteCtors3 st cs = some csP → cs.length = csP.length := by
  intro cs
  induction cs with
  | nil => intro csP h; simp only [denoteCtors3, Option.some.injEq] at h; simp [← h]
  | cons a as ih =>
    intro csP h
    obtain ⟨cv, x, y⟩ := a
    simp only [denoteCtors3] at h
    cases hcv : st.decCV cv with
    | none => rw [hcv] at h; simp at h
    | some c =>
      cases has : denoteCtors3 st as with
      | none => rw [hcv, has] at h; simp at h
      | some rest =>
        rw [hcv, has] at h
        obtain rfl := Option.some.inj h
        simp only [List.length_cons, ih has]

/-- con-ron `denoteCI_not_ind`: `decCI` keeps the constant's kind at the inductive
tag. -/
theorem denoteCI_not_ind {st : Store} {ci : CInfoH} {c : ConstantInfo}
    (h : st.decCI ci = some c)
    (hne : ∀ v caps, ci ≠ .indInfo v caps) :
    ∀ v caps, c ≠ .indInfo v caps := by
  intro v caps hc
  subst hc
  cases ci with
  | indInfo v' caps' => exact hne v' caps' rfl
  | _ => simp [Store.decCI, Option.bind_eq_some_iff] at h

/-! ## The primitives, in RUN form -/

section Prims

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- con-ron `tagIf_view_run`: **the tag-first test, in run form**: at a handle whose view
is known, `if (← tagOf h) == t then view h >>= f else e` ran as `view h >>= f`, because on the `else` side
the continuation's catch-all arm IS `e`. -/
theorem tagIf_view_run {α : Type} {h : Handle} {t : ETag} {v : NodeE}
    {f : NodeE → AM σ α} {e : AM σ α} {s s' : σ} {r : α}
    (hv : (IndCtx.store s).viewE? h = some v) (he : DecodeAux.nodeTag v ≠ t → f v = e)
    (hrun : (tagOf h >>= fun x => if x == t then (view h >>= f) else e) s = .ok (r, s')) :
    (view h >>= f) s = .ok (r, s') := by
  obtain ⟨x, s1, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hs1, rfl, -⟩ := DecodeAux.tagOf_run h1
  rw [hs1] at h2
  rw [Store.tagOf_of_view hv] at h2
  have hb : (view h >>= f) s = f v s := by
    simp only [view, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.bind, Except.pure, hv]
  by_cases ht : (DecodeAux.nodeTag v == t) = true
  · rw [ite_eq_left ht] at h2; exact h2
  · rw [ite_eq_right ht] at h2
    have hne : DecodeAux.nodeTag v ≠ t := by simpa using ht
    rw [hb, he hne]; exact h2

/-- con-ron `viewLs_run`: `viewLs`, as a run. -/
theorem viewLs_run {s s' : σ} {u : Handle} {v : List Handle}
    (hrun : viewLs u s = .ok (v, s')) :
    s' = s ∧ (IndCtx.store s).viewLs? u = some v := by
  simp only [viewLs, failDanglingLs, fail, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hv : (IndCtx.store s).viewLs? u with
  | none => simp only [hv] at hrun; exact nomatch hrun
  | some w => simp only [hv, StateT.pure] at hrun; cases hrun; exact ⟨rfl, rfl⟩

end Prims

/-- con-ron `denoteLs_of_view`: a level-list handle's denotation, read through its
view. -/
theorem denoteLs_of_view {st : Store} {u : Handle} {v : List Handle}
    {ls : List Level} (hv : st.viewLs? u = some v)
    (hd : st.decodeLs u = some ls) : v.mapM st.decodeL = some ls := by
  obtain ⟨hs, hv', -, hd'⟩ := decodeLs_inv hd
  rw [hv] at hv'
  cases hv'
  rw [← DecodeAux.decodeLList_eq_mapM]
  exact hd'

/-- con-ron `denoteLList_mem`: a level-handle list that denotes denotes at each
element. -/
theorem denoteLList_mem {st : Store} :
    ∀ {us : List Handle} {xs : List Level}, us.mapM st.decodeL = some xs →
      ∀ {c : Handle}, c ∈ us → ∃ u, st.decodeL c = some u := by
  intro us
  induction us with
  | nil => intro xs _ c hc; exact absurd hc (by simp)
  | cons u us ih =>
    intro xs h c hc
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact ⟨y, hy⟩
    · exact ih hys hc'

section Interns

variable {σ : Type} [IndCtx σ] [IndLaw σ]

theorem internE_run {s s' : σ} {w : NodeE} {h : Handle}
    (hok : StateOK s) (hv : (IndCtx.store s).KidsOK (.e w))
    (hrun : internE w s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = DecodeAux.denoteEView (IndCtx.store s') h w := by
  obtain ⟨hp, hn⟩ := RunAux.intern_step hok hv hrun
  refine ⟨hp, ?_⟩
  rw [Link.decodeE_of_view hp.ok.wf (Link.viewE_of_node hn)]
  cases w <;> rfl

/-- con-ron `internBVarE_run`: `internE` at a `.bvar`. -/
theorem internBVarE_run {s s' : σ} {i : Nat} {h : Handle} (hok : StateOK s)
    (hrun : internE (.bvar i) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.bvar i) :=
  internE_run hok viewOK_bvar hrun

/-- con-ron `internSortE_run`: `internE` at a `.sort`. -/
theorem internSortE_run {s s' : σ} {u : Handle} {uP : Level} {h : Handle}
    (hok : StateOK s) (hu : (IndCtx.store s).decodeL u = some uP)
    (hrun : internE (.sort u) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.sort uP) := by
  obtain ⟨hstep, hd⟩ := internE_run hok (viewOK_sort (lview_isSome_of_denote hu)) hrun
  refine ⟨hstep, ?_⟩
  rw [hd]
  simp only [DecodeAux.denoteEView, denoteL_ext hu hstep.ext, Option.map_some]

/-- con-ron `internConstE_run`: `internE` at a `.const`. -/
theorem internConstE_run {s s' : σ} {n : Handle} {nm : ConLeche.Name}
    {us : Handle} {usP : List Level} {h : Handle} (hok : StateOK s)
    (hn : (IndCtx.store s).decodeN n = some nm)
    (hus : (IndCtx.store s).decodeLs us = some usP)
    (hrun : internE (.const n us) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.const nm usP) := by
  obtain ⟨hstep, hd⟩ := internE_run hok (viewOK_const (nview_isSome_of_denote hn)
    (lsview_isSome_of_denote hus)) hrun
  refine ⟨hstep, ?_⟩
  rw [hd]
  simp only [DecodeAux.denoteEView, denoteN_ext hn hstep.ext, denoteLs_ext hus hstep.ext, opt2]

/-- con-ron `internProjE_run`: `internE` at a `.proj`. -/
theorem internProjE_run {s s' : σ} {n : Handle} {nm : ConLeche.Name}
    {i : Nat} {e : Handle} {eP : Expr} {h : Handle} (hok : StateOK s)
    (hn : (IndCtx.store s).decodeN n = some nm) (he : (IndCtx.store s).decodeE e = some eP)
    (hrun : internE (.proj n i e) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.proj nm i eP) := by
  obtain ⟨hstep, hd⟩ := internE_run hok (viewOK_proj (nview_isSome_of_denote hn)
    (by rw [he]; rfl)) hrun
  refine ⟨hstep, ?_⟩
  rw [hd]
  simp only [DecodeAux.denoteEView, denoteN_ext hn hstep.ext, denote_ext he hstep.ext, opt2]

/-- con-ron `internAppE_run`: `internE` at an `.app`. -/
theorem internAppE_run {s s' : σ} {f a : Handle} {fP aP : Expr} {h : Handle}
    (hok : StateOK s) (hf : (IndCtx.store s).decodeE f = some fP)
    (ha : (IndCtx.store s).decodeE a = some aP)
    (hrun : internE (.app f a) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.app fP aP) := by
  obtain ⟨hstep, hd⟩ :=
    internE_run hok (viewOK_app (by rw [hf]; rfl) (by rw [ha]; rfl)) hrun
  refine ⟨hstep, ?_⟩
  rw [hd]
  simp only [DecodeAux.denoteEView, denote_ext hf hstep.ext, denote_ext ha hstep.ext, opt2]

/-- con-ron `internForallEE_run`: `internE` at a `.forallE`. -/
theorem internForallEE_run {s s' : σ} {ty b : Handle} {tyP bP : Expr}
    {h : Handle} (hok : StateOK s)
    (hty : (IndCtx.store s).decodeE ty = some tyP) (hb : (IndCtx.store s).decodeE b = some bP)
    (hrun : internE (.forallE ty b) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.forallE tyP bP) := by
  obtain ⟨hstep, hd⟩ :=
    internE_run hok (viewOK_forallE (by rw [hty]; rfl) (by rw [hb]; rfl)) hrun
  refine ⟨hstep, ?_⟩
  rw [hd]
  simp only [DecodeAux.denoteEView, denote_ext hty hstep.ext, denote_ext hb hstep.ext, opt2]

/-- con-ron `internLamE_run`: the same at a `.lam`. -/
theorem internLamE_run {s s' : σ} {ty b : Handle} {tyP bP : Expr}
    {h : Handle} (hok : StateOK s)
    (hty : (IndCtx.store s).decodeE ty = some tyP) (hb : (IndCtx.store s).decodeE b = some bP)
    (hrun : internE (.lam ty b) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.lam tyP bP) := by
  obtain ⟨hstep, hd⟩ :=
    internE_run hok (viewOK_lam (by rw [hty]; rfl) (by rw [hb]; rfl)) hrun
  refine ⟨hstep, ?_⟩
  rw [hd]
  simp only [DecodeAux.denoteEView, denote_ext hty hstep.ext, denote_ext hb hstep.ext, opt2]

/-- con-ron `internLNode_run`: **`internLNode`, as a run**. -/
theorem internLNode_run {s s' : σ} {v : NodeL} {h : Handle}
    (hok : StateOK s) (hv : (IndCtx.store s).KidsOK (.l v))
    (hrun : internLNode v s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeL h = RunAux.denoteLView (IndCtx.store s') v := by
  obtain ⟨hp, hn⟩ := RunAux.intern_step hok hv hrun
  refine ⟨hp, ?_⟩
  rw [Link.decodeL_view_lt (Link.viewL_of_node hn) (hp.ok.wf.kids_lt hn)]
  cases v <;> rfl

/-- con-ron `internZeroL_run`: `internLNode` at `.zero`. -/
theorem internZeroL_run {s s' : σ} {h : Handle} (hok : StateOK s)
    (hrun : internLNode .zero s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeL h = some .zero :=
  internLNode_run (v := .zero) hok trivial hrun

/-- con-ron `internParamL_run`: `internLNode` at a `.param`. -/
theorem internParamL_run {s s' : σ} {n : Handle} {nm : ConLeche.Name}
    {h : Handle} (hok : StateOK s) (hn : (IndCtx.store s).decodeN n = some nm)
    (hrun : internLNode (.param n) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeL h = some (.param nm) := by
  obtain ⟨hstep, hd⟩ := internLNode_run (v := .param n) hok (nview_isSome_of_denote hn) hrun
  refine ⟨hstep, ?_⟩
  rw [hd]
  show Option.map Level.param ((IndCtx.store s').decodeN n) = some (Level.param nm)
  rw [denoteN_ext hn hstep.ext]
  rfl

end Interns

/-- con-ron `beq_nhandleList_eq`: a NAME-handle-list comparison is a structural one,
at both signs. -/
theorem beq_nhandleList_eq {st : Store} (hwf : st.WF)
    {as bs : List Handle} {xs ys : List ConLeche.Name}
    (ha : as.mapM st.decodeN = some xs)
    (hb : bs.mapM st.decodeN = some ys) : (as == bs) = (xs == ys) := by
  cases h1 : as == bs with
  | true =>
    obtain rfl := eq_of_beq h1
    rw [ha] at hb
    obtain rfl := Option.some.inj hb
    simp
  | false =>
    symm
    rw [beq_eq_false_iff_ne]
    intro heq
    subst heq
    have hne : (as == bs) = true :=
      beq_iff_eq.mpr (RunAux.mapM_inj (fun h1 h2 => decodeN_inj hwf h1 h2) ha hb)
    rw [h1] at hne
    exact absurd hne (by simp)

/-- con-ron `denoteEList_take`: a denoting handle list denotes at a PREFIX. -/
theorem denoteEList_take {st : Store} :
    ∀ {hs : List Handle} {xs : List Expr},
      hs.mapM st.decodeE = some xs → ∀ (n : Nat),
        (hs.take n).mapM st.decodeE = some (xs.take n) := by
  intro hs
  induction hs with
  | nil => intro xs h n; rw [RunAux.mapM_nil_inv h]; simp
  | cons a as ih =>
    intro xs h n
    obtain ⟨x, xs', hx, hxs, rfl⟩ := RunAux.mapM_cons_inv h
    cases n with
    | zero => simp
    | succ n => simp only [List.take_succ_cons]; exact RunAux.mapM_cons_some hx (ih hxs n)

/-- con-ron `denoteEList_drop`: a denoting handle list denotes at a SUFFIX. -/
theorem denoteEList_drop {st : Store} :
    ∀ {hs : List Handle} {xs : List Expr},
      hs.mapM st.decodeE = some xs → ∀ (n : Nat),
        (hs.drop n).mapM st.decodeE = some (xs.drop n) := by
  intro hs
  induction hs with
  | nil => intro xs h n; rw [RunAux.mapM_nil_inv h]; simp
  | cons a as ih =>
    intro xs h n
    obtain ⟨x, xs', hx, hxs, rfl⟩ := RunAux.mapM_cons_inv h
    cases n with
    | zero => simp only [List.drop_zero]; exact h
    | succ n => simp only [List.drop_succ_cons]; exact ih hxs n

section Runs

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- con-ron `zeroLevel_run`: **`zeroLevel`, as a run**: the model interns `.zero` (no
pin table), so the state grows (`PStep`) and the denotation is at `s'`. -/
theorem zeroLevel_run {s s' : σ} {u : Handle} (hok : StateOK s)
    (hrun : (zeroLevel : AM σ Handle) s = .ok (u, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeL u = some .zero := by
  unfold zeroLevel at hrun
  exact internZeroL_run hok hrun

/-- con-ron `mkAppN_run`: **`mkAppN`, as a run** (Shim's `mkAppN`: `internE (.app f a)`
folded over the list). -/
theorem mkAppN_run : ∀ (args : List Handle) (argsP : List Expr) {s s' : σ}
    {f : Handle} {fP : Expr} {r : Handle}, StateOK s →
    (IndCtx.store s).decodeE f = some fP →
    args.mapM (IndCtx.store s).decodeE = some argsP →
    Ind.mkAppN f args s = .ok (r, s') →
    PStep s s' ∧ (IndCtx.store s').decodeE r = some (Expr.mkAppN fP argsP) := by
  intro args
  induction args with
  | nil =>
    intro argsP s s' f fP r hok hf hargs hrun
    rw [RunAux.mapM_nil_inv hargs]
    simp only [Ind.mkAppN] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, hf⟩
  | cons a as ih =>
    intro argsP s s' f fP r hok hf hargs hrun
    obtain ⟨x, xs, ha, has, rfl⟩ := RunAux.mapM_cons_inv hargs
    simp only [Ind.mkAppN] at hrun
    obtain ⟨g, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨hstep1, hg⟩ := internAppE_run hok hf ha h1
    obtain ⟨hstep2, hr⟩ := ih xs hstep1.ok hg (denoteEList_ext hstep1.ext _ _ has) h2
    exact ⟨hstep1.trans hstep2, hr⟩

end Runs

theorem dCtors_eq_denoteCtors (st : Store) :
    ∀ cs : List (CValH × Nat),
      cs.mapM (fun c => (Store.decCV st c.1).map (·, c.2)) = denoteCtors st cs
  | [] => rfl
  | (cv, n) :: cs => by
    have ih := dCtors_eq_denoteCtors st cs
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, denoteCtors, ih]
    cases st.decCV cv <;> cases denoteCtors st cs <;> rfl

/-- con-ron `dCtors_names`: a denoted constructor list's names (over `dCtors`' body). -/
theorem dCtors_names {st : Store} :
    ∀ {cs : List (CValH × Nat)} {csP : List (ConstantVal × Nat)},
      cs.mapM (fun c => (Store.decCV st c.1).map (·, c.2)) = some csP →
      (cs.map (·.1.name)).mapM st.decodeN = some (csP.map (·.1.name))
  | [], csP, h => by
    rw [RunAux.mapM_nil_inv h]; rfl
  | x :: xs, csP, h => by
    obtain ⟨y, ys', hy, hys, rfl⟩ := RunAux.mapM_cons_inv h
    simp only [Option.map_eq_some_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    simp only [List.map_cons]
    exact RunAux.mapM_cons_some (denoteCV_name hz) (dCtors_names hys)

/-! ## Views, tags and name/handle lists at the pure frame -/

section Views

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- con-ron `internFVarE_run`: `internE` at an `.fvar`. -/
theorem internFVarE_run {s s' : σ} {k : Nat} {ty : Handle} {tyP : Expr}
    {h : Handle} (hok : StateOK s) (hty : (IndCtx.store s).decodeE ty = some tyP)
    (hrun : internFVarE k ty s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.fvar k tyP) := by
  obtain ⟨hk, hrun⟩ := internFVarE_inv hrun
  obtain ⟨hstep, hd⟩ := internE_run hok (viewOK_fvar (by rw [hty]; rfl)) hrun
  refine ⟨hstep, ?_⟩
  rw [hd]
  simp only [DecodeAux.denoteEView, denote_ext hty hstep.ext, Option.map_some, hstep.ok.ctx, Store.numIn_nil hk]

/-- con-ron `internLetEE_run`: `internE` at a `.letE`. -/
theorem internLetEE_run {s s' : σ} {ty v b : Handle} {tyP vP bP : Expr}
    {h : Handle} (hok : StateOK s) (hty : (IndCtx.store s).decodeE ty = some tyP)
    (hv : (IndCtx.store s).decodeE v = some vP) (hb : (IndCtx.store s).decodeE b = some bP)
    (hrun : internLetEE ty v b s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE h = some (.letE tyP vP bP) := by
  obtain ⟨hstep, hd⟩ := internE_run hok
    (viewOK_letE (by rw [hty]; rfl) (by rw [hv]; rfl) (by rw [hb]; rfl)) hrun
  refine ⟨hstep, ?_⟩
  rw [hd]
  simp only [DecodeAux.denoteEView, denote_ext hty hstep.ext, denote_ext hv hstep.ext,
    denote_ext hb hstep.ext, opt3]

/-- con-ron `viewConst_run`: `viewConst`, as a run. -/
theorem viewConst_run {s s' : σ} {h : Handle} {r : Option (Handle × Handle)}
    (hrun : viewConst h s = .ok (r, s')) :
    s' = s ∧ r = DecodeAux.viewConst (IndCtx.store s) h := by
  simp only [viewConst, DecodeAux.viewConst, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun ⊢
  cases hv : (IndCtx.store s).viewE? h with
  | none => simp only [hv, StateT.pure] at hrun ⊢; cases hrun; exact ⟨rfl, rfl⟩
  | some v => cases v <;> simp only [hv, StateT.pure] at hrun ⊢ <;> cases hrun <;> exact ⟨rfl, rfl⟩

/-- con-ron `viewApp_run`: `viewApp`, as a run. -/
theorem viewApp_run {s s' : σ} {h : Handle} {r : Option (Handle × Handle)}
    (hrun : viewApp h s = .ok (r, s')) :
    s' = s ∧ r = DecodeAux.viewApp (IndCtx.store s) h := by
  simp only [viewApp, DecodeAux.viewApp, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun ⊢
  cases hv : (IndCtx.store s).viewE? h with
  | none => simp only [hv, StateT.pure] at hrun ⊢; cases hrun; exact ⟨rfl, rfl⟩
  | some v => cases v <;> simp only [hv, StateT.pure] at hrun ⊢ <;> cases hrun <;> exact ⟨rfl, rfl⟩

/-- con-ron `viewFVarIdx_run`: `viewFVarIdx`, as a run. -/
theorem viewFVarIdx_run {s s' : σ} {h : Handle} {r : Option Nat}
    (hrun : viewFVarIdx h s = .ok (r, s')) :
    s' = s ∧ r = DecodeAux.viewFVarIdx (IndCtx.store s) h := by
  simp only [viewFVarIdx, DecodeAux.viewFVarIdx, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun ⊢
  cases hv : (IndCtx.store s).viewE? h with
  | none => simp only [hv, StateT.pure] at hrun ⊢; cases hrun; exact ⟨rfl, rfl⟩
  | some v => cases v <;> simp only [hv, StateT.pure] at hrun ⊢ <;> cases hrun <;> exact ⟨rfl, rfl⟩

/-- con-ron `viewBind_run`: `viewBind`, as a run. -/
theorem viewBind_run {s s' : σ} {h : Handle} {r : Option (Handle × Handle)}
    (hrun : viewBind h s = .ok (r, s')) :
    s' = s ∧ r = DecodeAux.viewBind (IndCtx.store s) h := by
  simp only [viewBind, DecodeAux.viewBind, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun ⊢
  cases hv : (IndCtx.store s).viewE? h with
  | none => simp only [hv, StateT.pure] at hrun ⊢; cases hrun; exact ⟨rfl, rfl⟩
  | some v => cases v <;> simp only [hv, StateT.pure] at hrun ⊢ <;> cases hrun <;> exact ⟨rfl, rfl⟩

/-- con-ron `failDanglingE_ok`: a failing `failDanglingE` cannot have accepted. -/
theorem failDanglingE_ok {α : Type} {r : α} {s s' : σ}
    (h : (failDanglingE : AM σ α) s = .ok (r, s')) : False :=
  AM.fail_ok h

end Views

/-- con-ron `denote_view_tag`: **a denoting handle's tag is its view's**, with the view's
denotation. -/
theorem denote_view_tag {st : Store} (hwf : st.WF) {h : Handle} {e : Expr}
    (hd : st.decodeE h = some e) :
    ∃ v, st.viewE? h = some v ∧ DecodeAux.tag st h = DecodeAux.nodeTag v ∧
      DecodeAux.denoteEView st h v = some e := by
  obtain ⟨v, hv⟩ := RunAux.denoteE_view hd
  exact ⟨v, hv, Store.tagOf_of_view hv, by rw [← denoteE_view_eq hwf hv]; exact hd⟩

/-- con-ron `tag_const_of_denote`. -/
theorem tag_const_of_denote {st : Store} (hwf : st.WF) {h : Handle}
    {n : ConLeche.Name} {us : List Level}
    (hd : st.decodeE h = some (.const n us)) : DecodeAux.tag st h = ETag.const := by
  rw [tag_of_denote hwf hd]; rfl

/-- con-ron `tag_app_of_denote`. -/
theorem tag_app_of_denote {st : Store} (hwf : st.WF) {h : Handle}
    {f a : Expr} (hd : st.decodeE h = some (.app f a)) : DecodeAux.tag st h = ETag.app := by
  rw [tag_of_denote hwf hd]; rfl

/-- con-ron `tag_fvar_of_denote`. -/
theorem tag_fvar_of_denote {st : Store} (hwf : st.WF) {h : Handle}
    {k : Nat} {t : Expr} (hd : st.decodeE h = some (.fvar k t)) :
    DecodeAux.tag st h = ETag.fvar := by
  rw [tag_of_denote hwf hd]; rfl

/-- con-ron `tag_forallE_of_denote`. -/
theorem tag_forallE_of_denote {st : Store} (hwf : st.WF) {h : Handle}
    {d b : Expr} (hd : st.decodeE h = some (.forallE d b)) :
    DecodeAux.tag st h = ETag.forallE := by
  rw [tag_of_denote hwf hd]; rfl

/-- con-ron `contains_handle_eq`: **a name-handle list's membership is the names'**. -/
theorem contains_handle_eq {st : Store} (hwf : st.WF) {n : Handle}
    {nm : ConLeche.Name} (hn : st.decodeN n = some nm) :
    ∀ {names : List Handle} {namesP : List ConLeche.Name},
      names.mapM st.decodeN = some namesP →
      names.contains n = namesP.contains nm :=
  fun h => denoteNList_contains hwf _ _ h n nm hn

/-- con-ron `findIdx_handle_eq`: and so is its `findIdx?` lookup. -/
theorem findIdx_handle_eq {st : Store} (hwf : st.WF) {n : Handle}
    {nm : ConLeche.Name} (hn : st.decodeN n = some nm) :
    ∀ {names : List Handle} {namesP : List ConLeche.Name},
      names.mapM st.decodeN = some namesP →
      names.findIdx? (· == n) = namesP.findIdx? (· == nm) := by
  intro names
  induction names with
  | nil => intro namesP h; rw [RunAux.mapM_nil_inv h]; rfl
  | cons a as ih =>
    intro namesP h
    obtain ⟨x, xs, ha, has, rfl⟩ := RunAux.mapM_cons_inv h
    simp only [List.findIdx?_cons, ← Link.beq_decodeN hwf ha hn, ih has]

/-- con-ron `denoteNList_getElem?`: a denoting name-handle list at an index. -/
theorem denoteNList_getElem? {st : Store} :
    ∀ {names : List Handle} {namesP : List ConLeche.Name},
      names.mapM st.decodeN = some namesP → ∀ (j : Nat) (n : Handle),
        names[j]? = some n → ∃ nm, namesP[j]? = some nm ∧ st.decodeN n = some nm := by
  intro names
  induction names with
  | nil => intro namesP _ j n hj; simp at hj
  | cons a as ih =>
    intro namesP h j n hj
    obtain ⟨x, xs, ha, has, rfl⟩ := RunAux.mapM_cons_inv h
    cases j with
    | zero => simp at hj; subst hj; exact ⟨x, rfl, ha⟩
    | succ j => simp at hj; exact ih has j n hj

theorem denoteEList_length {st : Store} :
    ∀ {hs : List Handle} {xs : List Expr},
      hs.mapM st.decodeE = some xs → hs.length = xs.length :=
  fun h => (ExprOps.denoteEList_length _ _ h).symm

theorem denoteEList_getElem? {st : Store} :
    ∀ {hs : List Handle} {xs : List Expr},
      hs.mapM st.decodeE = some xs → ∀ (j : Nat),
        (hs[j]? = none ↔ xs[j]? = none) ∧
        ∀ h, hs[j]? = some h → ∃ x, xs[j]? = some x ∧ st.decodeE h = some x := by
  intro hs
  induction hs with
  | nil => intro xs h j; rw [RunAux.mapM_nil_inv h]; simp
  | cons a as ih =>
    intro xs h j
    obtain ⟨x, xs', hx, hxs, rfl⟩ := RunAux.mapM_cons_inv h
    cases j with
    | zero =>
      refine ⟨by simp, ?_⟩
      intro h' hj
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      exact ⟨x, rfl, hx⟩
    | succ j =>
      simp only [List.getElem?_cons_succ]
      exact ih hxs j

/-- con-ron `beq_lshandle_eq`: **a LEVEL-LIST-handle comparison is a structural
comparison**, at both signs (M1 `decodeLs_inj`). -/
theorem beq_lshandle_eq {st : Store} (hwf : st.WF) {a b : Handle}
    {x y : List Level} (ha : st.decodeLs a = some x)
    (hb : st.decodeLs b = some y) : (a == b) = (x == y) := by
  cases h1 : a == b with
  | true =>
    obtain rfl := eq_of_beq h1
    rw [ha] at hb
    obtain rfl := Option.some.inj hb
    simp
  | false =>
    symm
    rw [beq_eq_false_iff_ne]
    intro heq
    subst heq
    have hne : (a == b) = true := beq_iff_eq.mpr (decodeLs_inj hwf ha hb)
    rw [h1] at hne
    exact absurd hne (by simp)

/-- con-ron `denote_of_viewFVarIdx`: an `fvar`-tagged handle's index projection, with its
denotation: the term is that free variable. -/
theorem denote_of_viewFVarIdx {st : Store} (hwf : st.WF) {a : Handle} {j : Nat}
    {aP : Expr} (htg : (DecodeAux.tag st a == ETag.fvar) = true)
    (hj : DecodeAux.viewFVarIdx st a = some j)
    (hd : st.decodeE a = some aP) : ∃ t, aP = .fvar (Store.numIn st.ctx a j) t := by
  simp only [DecodeAux.viewFVarIdx] at hj
  split at hj
  · rename_i k ty hv
    cases hj
    obtain ⟨t, rfl, _⟩ := denote_fvar_inv hwf hv hd
    exact ⟨t, rfl⟩
  · cases hj

/-- con-ron `sort_of_tag`: a `sort`-tagged denoting handle denotes a sort. -/
theorem sort_of_tag {st : Store} (hwf : st.WF) {h : Handle} {e : Expr}
    (htg : (DecodeAux.tag st h == ETag.sort) = true) (hd : st.decodeE h = some e) :
    ∃ u, e = .sort u := by
  rw [tag_of_denote hwf hd] at htg
  cases e with
  | sort u => exact ⟨u, rfl⟩
  | _ => simp [exprTag] at htg

/-- con-ron `tag_sort_of_denote`: and a sort denotes only at a `sort`-tagged handle. -/
theorem tag_sort_of_denote {st : Store} (hwf : st.WF) {h : Handle} {u : Level}
    (hd : st.decodeE h = some (.sort u)) : DecodeAux.tag st h = ETag.sort := by
  rw [tag_of_denote hwf hd]; rfl

/-- con-ron `denoteEList_getLast?`: a denoting handle list's last element, both ways. -/
theorem denoteEList_getLast? {st : Store} {hs : List Handle} {xs : List Expr}
    (h : hs.mapM st.decodeE = some xs) :
    (hs.getLast? = none → xs.getLast? = none) ∧
      ∀ a, hs.getLast? = some a → ∃ x, xs.getLast? = some x ∧ st.decodeE a = some x := by
  have hl := denoteEList_length h
  have hg := denoteEList_getElem? h (hs.length - 1)
  rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, ← hl]
  exact ⟨hg.1.mp, hg.2⟩

end ConLecheX86.Link.Ind.Facts
