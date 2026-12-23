-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module

public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Shim
public import ConLecheX86.M4b.Route
public import ConLecheX86.M4b.Proof.Facts.Decode
public import ConLecheX86.M4b.Proof.Facts.Env
public import ConLecheX86.M4b.Proof.Facts.Knot
public import ConLecheX86.M4b.Proof.Facts.Specs
public import ConLecheX86.M4b.Proof.Facts.ExprOps
public import ConLeche.Verify.Cached.IndWalksC
import all Init.Data.List.Control

@[expose] public section

namespace ConLecheX86.Link.Ind.Facts

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

/-! ## The install frame -/

section Install

variable {σ : Type} [IndCtx σ] [IndLaw σ]

theorem _root_.ConLecheX86.Link.Ind.ReadOK.mono {P env : Env} {fe : EnvV} {s s' : σ} (h : ReadOK P env fe s)
    (hok : StateOK s') (hx : (IndCtx.store s).Ext (IndCtx.store s'))
    (hk : ∀ (P env : Env) (V : EnvV), KOK P env V s → KOK P env V s') :
    ReadOK P env fe s' := by
  have hk1 := hk P env fe h.kok
  have hbase : EnvOK (IndCtx.store s') fe.base P := (hI (σ := σ)).base hk1
  exact ⟨hok, EnvAux.transport h.ienv hbase ((hI (σ := σ)).wf hk1) hx, h.ext, hk1⟩

end Install

def IFEnvOKS (env : Env) (fe : EnvV) (st : Store) : Prop :=
  EnvOKV st fe env

section Install2

variable {σ : Type} [IndCtx σ] [IndLaw σ]

theorem IFEnvOK.toS {env : Env} {fe : EnvV} {s : σ} (h : IFEnvOK env fe s) :
    IFEnvOKS env fe (IndCtx.store s) := by
  exact h.view

end Install2

theorem IFEnvOKS.mono {env : Env} {fe : EnvV} {st st' : Store} {P₀ : Env}
    (h : IFEnvOKS env fe st) (hx : st.Ext st') (hb : EnvOK st' fe.base P₀) (hwf : st'.WF) :
    IFEnvOKS env fe st' := by
  exact EnvAux.transport h hb hwf hx

section Install3

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- `IFEnvOKS.mono` at a state where the core's invariant holds at a view of the same table. -/
theorem RelAux.IFEnvOKS.mono_kok {env P₀ env₀ : Env} {fe fe₀ : EnvV} {st : Store} {s' : σ}
    (h : IFEnvOKS env fe st) (hx : st.Ext (IndCtx.store s')) (hk : KOK P₀ env₀ fe₀ s')
    (hb : fe₀.base = fe.base) : IFEnvOKS env fe (IndCtx.store s') := by
  exact IFEnvOKS.mono h hx (hb ▸ (hI (σ := σ)).base hk) ((hI (σ := σ)).wf hk)

/-- group Env's `IFEnvOK` from `IFEnvOKS`, with the core's invariant at the state at a view of the same
table. -/
theorem RelAux.IFEnvOKS.toIFEnvOK {env P₀ env₀ : Env} {fe fe₀ : EnvV} {s : σ}
    (h : IFEnvOKS env fe (IndCtx.store s)) (hk : KOK P₀ env₀ fe₀ s) (hb : fe₀.base = fe.base) :
    IFEnvOK env fe s := by
  exact ⟨h, ⟨P₀, env₀, fe₀, hk, hb⟩⟩

end Install3

/-! ## Helpers (`RelAux`) -/

/-- every entry of a list whose `mapM` decodes, decodes. -/
theorem RelAux.mapM_mem_isSome {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ {a : α}, a ∈ l → (f a).isSome = true
  | [], _, _, _, ha => absurd ha List.not_mem_nil
  | x :: xs, r, h, a, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, -⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha'
    · rw [hb]; rfl
    · exact RelAux.mapM_mem_isSome hbs ha'

section Helpers

variable {σ : Type} [IndCtx σ]

/-- `readLevelM` answers the decode and moves nothing. -/
theorem RelAux.readLevelM_ok {s s' : σ} {h : Handle} {u : Level}
    (hrun : (readLevelM h : AM σ Level) s = .ok (u, s')) :
    (IndCtx.store s).decodeL h = some u ∧ s' = s := by
  simp only [readLevelM, getStore, fail, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hv : (IndCtx.store s).decodeL h with
  | none => simp only [hv] at hrun; exact nomatch hrun
  | some w => simp only [hv, StateT.pure] at hrun; cases hrun; exact ⟨rfl, rfl⟩

end Helpers

section Helpers2

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- an accepted intern is a pure step, and the store's intern answered. -/
theorem RelAux.intern_step {v : Node} {s s' : σ} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hr : (intern v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern v = some (h, IndCtx.store s') := by
  obtain ⟨st', hi, rfl⟩ := ExprOpsAux.intern_ok hr
  have hg := Link.Kept.intern_grows hok.wf hk hi
  obtain ⟨hwf', -, -, -⟩ := Link.intern_spec hok.wf hk hi
  obtain ⟨a, b, c⟩ := ExprOpsAux.grow_frame hok hg hwf'
  rw [(hI (σ := σ)).store_set]
  exact ⟨⟨a, b, c⟩, hi⟩

/-- an accepted `internE (.fvar i ty)` is a pure step answering a handle that decodes to `.fvar i tyP`. -/
theorem RelAux.internFVar_run {s s' : σ} {i : Nat} {ty fv : Handle} {tyP : Expr} (hok : StateOK s)
    (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hr : (internE (.fvar i ty) : AM σ Handle) s = .ok (fv, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE fv = some (.fvar i tyP) := by
  have hk : (IndCtx.store s).KidsOK (.e (.fvar i ty)) := by
    show ((IndCtx.store s).decodeE ty).isSome = true
    rw [ht]; rfl
  obtain ⟨p, hi⟩ := RelAux.intern_step hok hk hr
  have hN := (Link.intern_spec hok.wf hk hi).2.2.1
  refine ⟨p, ?_⟩
  rw [Link.decodeE_view_lt (Link.viewE_of_node hN) (p.ok.wf.kids_lt hN)]
  simp [decodeE_ext p.ext ht]

end Helpers2

/-! ## Telescope readers -/

theorem denoteBL_eq_denoteEList {st : Store} :
    ∀ (bs : List Handle), ExprOps.denoteBL st bs = bs.mapM st.decodeE := by
  intro bs
  induction bs with
  | nil => rfl
  | cons a as ih =>
    simp only [ExprOps.denoteBL, List.mapM_cons, ih]
    cases st.decodeE a <;> cases as.mapM st.decodeE <;> rfl

section Readers

variable {σ : Type} [IndCtx σ] [IndLaw σ]

theorem stripPis_pstep {k : Nat} {s₀ s' : σ} {c : Handle} {cP : Expr}
    {r : Option (List Handle × Handle)} (hok : StateOK s₀)
    (hd : (IndCtx.store s₀).decodeE c = some cP)
    (hrun : (Ind.stripPis k c : AM σ (Option (List Handle × Handle))) s₀ = .ok (r, s')) :
    s' = s₀ ∧ ExprOps.denoteBP (IndCtx.store s₀) r = some (Expr.stripPis k cP) := by
  obtain ⟨h1, h2⟩ := ExprOpsAux.stripPis_run k hok.wf hrun
  exact ⟨h1, h2 cP hd⟩

end Readers

theorem stripPis_none {st : Store} {k : Nat} {cP : Expr}
    (h : ExprOps.denoteBP st none = some (Expr.stripPis k cP)) :
    Expr.stripPis k cP = none := by
  exact (Option.some.inj h).symm

theorem denoteBP_some {st : Store} {v : Option (List Expr × Expr)}
    {bs : List Handle} {e : Handle}
    (h : ExprOps.denoteBP st (some (bs, e)) = some v) :
    ∃ xs x, v = some (xs, x) ∧ bs.mapM st.decodeE = some xs ∧
      st.decodeE e = some x := by
  obtain ⟨xs, x, h1, h2, h3⟩ := ExprOpsAux.denoteBP_some h
  exact ⟨xs, x, h3, by rw [← denoteBL_eq_denoteEList]; exact h1, h2⟩

section Readers2

variable {σ : Type} [IndCtx σ] [IndLaw σ]

theorem piResult_run {fuel : Nat} {s s' : σ} {h r : Handle} {e : Expr}
    (hok : StateOK s) (hd : (IndCtx.store s).decodeE h = some e)
    (hrun : (Ind.piResult fuel h : AM σ Handle) s = .ok (r, s')) :
    s' = s ∧ (IndCtx.store s).decodeE r = some e.piResult := by
  obtain ⟨h1, h2⟩ := ExprOpsAux.piResult_run fuel hok.wf hrun
  exact ⟨h1, h2 e hd⟩

theorem getAppFn_run {fuel : Nat} {s₀ s' : σ} {h r : Handle} {hP : Expr}
    (hok : StateOK s₀) (hd : (IndCtx.store s₀).decodeE h = some hP)
    (hrun : (Ind.getAppFn fuel h : AM σ Handle) s₀ = .ok (r, s')) :
    s' = s₀ ∧ (IndCtx.store s₀).decodeE r = some hP.getAppFn := by
  obtain ⟨h1, h2⟩ := ExprOpsAux.getAppFn_run fuel hok.wf hrun
  exact ⟨h1, h2 hP hd⟩

theorem getAppArgs_run {fuel : Nat} {s₀ s' : σ} {h : Handle}
    {rs : List Handle} {hP : Expr} (hok : StateOK s₀)
    (hd : (IndCtx.store s₀).decodeE h = some hP)
    (hrun : (Ind.getAppArgs fuel h : AM σ (List Handle)) s₀ = .ok (rs, s')) :
    s' = s₀ ∧ rs.mapM (IndCtx.store s₀).decodeE = some hP.getAppArgs := by
  obtain ⟨h1, h2⟩ := ExprOpsAux.getAppArgs_run fuel hok.wf hrun
  exact ⟨h1, h2 hP hd⟩

theorem fvarTypeD_run {s₀ s' : σ} {h r : Handle} {hP : Expr}
    (hok : StateOK s₀) (hd : (IndCtx.store s₀).decodeE h = some hP)
    (hrun : (Ind.fvarTypeD h : AM σ Handle) s₀ = .ok (r, s')) :
    s' = s₀ ∧ (IndCtx.store s₀).decodeE r = some hP.fvarTypeD := by
  obtain ⟨h1, h2⟩ := ExprOpsAux.fvarTypeD_run hok.wf hrun
  exact ⟨h1, h2 hP hd⟩

/-! ## The interners the generators call -/

theorem internLsNode_run {s s' : σ} {v : List Handle} {vP : List Level}
    {h : Handle} (hok : StateOK s) (hv : v.mapM (IndCtx.store s).decodeL = some vP)
    (hrun : (internLsNode v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeLs h = some vP := by
  have hvok : (IndCtx.store s).KidsOK (.ls v) := fun u hu => RelAux.mapM_mem_isSome hv hu
  obtain ⟨p, hi⟩ := RelAux.intern_step hok hvok hrun
  have hn := (Link.intern_spec hok.wf hvok hi).2.2.1
  refine ⟨p, ?_⟩
  rw [Link.decodeLs_view_lt (Link.viewLs_of_node hn) (p.ok.wf.kids_lt hn),
    DecodeAux.decodeLList_eq_mapM]
  exact denoteLList_ext p.ext _ _ hv

theorem internNNode_run {s s' : σ} {v : NodeN} {h : Handle}
    (hok : StateOK s) (hv : (IndCtx.store s).KidsOK (.n v))
    (hrun : (internNNode v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeN h = SpecsAux.decodeNView (IndCtx.store s') v := by
  obtain ⟨p, hi⟩ := RelAux.intern_step hok hv hrun
  have hn := (Link.intern_spec hok.wf hv hi).2.2.1
  refine ⟨p, ?_⟩
  rw [Link.decodeN_view_lt (Link.viewN_of_node hn) (p.ok.wf.kids_lt hn)]
  cases v <;> rfl

theorem internStrN_run {s s' : σ} {p : Handle} {pm : ConLeche.Name}
    {x : Handle} {str : String} {h : Handle} (hok : StateOK s)
    (hp : (IndCtx.store s).decodeN p = some pm)
    (hx : (IndCtx.store s).decodeS x = some str)
    (hrun : (internNNode (.str p x) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeN h = some (pm.str str) := by
  have hk : (IndCtx.store s).KidsOK (.n (.str p x)) := ⟨by rw [hp]; rfl, by rw [hx]; rfl⟩
  obtain ⟨q, hd⟩ := internNNode_run hok hk hrun
  refine ⟨q, ?_⟩
  rw [hd]
  simp only [SpecsAux.decodeNView, decodeN_ext q.ext hp, decodeS_ext q.ext hx]
  rfl

end Readers2

theorem denoteEList_append {st : Store} :
    ∀ {a : List Handle} {as : List Expr} {b : List Handle} {bs : List Expr},
      a.mapM st.decodeE = some as →
      b.mapM st.decodeE = some bs →
      (a ++ b).mapM st.decodeE = some (as ++ bs) := by
  intro a
  induction a with
  | nil =>
    intro as b bs ha hb
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at ha
    subst ha
    simpa using hb
  | cons x xs ih =>
    intro as b bs ha hb
    obtain ⟨y, ys, hy, hys, rfl⟩ := denoteEList_cons_inv ha
    simp only [List.cons_append, List.mapM_cons, hy, ih hys hb, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]

section Tele

variable {σ : Type} [IndCtx σ] [IndLaw σ]

theorem piSortTeleLen?_spec : ∀ (fuel : Nat) (h : Handle) (hP : Expr),
    PSpec (σ := σ) (fun st => st.decodeE h = some hP) (Ind.piSortTeleLen? fuel h)
      (RV hP.piSortTeleLen?) := by
  intro fuel
  induction fuel with
  | zero =>
    intro h hP s₀ s' r hok hd hrun
    simp only [Ind.piSortTeleLen?] at hrun
    exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro h hP s₀ s' r hok hd hrun
    simp only [Ind.piSortTeleLen?] at hrun
    obtain ⟨v, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, hw⟩ := ExprOpsAux.view_ok h1
    cases v
    case forallE ty body =>
      obtain ⟨et, eb, rfl, hty, hb⟩ := denote_forallE_inv hok.wf hw hd
      obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨hstep, ho⟩ := ih body eb s₁ s₂ o hok hb h3
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
      refine ⟨hstep, ?_⟩
      show o.map (· + 1) = (Expr.forallE et eb).piSortTeleLen?
      rw [ho]; rfl
    case sort u =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨l, rfl, _⟩ := denote_sort_inv hok.wf hw hd
      exact ⟨PStep.refl hok, rfl⟩
    all_goals
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      refine ⟨PStep.refl hok, ?_⟩
      rw [ExprOpsAux.decodeE_view_eq hok.wf hw] at hd
      have n1 := ExprOps.denoteEView_not_forallE hd (by intro _ _ hc; cases hc)
      have n2 := ExprOps.denoteEView_not_sort hd (by intro _ hc; cases hc)
      cases hP with
      | forallE a b => exact absurd rfl (n1 a b)
      | sort l => exact absurd rfl (n2 l)
      | _ => rfl

end Tele

theorem denoteCI_not_ctor {st : Store} {ci : CInfoH} {c : ConstantInfo}
    (h : st.decCI ci = some c)
    (hne : ∀ v n1 n2 t, ci ≠ .ctorInfo v n1 n2 t) :
    ∀ v n1 n2 t, c ≠ .ctorInfo v n1 n2 t := by
  intro v n1 n2 t hc
  subst hc
  cases ci with
  | ctorInfo a b c' d => exact hne a b c' d rfl
  | _ => simp [Store.decCI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h

/-! ## The environment's own relation -/

theorem _root_.ConLecheX86.Link.Ind.EnvRel.mono {P env : Env} {fe : EnvV} {st st' : Store} {P₀ : Env}
    (h : EnvRel P env fe st) (hx : st.Ext st') (hb : EnvOK st' fe.base P₀) (hwf : st'.WF) :
    EnvRel P env fe st' := by
  exact ⟨EnvAux.transport h.ienv hb hwf hx, h.ext⟩

section EnvRelS

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- `EnvRel.mono` at a state where the core's invariant holds at a view of the same table. -/
theorem RelAux.EnvRel.mono_kok {P env P₀ env₀ : Env} {fe fe₀ : EnvV} {st : Store} {s' : σ}
    (h : EnvRel P env fe st) (hx : st.Ext (IndCtx.store s')) (hk : KOK P₀ env₀ fe₀ s')
    (hb : fe₀.base = fe.base) : EnvRel P env fe (IndCtx.store s') := by
  exact EnvRel.mono h hx (hb ▸ (hI (σ := σ)).base hk) ((hI (σ := σ)).wf hk)

theorem _root_.ConLecheX86.Link.Ind.EnvRel.ifenv {P env P₀ env₀ : Env} {fe fe₀ : EnvV} {s : σ}
    (h : EnvRel P env fe (IndCtx.store s)) (hk : KOK P₀ env₀ fe₀ s) (hb : fe₀.base = fe.base) :
    IFEnvOK env fe s := by
  exact EnvAux.IFEnvOK_ofRel h hk hb

end EnvRelS

theorem _root_.ConLecheX86.Link.Ind.EnvRel.push {P env : Env} {fe : EnvV} {st : Store} {ci : CInfoH}
    {c : ConstantInfo} (h : EnvRel P env fe st) (hwf : st.WF)
    (hci : st.decCI ci = some c) (hfresh : P.find? c.name = none) :
    EnvRel P ⟨c :: env.consts, env.tables⟩ (fe.push ci) st := by
  exact EnvAux.envRel_push h hwf hci hfresh

/-! ## The recognisers' readers -/

section Recog

variable {σ : Type} [IndCtx σ] [IndLaw σ]

theorem stripLams_pstep {k : Nat} {s₀ s' : σ} {c : Handle} {cP : Expr}
    {r : Option (List Handle × Handle)} (hok : StateOK s₀)
    (hd : (IndCtx.store s₀).decodeE c = some cP)
    (hrun : (Ind.stripLams k c : AM σ (Option (List Handle × Handle))) s₀ = .ok (r, s')) :
    s' = s₀ ∧ ExprOps.denoteBP (IndCtx.store s₀) r = some (Expr.stripLams k cP) := by
  obtain ⟨h1, h2⟩ := ExprOpsAux.stripLams_run k hok.wf hrun
  exact ⟨h1, h2 cP hd⟩

theorem lvlEq?_pstep {P env : Env} {fe : EnvV} {s s' : σ} {u v : Handle} {r : Option Bool}
    (hok : StateOK s) (hrun : (lvlEq? u v : AM σ (Option Bool)) s = .ok (r, s'))
    (hk : KOK P env fe s) (hu : ((IndCtx.store s).decodeL u).isSome)
    (hv : ((IndCtx.store s).decodeL v).isSome) : PStep s s' := by
  obtain ⟨lu, hlu⟩ := Option.isSome_iff_exists.mp hu
  obtain ⟨lv, hlv⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨hk', hx, -⟩ := (hI (σ := σ)).isEquivL hk hlu hlv hrun
  exact ⟨⟨(hI (σ := σ)).wf hk'⟩, hx,
    fun P' env' V' hk2 => ((hI (σ := σ)).isEquivL hk2 hlu hlv hrun).1⟩

theorem readLevelM_pstep {s s' : σ} {h : Handle} {u : Level}
    (hok : StateOK s) (hrun : (readLevelM h : AM σ Level) s = .ok (u, s')) : PStep s s' := by
  obtain ⟨-, rfl⟩ := RelAux.readLevelM_ok hrun
  exact PStep.refl hok

theorem readLevelM_denote_L {s₀ s s' : σ} {h : Handle} {u : Level}
    (q : PStep s₀ s) (hrun : (readLevelM h : AM σ Level) s = .ok (u, s')) :
    (IndCtx.store s).decodeL h = some u := by
  exact (RelAux.readLevelM_ok hrun).1

end Recog

/-! ## `List.mapM` at the pure frame -/

def ListRel {β γ : Type} (R : Store → β → γ → Prop) (st : Store) :
    List β → List γ → Prop
  | [], [] => True
  | b :: bs, c :: cs => R st b c ∧ ListRel R st bs cs
  | _, _ => False

section Lists

variable {σ : Type} [IndCtx σ] [IndLaw σ]

theorem mapM_pstep {α β γ : Type} (f : α → AM σ β) (g : α → γ)
    (R : Store → β → γ → Prop) (P : α → Store → Prop)
    (hRx : ∀ {st st' : Store} {b : β} {c : γ}, st.Ext st' → R st b c → R st' b c)
    (hPx : ∀ {a : α} {st st' : Store}, st.Ext st' → P a st → P a st')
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

theorem allM_E_pstep {f : Handle → AM σ Bool} {F : Expr → Bool} (Q : Store → Prop)
    (hQx : ∀ {st st' : Store}, st.Ext st' → Q st → Q st')
    (hf : ∀ (e : Handle) (eP : Expr) (s₀ s' : σ) (b : Bool), StateOK s₀ →
      Q (IndCtx.store s₀) → (IndCtx.store s₀).decodeE e = some eP → f e s₀ = .ok (b, s') →
      PStep s₀ s' ∧ b = F eP) :
    ∀ (hs : List Handle) (xs : List Expr) (s₀ s' : σ) (b : Bool),
      StateOK s₀ → Q (IndCtx.store s₀) → hs.mapM (IndCtx.store s₀).decodeE = some xs →
      hs.allM f s₀ = .ok (b, s') → PStep s₀ s' ∧ b = xs.all F := by
  intro hs
  induction hs with
  | nil =>
    intro xs s₀ s' b hok _ h hrun
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp only [List.allM] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons e es ih =>
    intro xs s₀ s' b hok hq h hrun
    obtain ⟨eP, esP, he, hes, rfl⟩ := denoteEList_cons_inv h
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
        (denoteEList_ext p1.ext _ _ hes) z1
      refine ⟨p1.trans p2, ?_⟩
      simp only [List.all_cons, ← hc, Bool.true_and, hb]

theorem anyM_E_pstep {f : Handle → AM σ Bool} {F : Expr → Bool} (Q : Store → Prop)
    (hQx : ∀ {st st' : Store}, st.Ext st' → Q st → Q st')
    (hf : ∀ (e : Handle) (eP : Expr) (s₀ s' : σ) (b : Bool), StateOK s₀ →
      Q (IndCtx.store s₀) → (IndCtx.store s₀).decodeE e = some eP → f e s₀ = .ok (b, s') →
      PStep s₀ s' ∧ b = F eP) :
    ∀ (hs : List Handle) (xs : List Expr) (s₀ s' : σ) (b : Bool),
      StateOK s₀ → Q (IndCtx.store s₀) → hs.mapM (IndCtx.store s₀).decodeE = some xs →
      hs.anyM f s₀ = .ok (b, s') → PStep s₀ s' ∧ b = xs.any F := by
  intro hs
  induction hs with
  | nil =>
    intro xs s₀ s' b hok _ h hrun
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp only [List.anyM] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons e es ih =>
    intro xs s₀ s' b hok hq h hrun
    obtain ⟨eP, esP, he, hes, rfl⟩ := denoteEList_cons_inv h
    simp only [List.anyM] at hrun
    obtain ⟨c, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hc⟩ := hf e eP s₀ s1 c hok hq he k1
    cases c with
    | true =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      refine ⟨p1, ?_⟩
      simp only [List.any_cons, ← hc, Bool.true_or]
    | false =>
      obtain ⟨p2, hb⟩ := ih esP s1 s' b p1.ok (hQx p1.ext hq)
        (denoteEList_ext p1.ext _ _ hes) z1
      refine ⟨p1.trans p2, ?_⟩
      simp only [List.any_cons, ← hc, Bool.false_or, hb]

end Lists

theorem ListRel.toEList {st : Store} :
    ∀ {bs : List Handle} {cs : List Expr},
      ListRel (fun st b c => st.decodeE b = some c) st bs cs →
      bs.mapM st.decodeE = some cs := by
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
      simp only [List.mapM_cons, h1, ih h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-! ## `fvarB`, and reading the index at `ReadOK` -/

section Ranges

variable {σ : Type} [IndCtx σ] [IndLaw σ]

theorem fvarB_pstep {fuel : Nat} {s₀ s' : σ} {e : Handle} {eP : Expr}
    {r : Nat} (hok : StateOK s₀) (hd : (IndCtx.store s₀).decodeE e = some eP)
    (hrun : (Ind.fvarB fuel e : AM σ Nat) s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ IndCtx.store s' = IndCtx.store s₀ ∧ r = Expr.fvarB eP := by
  obtain ⟨rfl, h2⟩ := ExprOpsAux.fvarB_run hok.wf hrun
  exact ⟨PStep.refl hok, rfl, by rw [Expr.fvarB_eq]; exact h2 eP hd⟩

theorem allM_E_ckQ {P env : Env} {fe : EnvV} {f : Handle → AM σ Bool}
    {F : Expr → Bool} (Q : Store → Prop)
    (hQ : ∀ {st st' : Store}, st.Ext st' → Q st → Q st')
    (hf : ∀ (e : Handle) (eP : Expr) (s₀ s' : σ) (x : Bool), ReadOK P env fe s₀ →
      Q (IndCtx.store s₀) → (IndCtx.store s₀).decodeE e = some eP → f e s₀ = .ok (x, s') →
      PStep s₀ s' ∧ x = F eP) :
    ∀ (es : List Handle) (esP : List Expr) (s₀ s' : σ) (x : Bool),
      ReadOK P env fe s₀ → Q (IndCtx.store s₀) → es.mapM (IndCtx.store s₀).decodeE = some esP →
      es.allM f s₀ = .ok (x, s') → PStep s₀ s' ∧ x = esP.all F := by
  intro es
  induction es with
  | nil =>
    intro esP s₀ s' x hok _ h hrun
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp only [List.allM] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok.state, rfl⟩
  | cons e es ih =>
    intro esP s₀ s' x hok hq h hrun
    obtain ⟨eP, rest, he, hr, rfl⟩ := denoteEList_cons_inv h
    simp only [List.allM] at hrun
    obtain ⟨c, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hc⟩ := hf e eP s₀ s1 c hok hq he k1
    cases c with
    | false =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      exact ⟨p1, by simp only [List.all_cons, ← hc, Bool.false_and]⟩
    | true =>
      obtain ⟨p2, hx⟩ := ih rest s1 s' x (hok.mono p1.ok p1.ext p1.kok) (hQ p1.ext hq)
        (denoteEList_ext p1.ext _ _ hr) z1
      exact ⟨p1.trans p2, by simp only [List.all_cons, ← hc, Bool.true_and, hx]⟩

/-! ## The level instantiation at the core grade -/

theorem instLPFast_cstep {P env : Env} {fe : EnvV} {s s' : σ}
    {ks : List Handle} {us e r : Handle} {ksv : List ConLeche.Name}
    {usv : List Level} {eP : Expr} (hok : CheckOK P env fe s)
    (hks : ks.mapM (IndCtx.store s).decodeN = some ksv)
    (hus : (IndCtx.store s).decodeLs us = some usv) (he : (IndCtx.store s).decodeE e = some eP)
    (hrun : (Ind.instLPFast Ind.coreWalkFuel ks us e : AM σ Handle) s = .ok (r, s')) :
    CoreStep P env fe s s' ∧
      (IndCtx.store s').decodeE r = some (eP.instantiateLevelParams ksv usv) := by
  obtain ⟨hst, hx, hk, hrel⟩ := AM.of_run (P := fun t => t = s) rfl hrun
    (ExprOps.instLPFast_spec Ind.coreWalkFuel s ks us e ksv usv hok.state hks hus (by rw [he]; rfl))
  exact ⟨⟨⟨hst, hk _ _ _ hok.kok, hok.ext⟩, hx⟩, hrel eP he⟩

end Ranges

/-! ## The telescope opener -/

def denoteOpen (st : Store) :
    Option (List Handle × Handle) → Option (Option (List Expr × Expr))
  | none => some none
  | some (fvs, e) =>
    (fvs.mapM st.decodeE).bind fun xs => (st.decodeE e).map fun x => some (xs, x)

theorem denoteOpen_some {st : Store} {fvs : List Handle} {e : Handle}
    {xs : List Expr} {x : Expr} (h1 : fvs.mapM st.decodeE = some xs)
    (h2 : st.decodeE e = some x) : denoteOpen st (some (fvs, e)) = some (some (xs, x)) := by
  simp [denoteOpen, h1, h2]

theorem denoteOpen_some_inv {st : Store} {fvs : List Handle} {e : Handle}
    {o : Option (List Expr × Expr)} (h : denoteOpen st (some (fvs, e)) = some o) :
    ∃ xs x, o = some (xs, x) ∧ fvs.mapM st.decodeE = some xs ∧
      st.decodeE e = some x := by
  simp only [denoteOpen, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨xs, h1, x, h2, rfl⟩ := h
  exact ⟨xs, x, rfl, h1, h2⟩

def denoteRaw (st : Store) :
    Option (List Handle × Array Handle × Handle) → Option (Option (List Expr × List Expr × Expr))
  | none => some none
  | some (fvs, acc, e) =>
    (fvs.mapM st.decodeE).bind fun xs =>
      (acc.toList.mapM st.decodeE).bind fun ws =>
        (st.decodeE e).map fun x => some (xs, ws.reverse, x)

theorem denoteRaw_some_inv {st : Store} {fvs : List Handle} {acc : Array Handle} {e : Handle}
    {o : Option (List Expr × List Expr × Expr)}
    (h : denoteRaw st (some (fvs, acc, e)) = some o) :
    ∃ xs ws x, o = some (xs, ws, x) ∧ fvs.mapM st.decodeE = some xs ∧
      ExprOps.InstLVec st acc ws ∧ st.decodeE e = some x := by
  simp only [denoteRaw, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨xs, h1, ws, h2, x, h3, rfl⟩ := h
  exact ⟨xs, ws.reverse, x, rfl, h1, by simp [ExprOps.InstLVec, h2], h3⟩

section Opener

variable {σ : Type} [IndCtx σ] [IndLaw σ]

theorem openPisAtFvars_run : ∀ (n : Nat) {i : Nat} {h : Handle} {hP : Expr}
    {s₀ s' : σ} {r : Option (List Handle × Handle)},
    StateOK s₀ → (IndCtx.store s₀).decodeE h = some hP →
    (Ind.openPisAtFvars n h i : AM σ (Option (List Handle × Handle))) s₀ = .ok (r, s') →
    PStep s₀ s' ∧ denoteOpen (IndCtx.store s') r = some (ConLeche.openPisAtFvars n hP i) := by
  intro n
  induction n with
  | zero =>
    intro i h hP s₀ s' r hok hh hrun
    simp only [Ind.openPisAtFvars] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, by simp [denoteOpen, hh, ConLeche.openPisAtFvars]⟩
  | succ n ih =>
    intro i h hP s₀ s' r hok hh hrun
    simp only [Ind.openPisAtFvars] at hrun
    obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, v₀, hv₀, rfl⟩ := ExprOpsAux.tagOf_ok k1
    by_cases ht : (ExprOpsAux.tagV v₀ == ETag.forallE) = true
    · rw [ite_eq_left ht] at z1
      obtain ⟨ty, b, rfl⟩ := ExprOpsAux.tagV_forallE (by simpa using ht)
      obtain ⟨v, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨rfl, hv⟩ := ExprOpsAux.view_ok k2
      rw [hv₀] at hv
      cases hv
      obtain ⟨domP, bodyP, rfl, hd, hb⟩ := denote_forallE_inv hok.wf hv₀ hh
      obtain ⟨fv, s3, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨p3, hfv⟩ := RelAux.internFVar_run hok hd k3
      obtain ⟨op, s4, k4, z4⟩ := AM.bind_ok z3
      have hb3 : (IndCtx.store s3).decodeE b = some bodyP := decodeE_ext p3.ext hb
      obtain ⟨h1, h2, h4, h7⟩ := ExprOps.instantiate1Fast_run p3.ok hfv
        (by rw [hb3]; rfl) k4
      have p4 : PStep s3 s4 := ⟨h1, h2, h4⟩
      have hop : (IndCtx.store s4).decodeE op = some (bodyP.instantiate1 (.fvar i domP) 0) :=
        h7 _ hb3
      obtain ⟨o, s5, k5, z5⟩ := AM.bind_ok z4
      obtain ⟨p5, ho⟩ := ih p4.ok hop k5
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
        obtain ⟨xs, x, hx, hx1, hx2⟩ := denoteOpen_some_inv ho
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z5
        refine ⟨p35, ?_⟩
        rw [hx]
        refine denoteOpen_some ?_ hx2
        simp only [List.mapM_cons, decodeE_ext (p4.ext.trans p5.ext) hfv, hx1, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def]
    · rw [ite_eq_right ht] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      refine ⟨PStep.refl hok, ?_⟩
      rw [ExprOpsAux.decodeE_view_eq hok.wf hv₀] at hh
      have n1 := ExprOps.denoteEView_not_forallE hh (by
        rintro ty b rfl; exact ht (by rfl))
      cases hP with
      | forallE a b => exact absurd rfl (n1 a b)
      | _ => rfl

theorem openPisRawGo_run : ∀ (n : Nat) {acc : Array Handle} {ws : List Expr}
    {i : Nat} {h : Handle} {hP : Expr} {s₀ s' : σ}
    {r : Option (List Handle × Array Handle × Handle)},
    StateOK s₀ → ExprOps.InstLVec (IndCtx.store s₀) acc ws → (IndCtx.store s₀).decodeE h = some hP →
    (Ind.openPisRawGoSh acc n h i : AM σ (Option (List Handle × Array Handle × Handle))) s₀ =
      .ok (r, s') →
    PStep s₀ s' ∧ denoteRaw (IndCtx.store s') r = some (ConLeche.openPisRawGoC ws n hP i) := by
  intro n
  induction n with
  | zero =>
    intro acc ws i h hP s₀ s' r hok hacc hh hrun
    simp only [Ind.openPisRawGoSh] at hrun
    have hacc' : acc.toList.mapM (IndCtx.store s₀).decodeE = some ws.reverse := hacc
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨PStep.refl hok, ?_⟩
    simp [denoteRaw, hacc', hh, ConLeche.openPisRawGoC]
  | succ n ih =>
    intro acc ws i h hP s₀ s' r hok hacc hh hrun
    simp only [Ind.openPisRawGoSh] at hrun
    obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, v₀, hv₀, rfl⟩ := ExprOpsAux.tagOf_ok k1
    by_cases ht : (ExprOpsAux.tagV v₀ == ETag.forallE) = true
    · rw [ite_eq_left ht] at z1
      obtain ⟨ty, b, rfl⟩ := ExprOpsAux.tagV_forallE (by simpa using ht)
      obtain ⟨v, s2, k2, z2⟩ := AM.bind_ok z1
      obtain ⟨rfl, hv⟩ := ExprOpsAux.view_ok k2
      rw [hv₀] at hv
      cases hv
      obtain ⟨domP, bodyP, rfl, hd, hb⟩ := denote_forallE_inv hok.wf hv₀ hh
      obtain ⟨dd, s3, k3, z3⟩ := AM.bind_ok z2
      obtain ⟨h1, h2, h4, h7⟩ := ExprOps.instantiateListFast_run hok hacc
        (by rw [hd]; rfl) k3
      have p3 : PStep _ s3 := ⟨h1, h2, h4⟩
      have hdd : (IndCtx.store s3).decodeE dd = some (domP.instantiateList ws 0) := h7 _ hd
      obtain ⟨fv, s4, k4, z4⟩ := AM.bind_ok z3
      obtain ⟨p4, hfv⟩ := RelAux.internFVar_run p3.ok hdd k4
      have hpush : ExprOps.InstLVec (IndCtx.store s4) (acc.push fv)
          (.fvar i (domP.instantiateList ws 0) :: ws) := by
        unfold ExprOps.InstLVec
        rw [Array.toList_push, List.reverse_cons]
        exact denoteEList_append (denoteEList_ext (p3.ext.trans p4.ext) _ _ hacc)
          (by simp [hfv])
      have hb4 : (IndCtx.store s4).decodeE b = some bodyP := decodeE_ext (p3.ext.trans p4.ext) hb
      obtain ⟨o, s5, k5, z5⟩ := AM.bind_ok z4
      obtain ⟨p5, ho⟩ := ih p4.ok hpush hb4 k5
      have p35 := p3.trans (p4.trans p5)
      simp only [ConLeche.openPisRawGoC, Expr.instantiateListC_spec]
      cases o with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z5
        refine ⟨p35, ?_⟩
        have hn : ConLeche.openPisRawGoC (.fvar i (domP.instantiateList ws 0) :: ws) n
            bodyP (i + 1) = none := (Option.some.inj ho).symm
        simp [denoteRaw, hn]
      | some q =>
        obtain ⟨fvs, acc', e⟩ := q
        obtain ⟨xs, ws', x, hx, hx1, hx2, hx3⟩ := denoteRaw_some_inv ho
        have hx2' : acc'.toList.mapM (IndCtx.store s5).decodeE = some ws'.reverse := hx2
        obtain ⟨rfl, rfl⟩ := AM.pure_ok z5
        refine ⟨p35, ?_⟩
        rw [hx]
        simp [denoteRaw, List.mapM_cons, decodeE_ext p5.ext hfv, hx1, hx2', hx3]
    · rw [ite_eq_right ht] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      refine ⟨PStep.refl hok, ?_⟩
      rw [ExprOpsAux.decodeE_view_eq hok.wf hv₀] at hh
      have n1 := ExprOps.denoteEView_not_forallE hh (by
        rintro ty b rfl; exact ht (by rfl))
      cases hP with
      | forallE a b => exact absurd rfl (n1 a b)
      | _ => rfl

theorem openPisAtFvarsF_run {n i : Nat} {h : Handle} {hP : Expr} {s₀ s' : σ}
    {r : Option (List Handle × Handle)} (hok : StateOK s₀)
    (hh : (IndCtx.store s₀).decodeE h = some hP)
    (hrun : (Ind.openPisAtFvarsF n h i : AM σ (Option (List Handle × Handle))) s₀ = .ok (r, s')) :
    PStep s₀ s' ∧ denoteOpen (IndCtx.store s') r = some (ConLeche.openPisAtFvars n hP i) := by
  rw [← ConLeche.Cached.openPisAtFvarsC_eq]
  simp only [Ind.openPisAtFvarsF] at hrun
  obtain ⟨o, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, ho⟩ := openPisRawGo_run n hok
    (show ExprOps.InstLVec (IndCtx.store s₀) #[] [] from rfl) hh k1
  simp only [ConLeche.openPisAtFvarsC, ConLeche.openPisAtFvarsGoC]
  cases o with
  | some q =>
    obtain ⟨fvs, acc, e⟩ := q
    obtain ⟨xs, ws, x, hx, h1, h2, h3⟩ := denoteRaw_some_inv ho
    rw [hx]
    dsimp only at z1
    obtain ⟨b, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨h1', h2', h4', h7'⟩ := ExprOps.instantiateListFast_run p1.ok h2
      (by rw [h3]; rfl) k2
    have p2 : PStep s1 s2 := ⟨h1', h2', h4'⟩
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1.trans p2, ?_⟩
    simp only [Expr.instantiateListC_spec]
    exact denoteOpen_some (denoteEList_ext p2.ext _ _ h1) (h7' _ h3)
  | none =>
    have hn : ConLeche.openPisRawGoC [] n hP i = none := (Option.some.inj ho).symm
    rw [hn]
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    exact ⟨p1, rfl⟩

end Opener

end ConLecheX86.Link.Ind.Facts
