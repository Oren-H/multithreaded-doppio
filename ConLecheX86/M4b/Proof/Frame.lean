-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module
public import ConLecheX86.M4b.Link
public import ConLecheX86.M2.ResOK

@[expose] public section

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

/-! ## The law: what the tier's proofs assume of the context -/

/-- **The hypothesis on the context's entry points** (`IndHyp`'s clauses, on `IndCtx`'s fields). -/
structure ISpec (σ : Type) [IndCtx σ] (KOK : Env → Env → EnvV → σ → Prop) : Prop where
  infer : ∀ {P env : Env} {s s' : σ} {V : EnvV} {d : Nat} {h r : Handle} {e : Expr},
    EnvWF env → KOK P env V s → (IndCtx.store s).decodeE h = some e → Expr.WScoped d e →
    IndCtx.infer V d h s = .ok (r, s') →
      KOK P env V s' ∧ (IndCtx.store s).Ext (IndCtx.store s') ∧
      ∃ v, (IndCtx.store s').decodeE r = some v ∧ Expr.WScoped d v ∧
        (pureOps .verified).inferType env d e = .ok v
  ensureSort : ∀ {P env : Env} {s s' : σ} {V : EnvV} {d : Nat} {h r : Handle} {e : Expr},
    EnvWF env → KOK P env V s → (IndCtx.store s).decodeE h = some e → Expr.WScoped d e →
    IndCtx.ensureSort V d h s = .ok (r, s') →
      KOK P env V s' ∧ (IndCtx.store s).Ext (IndCtx.store s') ∧
      ∃ u, (IndCtx.store s').decodeL r = some u ∧ (pureOps .verified).ensureSort env d e = .ok u
  defeq : ∀ {P env : Env} {s s' : σ} {V : EnvV} {d : Nat} {a b : Handle} {ea eb : Expr} {x : Bool},
    EnvWF env → KOK P env V s → (IndCtx.store s).decodeE a = some ea → (IndCtx.store s).decodeE b = some eb →
    Expr.WScoped d ea → Expr.WScoped d eb →
    IndCtx.defeq V d a b s = .ok (x, s') →
      KOK P env V s' ∧ (IndCtx.store s).Ext (IndCtx.store s') ∧
        (pureOps .verified).isDefEq env d ea eb = .ok x
  whnf : ∀ {P env : Env} {s s' : σ} {V : EnvV} {d : Nat} {h r : Handle} {e : Expr},
    EnvWF env → KOK P env V s → (IndCtx.store s).decodeE h = some e → Expr.WScoped d e →
    IndCtx.whnf V d h s = .ok (r, s') →
      KOK P env V s' ∧ (IndCtx.store s).Ext (IndCtx.store s') ∧
      ∃ v, (IndCtx.store s').decodeE r = some v ∧ Expr.WScoped d v ∧
        (pureOps .verified).whnf env d e = .ok v
  isEquivL : ∀ {P env : Env} {s s' : σ} {V : EnvV} {u v : Handle} {lu lv : Level} {r : Option Bool},
    KOK P env V s → (IndCtx.store s).decodeL u = some lu → (IndCtx.store s).decodeL v = some lv →
    IndCtx.isEquivL u v s = .ok (r, s') →
      KOK P env V s' ∧ (IndCtx.store s).Ext (IndCtx.store s') ∧ r = some (Level.isEquiv lu lv)
  /-- `Level.leq` on two level handles (M4a's `CoreSpec.leqL`; the knot's `leqLH`). -/
  leqL : ∀ {P env : Env} {s s' : σ} {V : EnvV} {u v : Handle} {lu lv : Level} {r : Option Bool},
    KOK P env V s → (IndCtx.store s).decodeL u = some lu → (IndCtx.store s).decodeL v = some lv →
    IndCtx.leqL u v s = .ok (r, s') →
      KOK P env V s' ∧ (IndCtx.store s).Ext (IndCtx.store s') ∧ r = some (Level.leq lu lv)
  /-- M4a's constant check at a view (`IndHyp.ccv`). -/
  ccv : ∀ {P env : Env} {s s' : σ} {V : EnvV} {cv : CValH} {c : ConstantVal}
      {allowOp allowReduce allowSorry : Bool},
    EnvWF env → KOK P env V s → (IndCtx.store s).decCV cv = some c →
    IndCtx.checkConstantVal V cv allowOp allowReduce allowSorry s = .ok ((), s') →
      KOK P env V s' ∧ (IndCtx.store s).Ext (IndCtx.store s') ∧
      checkConstantVal (pureOps .verified) env c allowOp allowReduce allowSorry = .ok () ∧
      resolves env c.type = true
  store_set : ∀ (s : σ) (st : Store), IndCtx.store (IndCtx.setStore s st) = st
  store_bump : ∀ (s : σ), IndCtx.store (IndCtx.bumpGen s) = IndCtx.store s
  bump : ∀ {P env V s}, KOK P env V s → KOK P env V (IndCtx.bumpGen s)
  wf : ∀ {P env V s}, KOK P env V s → (IndCtx.store s).WF
  /-- no variable of the core is open between two questions -/
  ctx : ∀ {P env V s}, KOK P env V s → (IndCtx.store s).ctx = []
  base : ∀ {P env V s}, KOK P env V s → EnvOK (IndCtx.store s) V.base P
  view : ∀ {P env V s}, KOK P env V s → EnvOKV (IndCtx.store s) V env
  res : ∀ {P env V s}, KOK P env V s → (IndCtx.store s).ResOK P
  recs : ∀ {P env V s}, KOK P env V s → PhaseEnv env
  /-- an intern between core calls keeps `KOK` (M4a's `CoreSpec.grow`) -/
  grow : ∀ {P env V s} {st' : Store}, KOK P env V s → Link.Kept.Grows (IndCtx.store s) st' →
    st'.WF → KOK P env V (IndCtx.setStore s st')
  kept : ∀ {P env env' : Env} {V V' : EnvV} {s : σ},
    KOK P env V s → Kept.EnvExtT P env → Kept.EnvExtT P env' → V'.base = V.base →
    EnvOKV (IndCtx.store s) V' env' → PhaseEnv env' → KOK P env' V' (IndCtx.bumpGen s)

/-- **The law** the tier's proofs carry as an instance: the invariant and its hypothesis. -/
class IndLaw (σ : Type) [IndCtx σ] where
  KOK : Env → Env → EnvV → σ → Prop
  spec : ISpec σ KOK

/-- `IndHyp` IS the law at `IndCtx.ofCore C ccv`. -/
theorem IndHyp.toI {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop}
    {ccv : EnvV → CValH → Bool → Bool → Bool → WM C.CS Unit} (H : IndHyp C KOK ccv) :
    @ISpec C.CS (IndCtx.ofCore C ccv) KOK :=
  @ISpec.mk C.CS (IndCtx.ofCore C ccv) KOK H.core.infer H.core.ensureSort H.core.defeq H.core.whnf H.core.isEquivL H.core.leqL H.ccv
    H.core.store_with H.core.store_bump H.core.bump H.core.wf H.core.ctx H.core.base H.core.view H.core.res H.core.recs H.core.grow H.kept

/-- The law of `IndHyp`, as a value (pass it with `(law := ...)` or `@`). -/
@[instance_reducible] def IndHyp.law {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop}
    {ccv : EnvV → CValH → Bool → Bool → Bool → WM C.CS Unit} (H : IndHyp C KOK ccv) :
    @IndLaw C.CS (IndCtx.ofCore C ccv) :=
  @IndLaw.mk C.CS (IndCtx.ofCore C ccv) KOK H.toI

/-- Below the door the maker of a variable is the intern, as a program. -/
theorem internFVarE_eq {σ : Type} [IndCtx σ] {k : Nat} {ty : Handle} (hk : k < 2 ^ 29) :
    (Ind.internFVarE k ty : AM σ Handle) = Ind.intern (.e (.fvar k ty)) := by
  unfold Ind.internFVarE Ind.intern
  simp only [Link.mkFVar_eq hk]
  rfl

section Frame

/-- A range up to `2 ^ 29`; every larger one is `2 ^ 29 + 1`. -/
def rangeCut (n : Nat) : Nat := min n (2 ^ 29 + 1)

theorem rangeCut_le {a b c : Nat} (h : rangeCut a = rangeCut b) (hc : c ≤ 2 ^ 29) : a ≤ c ↔ b ≤ c := by
  unfold rangeCut at h; omega

theorem rangeCut_max {a b a' b' : Nat} (h : rangeCut a = rangeCut a') (h' : rangeCut b = rangeCut b') : rangeCut (max a b) = rangeCut (max a' b') := by
  unfold rangeCut at *; omega

theorem numIn_nil_ge {h k : Nat} (hk : 2 ^ 29 ≤ k) : 2 ^ 29 ≤ Store.numIn [] h k := by
  unfold Store.numIn
  rw [if_neg (Nat.not_lt.mpr hk)]
  simp only [List.idxOf?_nil]
  omega

theorem rangeCut_numIn {ctx : List Handle} (hctx : ctx = []) (h k : Nat) : rangeCut (k + 1) = rangeCut (Store.numIn ctx h k + 1) := by
  subst hctx
  by_cases hk : k < 2 ^ 29
  · rw [Store.numIn_nil hk]
  · have := numIn_nil_ge (h := h) (Nat.le_of_not_lt hk)
    unfold rangeCut; omega

/-- A number below `2 ^ 29` is the node's exactly where it is the variable's. -/
theorem numIn_eq_iff {ctx : List Handle} (hctx : ctx = []) {h k c : Nat} (hc : c < 2 ^ 29) : Store.numIn ctx h k = c ↔ k = c := by
  subst hctx
  by_cases hk : k < 2 ^ 29
  · rw [Store.numIn_nil hk]
  · have := numIn_nil_ge (h := h) (Nat.le_of_not_lt hk)
    omega

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- The law's invariant, by its short name. -/
abbrev KOK : Env → Env → EnvV → σ → Prop := IndLaw.KOK

/-- The law's hypothesis, by its short name. -/
theorem hI : ISpec σ (KOK (σ := σ)) := IndLaw.spec

/-! ## Running an `AM` do-block -/

/-- the `AM` bind, applied. -/
theorem AM.bind_apply {α β : Type} (x : AM σ α) (f : α → AM σ β) (s : σ) :
    (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl

/-- the `AM` bind's inversion: an accepting composite is two accepting halves. -/
theorem AM.bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ}
    {b : β} (h : (x >>= f) s = .ok (b, s')) :
    ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  rw [AM.bind_apply] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p =>
    obtain ⟨a, s₁⟩ := p
    intro h
    exact ⟨a, s₁, rfl, h⟩

/-- `fail` as an equation. -/
theorem fail_apply {α : Type} (e : Ind.CheckError) (s : σ) :
    (fail e : AM σ α) s = .error e.exit := rfl

/-- **a program that cannot succeed**. -/
def AM.Never {α : Type} (x : AM σ α) : Prop :=
  ∀ (s : σ) (a : α) (s' : σ), x s ≠ .ok (a, s')

theorem AM.Never.fail {α : Type} (e : Ind.CheckError) :
    AM.Never (fail e : AM σ α) := by
  intro s a s' h; rw [fail_apply] at h; exact nomatch h

theorem AM.Never.bind {α β : Type} {x : AM σ α} {g : α → AM σ β}
    (h : ∀ a, AM.Never (g a)) : AM.Never (x >>= g) := by
  intro s b s' hb
  obtain ⟨a, s₁, _, h2⟩ := AM.bind_ok hb
  exact h a s₁ b s' h2

/-- an `if` in `AM`, inverted. -/
theorem AM.ite_ok {α : Type} {c : Prop} [Decidable c] {X Y : AM σ α}
    {s s' : σ} {a : α} (h : (if c then X else Y) s = .ok (a, s')) :
    (c ∧ X s = .ok (a, s')) ∨ (¬ c ∧ Y s = .ok (a, s')) := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact Or.inl ⟨hc, h⟩
  · rw [ite_eq_right hc] at h; exact Or.inr ⟨hc, h⟩

/-- `pure` in `AM`, inverted. -/
theorem AM.pure_ok {α : Type} {a b : α} {s s' : σ}
    (h : (pure a : AM σ α) s = .ok (b, s')) : b = a ∧ s' = s := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- a `fail` never returns. -/
theorem AM.fail_ok {α : Type} {e : Ind.CheckError} {s s' : σ} {a : α}
    (h : (fail e : AM σ α) s = .ok (a, s')) : False := by
  rw [fail_apply] at h; exact nomatch h

/-- a `throw` never returns. -/
theorem AM.throw_ok {α : Type} {e : Exit} {s s' : σ} {a : α}
    (h : (throw e : AM σ α) s = .ok (a, s')) : False := by
  exact nomatch h

/-- `get` moves nothing and answers the state. -/
theorem AM.get_ok {s s' t : σ} (h : (get : AM σ σ) s = .ok (t, s')) :
    t = s ∧ s' = s := by
  have he : ((s, s) : σ × σ) = (t, s') := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

/-- `set` answers `()` at the state it was handed. -/
theorem AM.set_ok {s s' t : σ} {u : Unit}
    (h : (set t : AM σ Unit) s = .ok (u, s')) : s' = t := by
  have he : (((), t) : Unit × σ) = (u, s') := Except.ok.inj h
  exact (congrArg Prod.snd he).symm

/-- `modify` answers `()` at the modified state. -/
theorem AM.modify_ok {s s' : σ} {f : σ → σ} {u : Unit}
    (h : (modify f : AM σ Unit) s = .ok (u, s')) : s' = f s := by
  have he : (((), f s) : Unit × σ) = (u, s') := Except.ok.inj h
  exact (congrArg Prod.snd he).symm

theorem AM.Never.of_bind_left {α β : Type} {x : AM σ α} {g : α → AM σ β}
    (h : AM.Never x) : AM.Never (x >>= g) := by
  intro s b s' hb
  obtain ⟨a, s1, h1, _⟩ := AM.bind_ok hb
  exact h s a s1 h1

theorem AM.Never.fail_any {α β : Type} {e : Ind.CheckError} {g : α → AM σ β} :
    AM.Never ((Ind.fail e : AM σ α) >>= g) :=
  AM.Never.of_bind_left (AM.Never.fail e)

/-- `if c then <a failing block>`, inverted. -/
theorem AM.dguard_ok {α : Type} {c : Prop} [Decidable c] {X Y : AM σ α}
    {s s' : σ} {a : α} (hX : AM.Never X)
    (h : (if c then X else Y) s = .ok (a, s')) : ¬ c ∧ Y s = .ok (a, s') := by
  rcases AM.ite_ok h with ⟨_, hbad⟩ | ⟨hc, hgood⟩
  · exact absurd hbad (hX s a s')
  · exact ⟨hc, hgood⟩

/-- `unless c do <a failing block>`, inverted. -/
theorem AM.dunless_ok {α : Type} {c : Prop} [Decidable c] {X Y : AM σ α}
    {s s' : σ} {a : α} (hX : AM.Never X)
    (h : (if c then Y else X) s = .ok (a, s')) : c ∧ Y s = .ok (a, s') := by
  rcases AM.ite_ok h with ⟨hc, hgood⟩ | ⟨_, hbad⟩
  · exact ⟨hc, hgood⟩
  · exact absurd hbad (hX s a s')

/-- a leading `pure` in a do-block is transparent. -/
theorem AM.pure_bind_ok {α β : Type} {a : α} {g : α → AM σ β} {s s' : σ}
    {b : β} (h : ((pure a : AM σ α) >>= g) s = .ok (b, s')) :
    g a s = .ok (b, s') := h

theorem internFVarE_inv {k : Nat} {ty h : Handle} {s s' : σ} (hrun : (Ind.internFVarE k ty : AM σ Handle) s = .ok (h, s')) :
    k < 2 ^ 29 ∧ (Ind.intern (.e (.fvar k ty)) : AM σ Handle) s = .ok (h, s') := by
  have hk : k < 2 ^ 29 := by
    by_cases hk : k < 2 ^ 29
    · exact hk
    · unfold Ind.internFVarE at hrun
      obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
      have : st.mkFVar k ty = none := by unfold Store.mkFVar; rw [if_neg hk]
      rw [this] at h2
      exact absurd h2 (fun hc => nomatch hc)
  refine ⟨hk, ?_⟩
  unfold Ind.internFVarE at hrun
  unfold Ind.intern
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  rw [Link.mkFVar_eq hk] at h2
  rw [AM.bind_apply, h1]
  exact h2

/-! ## The pure frame -/

/-- con-ron `StateOK`: the store clause. -/
structure StateOK (s : σ) : Prop where
  wf : (IndCtx.store s).WF
  /-- no variable of the core is open: the block's own have numbers of their own -/
  ctx : (IndCtx.store s).ctx = []

/-- con-ron `PStep`: **the frame of the PURE grade**: the store is well formed and only
grew, and the core's invariant holds after the step at every view it held at before (a pure-grade run
interns and compares levels; it calls no knot). -/
structure PStep (s s' : σ) : Prop where
  ok : StateOK s'
  ext : (IndCtx.store s).Ext (IndCtx.store s')
  kok : ∀ (P env : Env) (V : EnvV), KOK P env V s → KOK P env V s'

theorem PStep.refl {s : σ} (h : StateOK s) : PStep s s :=
  ⟨h, Store.Ext.refl _, fun _ _ _ hk => hk⟩

theorem PStep.trans {a b c : σ} (h₁ : PStep a b) (h₂ : PStep b c) : PStep a c :=
  ⟨h₂.ok, h₁.ext.trans h₂.ext, fun P env V hk => h₂.kok P env V (h₁.kok P env V hk)⟩

theorem PStep.bump {s : σ} (h : StateOK s) : PStep s (IndCtx.bumpGen s) :=
  ⟨⟨by rw [hI.store_bump]; exact h.wf, by rw [hI.store_bump]; exact h.ctx⟩,
   by rw [hI.store_bump]; exact Store.Ext.refl _,
   fun _ _ _ hk => hI.bump hk⟩

variable (σ) in
/-- con-ron `PSpec`: **the PURE grade's statement**: from a well-formed store, an
ACCEPTING run returns an answer related to the pure side's by `R`, having only grown the store. -/
def PSpec {α : Type} (Pre : Store → Prop) (c : AM σ α) (R : Store → α → Prop) : Prop :=
  ∀ (s₀ s' : σ) (r : α), StateOK s₀ → Pre (IndCtx.store s₀) → c s₀ = .ok (r, s') →
    PStep s₀ s' ∧ R (IndCtx.store s') r

/-- con-ron `PT`: the empty precondition. -/
abbrev PT : Store → Prop := fun _ => True

variable (σ) in
/-- con-ron `PSpecP` (the pure grade at a pin read): the model's pins are interned names, so it is
`PSpec`. -/
abbrev PSpecP {α : Type} (Pre : Store → Prop) (c : AM σ α) (R : Store → α → Prop) : Prop :=
  PSpec σ Pre c R

variable (σ) in
/-- con-ron `PSpecL` (the pure grade with the level read-back cache): the model's read-backs are
decodes, so it is `PSpec`. -/
abbrev PSpecL {α : Type} (Pre : Store → Prop) (c : AM σ α) (R : Store → α → Prop) : Prop :=
  PSpec σ Pre c R

end Frame

/-! ### The `Option` lift and the answer relations -/

/-- con-ron `ROp`: an answer relation lifted through `Option`, both directions. -/
def ROp {α β : Type} (R : β → Store → α → Prop) (x : Option β) : Store → Option α → Prop
  | _, none => x = none
  | st, some a => ∃ b, x = some b ∧ R b st a

/-- an expression handle decodes to a given `Expr`. -/
abbrev RE (v : Expr) : Store → Handle → Prop := fun st r => st.decodeE r = some v
/-- a level handle decodes to a given `Level`. -/
abbrev RL (u : Level) : Store → Handle → Prop := fun st r => st.decodeL r = some u
/-- a level-LIST handle decodes to a given `List Level`. -/
abbrev RLs (us : List Level) : Store → Handle → Prop := fun st r => st.decodeLs r = some us
/-- a LIST of expression handles decodes to a given `List Expr`. -/
abbrev REL (vs : List Expr) : Store → List Handle → Prop := fun st r => r.mapM st.decodeE = some vs
/-- an ARRAY of expression handles decodes to a given `Array Expr`. -/
abbrev REA (vs : Array Expr) : Store → Array Handle → Prop :=
  fun st r => r.toList.mapM st.decodeE = some vs.toList
/-- a representation-free answer. -/
abbrev RV {α : Type} (x : α) : Store → α → Prop := fun _ r => r = x

/-! ## The answer calculus -/

/-- **the pure side succeeds with `v`**. -/
def FOk {α : Type} (p : CheckM α) (v : α) : Prop := p = .ok v

theorem FOk.pure {α : Type} (a : α) : FOk (Pure.pure a : CheckM α) a := rfl

theorem FOk.bind {α β : Type} {x : CheckM α} {f : α → CheckM β} {a : α} {b : β}
    (hx : FOk x a) (hf : FOk (f a) b) : FOk (x >>= f) b := by
  unfold FOk at hx hf ⊢
  rw [hx]; exact hf

theorem FOk.seq {β : Type} {x : CheckM Unit} {y : CheckM β} {b : β}
    (hx : FOk x ()) (hy : FOk y b) : FOk (x >>= fun _ => y) b :=
  FOk.bind hx hy

theorem FOk.ite_pos {α : Type} {c : Prop} [Decidable c] {x y : CheckM α} {v : α}
    (hc : c) (h : FOk x v) : FOk (if c then x else y) v := by
  rw [ite_eq_left hc]; exact h

theorem FOk.unwrapOr {α : Type} {a : α} {e : ConLeche.CheckError} :
    FOk (ConLeche.unwrapOr (m := CheckM) (some a) e) a := FOk.pure a

theorem FOk.checkDeclKind {μ : CheckMode} {pins : List NatOpPinSet} {env env' : Env}
    {d : Declaration} (h : FOk (ConLeche.checkDeclKind (pureOps μ) pins env d) env') :
    ConLeche.checkDeclKind (pureOps μ) pins env d = .ok env' := h

section Core

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-! ## The core grade -/

/-- con-ron `CheckOK false env fe s`: the core's invariant at the view `fe` denoting `env`, an
extension of the declaration's prefix `P`. -/
structure CheckOK (P env : Env) (fe : EnvV) (s : σ) : Prop where
  state : StateOK s
  kok : KOK P env fe s
  ext : Kept.EnvExtT P env

/-- con-ron `CoreStep`: the invariant at the same view after the step, and the store only grew. -/
structure CoreStep (P env : Env) (fe : EnvV) (s s' : σ) : Prop where
  ok : CheckOK P env fe s'
  ext : (IndCtx.store s).Ext (IndCtx.store s')

theorem CoreStep.refl {P env : Env} {fe : EnvV} {s : σ} (h : CheckOK P env fe s) :
    CoreStep P env fe s s :=
  ⟨h, Store.Ext.refl _⟩

theorem CoreStep.trans {P env : Env} {fe : EnvV} {a b c : σ} (h₁ : CoreStep P env fe a b)
    (h₂ : CoreStep P env fe b c) : CoreStep P env fe a c :=
  ⟨h₂.ok, h₁.ext.trans h₂.ext⟩

/-- con-ron `PStep.toCore`: a pure step keeps the whole checking invariant. -/
theorem PStep.toCore {P env : Env} {fe : EnvV} {s s' : σ}
    (h : PStep s s') (hc : CheckOK P env fe s) : CoreStep P env fe s s' :=
  ⟨⟨h.ok, h.kok P env fe hc.kok, hc.ext⟩, h.ext⟩

variable (σ) in
/-- con-ron `CSpec`: **the CORE grade's statement**. -/
def CSpec (P env : Env) (fe : EnvV) {α : Type}
    (Pre : Store → Prop) (c : AM σ α) (R : Store → α → Prop) : Prop :=
  ∀ (s₀ s' : σ) (r : α), CheckOK P env fe s₀ → Pre (IndCtx.store s₀) →
    c s₀ = .ok (r, s') → CoreStep P env fe s₀ s' ∧ R (IndCtx.store s') r

variable (σ) in
/-- con-ron `CSpecF`: the core grade against a monad-generic con-leche function. -/
def CSpecF (P env : Env) (fe : EnvV) {α β : Type}
    (Pre : Store → Prop) (c : AM σ α) (R : Store → α → β → Prop) (p : CheckM β) : Prop :=
  CSpec σ P env fe Pre c (fun st r => ∃ v, R st r v ∧ FOk p v)

/-! ## The install frame -/

/-- con-ron `InstStep`: the state invariant, the store only grew, and the core's invariant holds at
SOME view of the given base over an extension of the prefix (what a later `ReadOK.flush` needs). -/
structure InstStep (s s' : σ) : Prop where
  state : StateOK s'
  ext : (IndCtx.store s).Ext (IndCtx.store s')

theorem InstStep.trans {a b c : σ} (h₁ : InstStep a b) (h₂ : InstStep b c) : InstStep a c :=
  ⟨h₂.state, h₁.ext.trans h₂.ext⟩

theorem CoreStep.toInst {P env : Env} {fe : EnvV} {s s' : σ}
    (h : CoreStep P env fe s s') : InstStep s s' :=
  ⟨h.ok.state, h.ext⟩

theorem PStep.toInst {s s' : σ} (h : PStep s s') : InstStep s s' :=
  ⟨h.ok, h.ext⟩

structure ReadOK (P env : Env) (fe : EnvV) (s : σ) : Prop where
  state : StateOK s
  ienv : EnvOKV (IndCtx.store s) fe env
  ext : Kept.EnvExtT P env
  kok : KOK P env fe s

theorem CheckOK.toR {P env : Env} {fe : EnvV} {s : σ} (h : CheckOK P env fe s) :
    ReadOK P env fe s :=
  ⟨h.state, (hI (σ := σ)).view h.kok, h.ext, h.kok⟩

theorem ReadOK.toCheck {P env : Env} {fe : EnvV} {s : σ} (h : ReadOK P env fe s) :
    CheckOK P env fe s :=
  ⟨h.state, h.kok, h.ext⟩

theorem ReadOK.flush {P env : Env} {fe : EnvV} {s s' : σ}
    (h : ReadOK P env fe s) (hrun : (flushCaches : AM σ Unit) s = .ok ((), s')) :
    CheckOK P env fe s' ∧ InstStep s s' ∧ s' = s := by
  have e : s' = s := by
    have := AM.pure_ok (σ := σ) (a := ()) hrun
    exact this.2
  subst e
  exact ⟨h.toCheck, ⟨h.state, Store.Ext.refl _⟩, rfl⟩

/-! ## The environment's own relation -/

/-- con-ron `EnvRel env fe st`: the view denotes `env` at the store, and `env` extends the prefix. -/
structure EnvRel (P env : Env) (fe : EnvV) (st : Store) : Prop where
  ienv : EnvOKV st fe env
  ext : Kept.EnvExtT P env

theorem EnvRel.ofCheck {P env : Env} {fe : EnvV} {s : σ} (h : CheckOK P env fe s) :
    EnvRel P env fe (IndCtx.store s) :=
  ⟨(hI (σ := σ)).view h.kok, h.ext⟩

/-- con-ron `InstRel`: an install function's answer relation. -/
structure InstRel (P : Env) (Pr : Env → Prop) (st : Store) (fe' : EnvV) : Prop where
  denote : ∃ env', EnvRel P env' fe' st ∧ Pr env'

/-- con-ron `IndOut`: what the inductive route leaves behind: the state's frame, the core's invariant
back at the boundary view `fe` over the prefix, and the pure side's run. -/
structure IndOut (P : Env) (fe : EnvV) (s s' : σ) (run : Prop) : Prop where
  state : StateOK s'
  ext : (IndCtx.store s).Ext (IndCtx.store s')
  kok : KOK P P fe s'
  run : run

end Core

end ConLecheX86.Link.Ind
