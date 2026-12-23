-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module

public import ConLecheX86.M3b.Ops
public import ConLecheX86.M3k.Spec

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model Std.WP
open scoped Lean.Order

/-! ## The run form of M3k's triple -/

def Runs {α : Type} (P env : Env) (fe : EnvV) (s₀ : RState) (c : RM α) (Q : Store → α → Prop) : Prop :=
  ∀ r s', c s₀ = .ok (r, s') → KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ Q s'.store r

def BodyRuns (P env : Env) (fe : EnvV) (body : Nat → H → RM H) (spec : Nat → Expr → CheckM Expr) :
    Prop :=
  ∀ s₀ d i e, KOKL P env fe s₀ → s₀.store.decodeE i = some e → Expr.WScoped d e →
    Runs P env fe s₀ (body d i) (SimE spec d e)

/-- The run form is M3k's triple form. -/
theorem bodySpec_of_runs {P env : Env} {fe : EnvV} {body : Nat → H → RM H}
    {op : Nat → Expr → CheckM Expr} (h : BodyRuns P env fe body op) : BodySpec P env fe body op :=
  fun s₀ d i e hs hd hw => triple_iff_run.mpr (h s₀ d i e hs hd hw)

/-! ## Run equations of `RM` -/

/-- Unfold `RM`'s monad operations (a simp call over the `StateT`/`Except` definitions). -/
syntax "rm_simp" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| rm_simp $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| simp [$ls,*, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, set, StateT.set,
      MonadStateOf.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet])

theorem RM.bind_ok {α β : Type} {x : RM α} {f : α → RM β} {s s' : RState} {r : β} :
    (x >>= f) s = .ok (r, s') ↔ ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (r, s') := by
  simp only [bind, StateT.bind]
  cases h : x s with
  | error e => simp [Except.bind]
  | ok p =>
    obtain ⟨a, s₁⟩ := p; simp only [Except.bind]
    exact ⟨fun h => ⟨a, s₁, rfl, h⟩, fun ⟨_, _, h1, h2⟩ => by cases h1; exact h2⟩

theorem RM.pure_ok {α : Type} {a r : α} {s s' : RState} :
    (pure a : RM α) s = .ok (r, s') ↔ r = a ∧ s' = s := by
  show Except.ok (a, s) = _ ↔ _
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

theorem RM.throw_ok {α : Type} {e : Stop} {r : α} {s s' : RState} :
    ¬ ((throw e : RM α) s = .ok (r, s')) := by
  intro h; cases h

theorem RM.failE_ok {α : Type} {e : CheckError} {r : α} {s s' : RState} :
    ¬ ((failE e : RM α) s = .ok (r, s')) := RM.throw_ok

/-- `liftW f` succeeds exactly when `f` does on the state's store, and sets the store. -/
theorem liftW_ok {α : Type} {f : Store → Option (α × Store)} {s s' : RState} {r : α} :
    liftW f s = .ok (r, s') ↔ ∃ st', f s.store = some (r, st') ∧ s' = { s with store := st' } := by
  unfold liftW
  cases hf : f s.store with
  | none => rm_simp [hf]
  | some p =>
    obtain ⟨a, st'⟩ := p; rm_simp [hf, eq_comm]
    exact ⟨fun ⟨h1, h2⟩ => ⟨st', ⟨h1, rfl⟩, h2⟩, fun ⟨_, ⟨h1, h3⟩, h2⟩ => ⟨h1, h3 ▸ h2⟩⟩

/-- `viewE h` reads the node and leaves the state. -/
theorem viewE_ok {h : H} {s s' : RState} {v : NodeE} :
    viewE h s = .ok (v, s') ↔ s.store.viewE? h = some v ∧ s' = s := by
  unfold viewE
  cases hv : s.store.viewE? h <;> rm_simp [hv, eq_comm]

/-- `lsLen h` reads the length and leaves the state. -/
theorem lsLen_ok {h : H} {s s' : RState} {n : Nat} :
    lsLen h s = .ok (n, s') ↔ s.store.lsLen? h = some n ∧ s' = s := by
  unfold lsLen
  cases hv : s.store.lsLen? h <;> rm_simp [hv, eq_comm]

/-- `levelOf h` decodes the level and leaves the state. -/
theorem levelOf_ok {h : H} {s s' : RState} {u : Level} :
    levelOf h s = .ok (u, s') ↔ s.store.decodeL h = some u ∧ s' = s := by
  unfold levelOf
  cases hv : s.store.decodeL h <;> rm_simp [hv, eq_comm]

theorem findC_ok {fe : EnvV} {n : H} {s s' : RState} {o : Option CInfoH} :
    findC fe n s = .ok (o, s') ↔ o = fe.findV s.store n ∧ s' = s := by
  unfold findC; rm_simp [eq_comm]

theorem findTableC_ok {fe : EnvV} {T : H} {s s' : RState} {o : Option ProjTableH} :
    findTableC fe T s = .ok (o, s') ↔ o = fe.findTableV s.store T ∧ s' = s := by
  unfold findTableC; rm_simp [eq_comm]

theorem findProjC_ok {fe : EnvV} {T : H} {i : Nat} {s s' : RState} {o : Option ProjEntryH} :
    findProjC fe T i s = .ok (o, s') ↔ o = fe.findProjV s.store T i ∧ s' = s := by
  unfold findProjC; rm_simp [eq_comm]

/-! ## `Runs`: combinators -/

variable {P env : Env} {fe : EnvV}

theorem Runs.pure' {α : Type} {s₀ : RState} {a : α} {Q : Store → α → Prop}
    (hs : KOKL P env fe s₀) (hq : Q s₀.store a) : Runs P env fe s₀ (pure a) Q := by
  intro r s' h
  obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp h
  exact ⟨hs, Store.Ext.refl _, hq⟩

theorem Runs.throw' {α : Type} {s₀ : RState} {e : Stop} {Q : Store → α → Prop} :
    Runs P env fe s₀ (throw e) Q := fun _ _ h => absurd h RM.throw_ok

theorem Runs.failE' {α : Type} {s₀ : RState} {e : CheckError} {Q : Store → α → Prop} :
    Runs P env fe s₀ (failE e) Q := fun _ _ h => absurd h RM.throw_ok

theorem Runs.mono {α : Type} {s₀ : RState} {c : RM α} {Q Q' : Store → α → Prop}
    (h : Runs P env fe s₀ c Q) (hq : ∀ st r, s₀.store.Ext st → Q st r → Q' st r) :
    Runs P env fe s₀ c Q' := by
  intro r s' hr
  obtain ⟨h1, h2, h3⟩ := h r s' hr
  exact ⟨h1, h2, hq _ _ h2 h3⟩

/-- `mono` with the final state's invariant at hand. -/
theorem Runs.monoK {α : Type} {s₀ : RState} {c : RM α} {Q Q' : Store → α → Prop}
    (h : Runs P env fe s₀ c Q)
    (hq : ∀ s' r, KOKL P env fe s' → s₀.store.Ext s'.store → Q s'.store r → Q' s'.store r) :
    Runs P env fe s₀ c Q' := by
  intro r s' hr
  obtain ⟨h1, h2, h3⟩ := h r s' hr
  exact ⟨h1, h2, hq _ _ h1 h2 h3⟩

/-- **Sequencing**: the second computation runs from every state the first one can end in. -/
theorem Runs.bind {α β : Type} {s₀ : RState} {c : RM α} {f : α → RM β} {Q : Store → α → Prop}
    {R : Store → β → Prop} (hc : Runs P env fe s₀ c Q)
    (hf : ∀ a s₁, c s₀ = .ok (a, s₁) → KOKL P env fe s₁ → s₀.store.Ext s₁.store → Q s₁.store a →
      Runs P env fe s₁ (f a) R) :
    Runs P env fe s₀ (c >>= f) R := by
  intro r s' h
  obtain ⟨a, s₁, h1, h2⟩ := RM.bind_ok.mp h
  obtain ⟨k1, x1, q1⟩ := hc a s₁ h1
  obtain ⟨k2, x2, q2⟩ := hf a s₁ h1 k1 x1 q1 r s' h2
  exact ⟨k2, x1.trans x2, q2⟩

/-- A computation that does not change the state: its result is read off its run equation. -/
theorem Runs.bind_read {α β : Type} {s₀ : RState} {c : RM α} {f : α → RM β} {R : Store → β → Prop}
    (hc : ∀ a s₁, c s₀ = .ok (a, s₁) → s₁ = s₀)
    (hf : ∀ a, c s₀ = .ok (a, s₀) → Runs P env fe s₀ (f a) R) :
    Runs P env fe s₀ (c >>= f) R := by
  intro r s' h
  obtain ⟨a, s₁, h1, h2⟩ := RM.bind_ok.mp h
  obtain rfl := hc a s₁ h1
  exact hf a h1 r s' h2

variable {eager : Bool} {k : KnotH}

theorem KnotSpec.infer_runs (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat} {i : H} {e : Expr}
    (hs : KOKL P env fe s₀) (hd : s₀.store.decodeE i = some e) (hw : Expr.WScoped d e) :
    Runs P env fe s₀ (k.infer d i) (SimE (ConLeche.inferTypeCore CheckMode.verified eager env) d e) :=
  triple_iff_run.mp (hk.infer s₀ d i e hs hd hw)

theorem KnotSpec.inferIO_runs (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat} {i : H}
    {e : Expr} (hs : KOKL P env fe s₀) (hd : s₀.store.decodeE i = some e) (hw : Expr.WScoped d e) :
    Runs P env fe s₀ (k.inferIO d i) (SimE (ConLeche.inferTypeIO CheckMode.verified eager env) d e) :=
  triple_iff_run.mp (hk.inferIO s₀ d i e hs hd hw)

theorem KnotSpec.whnf_runs (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat} {i : H} {e : Expr}
    (hs : KOKL P env fe s₀) (hd : s₀.store.decodeE i = some e) (hw : Expr.WScoped d e) :
    Runs P env fe s₀ (k.whnf d i) (SimE (ConLeche.whnf CheckMode.verified eager env) d e) :=
  triple_iff_run.mp (hk.whnf s₀ d i e hs hd hw)

theorem KnotSpec.defeq_runs (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat} {i j : H}
    {a b : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE i = some a)
    (hb : s₀.store.decodeE j = some b) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    Runs P env fe s₀ (k.defeq d i j) (fun _ x => SimV (ConLeche.isDefEqCore CheckMode.verified eager env) d a b x) :=
  triple_iff_run.mp (hk.defeq s₀ d i j a b hs ha hb hwa hwb)

theorem KnotSpec.defeqE_runs (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat} {i j : H}
    {a b : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE i = some a)
    (hb : s₀.store.decodeE j = some b) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    Runs P env fe s₀ (k.defeqE d i j) (fun _ x => SimV (ConLeche.isDefEqCore CheckMode.verified true env) d a b x) :=
  triple_iff_run.mp (hk.defeqE s₀ d i j a b hs ha hb hwa hwb)

end ConLecheX86.Link
