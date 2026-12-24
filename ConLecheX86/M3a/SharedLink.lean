-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M1.LinkLit
public import ConLecheX86.M3a.IotaLinkBase
public import ConLecheX86.M3a.IotaOpsLinkA
public import ConLecheX86.M3k.Grow
public import ConLecheX86.M3k.OpenLink
public import ConLecheX86.M3k.Levels
public import ConLecheX86.M3k.LevelsKeep
public import ConLecheX86.M3a.Inst1Link
public import ConLecheX86.M3a.InstRevLink
public import ConLecheX86.M1.LinkHC
public import ConLeche.Verify.Cached.OpsC
public import ConLeche.Verify.Deep

@[expose] public section

namespace ConLecheX86.Link.SharedL

open ConLeche ConLecheX86.Model ConLecheX86.Link Std.WP

variable {P env : Env} {fe : EnvV}

/-! ## Run equations of `RM` -/

theorem rm_bind_ok {α β : Type} {x : RM α} {f : α → RM β} {s s' : RState} {r : β} :
    (x >>= f) s = .ok (r, s') ↔ ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (r, s') := by
  simp only [bind, StateT.bind]
  cases h : x s with
  | error e => simp [Except.bind]
  | ok p =>
    obtain ⟨a, s₁⟩ := p; simp only [Except.bind]
    exact ⟨fun h => ⟨a, s₁, rfl, h⟩, fun ⟨_, _, h1, h2⟩ => by cases h1; exact h2⟩

theorem rm_pure_ok {α : Type} {a r : α} {s s' : RState} :
    (pure a : RM α) s = .ok (r, s') ↔ r = a ∧ s' = s := by
  show Except.ok (a, s) = _ ↔ _
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

theorem rm_throw_ok {α : Type} {e : Stop} {r : α} {s s' : RState} :
    ¬ ((throw e : RM α) s = .ok (r, s')) := by
  intro h; cases h

theorem readS_ok {α : Type} {f : Store → Option α} {s s' : RState} {a : α} :
    Red.readS f s = .ok (a, s') ↔ f s.store = some a ∧ s' = s := by
  unfold Red.readS
  cases hv : f s.store <;> m3k_simp [hv, eq_comm]

theorem runW_ok {α : Type} {f : Store → Option (α × Store)} {s s' : RState} {a : α} :
    Red.runW f s = .ok (a, s') ↔ ∃ st', f s.store = some (a, st') ∧ s' = { s with store := st' } := by
  unfold Red.runW
  cases hf : f s.store with
  | none => m3k_simp [hf]
  | some p =>
    obtain ⟨b, st'⟩ := p; m3k_simp [hf, eq_comm]
    exact ⟨fun ⟨h1, h2⟩ => ⟨st', ⟨h1, rfl⟩, h2⟩, fun ⟨_, ⟨h1, h3⟩, h2⟩ => ⟨h1, h3 ▸ h2⟩⟩

/-! ## `RunsA`: combinators -/

theorem runs_pure {α : Type} {s₀ : RState} {a : α} {Q : Store → α → Prop}
    (hs : KOKL P env fe s₀) (hq : Q s₀.store a) : RunsA P env fe s₀ (pure a) Q := by
  intro r s' h
  obtain ⟨rfl, rfl⟩ := rm_pure_ok.mp h
  exact ⟨hs, Store.Ext.refl _, hq⟩

theorem runs_throw {α : Type} {s₀ : RState} {e : Stop} {Q : Store → α → Prop} :
    RunsA P env fe s₀ (throw e) Q := fun _ _ h => absurd h rm_throw_ok

theorem runs_mono {α : Type} {s₀ : RState} {c : RM α} {Q Q' : Store → α → Prop}
    (h : RunsA P env fe s₀ c Q) (hq : ∀ st r, s₀.store.Ext st → Q st r → Q' st r) :
    RunsA P env fe s₀ c Q' := by
  intro r s' hr
  obtain ⟨h1, h2, h3⟩ := h r s' hr
  exact ⟨h1, h2, hq _ _ h2 h3⟩

/-- **Sequencing**: the second computation runs from every state the first one can end in. -/
theorem runs_bind {α β : Type} {s₀ : RState} {c : RM α} {f : α → RM β} {Q : Store → α → Prop}
    {R : Store → β → Prop} (hc : RunsA P env fe s₀ c Q)
    (hf : ∀ a s₁, KOKL P env fe s₁ → s₀.store.Ext s₁.store → Q s₁.store a →
      RunsA P env fe s₁ (f a) R) :
    RunsA P env fe s₀ (c >>= f) R := by
  intro r s' h
  obtain ⟨a, s₁, h1, h2⟩ := rm_bind_ok.mp h
  obtain ⟨k1, x1, q1⟩ := hc a s₁ h1
  obtain ⟨k2, x2, q2⟩ := hf a s₁ k1 x1 q1 r s' h2
  exact ⟨k2, x1.trans x2, q2⟩

/-- A store read followed by `g`: `g` runs from the same state, at the value read. -/
theorem runs_readS_bind {α β : Type} {s₀ : RState} {f : Store → Option α} {g : α → RM β}
    {R : Store → β → Prop} (h : ∀ a, f s₀.store = some a → RunsA P env fe s₀ (g a) R) :
    RunsA P env fe s₀ (Red.readS f >>= g) R := by
  intro r s' hr
  obtain ⟨a, s₁, h1, h2⟩ := rm_bind_ok.mp hr
  obtain ⟨h1, rfl⟩ := readS_ok.mp h1
  exact h a h1 r s' h2

/-- A store read alone. -/
theorem runs_readS {α : Type} {s₀ : RState} {f : Store → Option α} {Q : Store → α → Prop}
    (hs : KOKL P env fe s₀) (h : ∀ a, f s₀.store = some a → Q s₀.store a) :
    RunsA P env fe s₀ (Red.readS f) Q := by
  intro r s' hr
  obtain ⟨h1, rfl⟩ := readS_ok.mp hr
  exact ⟨hs, Store.Ext.refl _, h r h1⟩

/-- The node read followed by `g`. -/
theorem runs_view_bind {β : Type} {s₀ : RState} {w : Handle} {g : NodeE → RM β}
    {R : Store → β → Prop} (h : ∀ v, s₀.store.viewE? w = some v → RunsA P env fe s₀ (g v) R) :
    RunsA P env fe s₀ (Red.view w >>= g) R :=
  runs_readS_bind h

/-- The record lookup followed by `g`. -/
theorem runs_findC_bind {β : Type} {s₀ : RState} {n : Handle} {g : Option CInfoH → RM β}
    {R : Store → β → Prop} (h : RunsA P env fe s₀ (g (fe.findV s₀.store n)) R) :
    RunsA P env fe s₀ (Red.findC fe n >>= g) R := by
  intro r s' hr
  obtain ⟨a, s₁, h1, h2⟩ := rm_bind_ok.mp hr
  have he : Red.findC fe n s₀ = .ok (fe.findV s₀.store n, s₀) := rfl
  rw [he] at h1; cases h1
  exact h r s' h2

/-- The table lookup followed by `g`. -/
theorem runs_findTable_bind {β : Type} {s₀ : RState} {n : Handle} {g : Option ProjTableH → RM β}
    {R : Store → β → Prop} (h : RunsA P env fe s₀ (g (fe.findTableV s₀.store n)) R) :
    RunsA P env fe s₀ (Red.findTable fe n >>= g) R := by
  intro r s' hr
  obtain ⟨a, s₁, h1, h2⟩ := rm_bind_ok.mp hr
  have he : Red.findTable fe n s₀ = .ok (fe.findTableV s₀.store n, s₀) := rfl
  rw [he] at h1; cases h1
  exact h r s' h2

/-- A store function that grows the store: the invariant is kept. -/
theorem runs_runW {α : Type} {s₀ : RState} {f : Store → Option (α × Store)} {Q : Store → α → Prop}
    (hs : KOKL P env fe s₀)
    (hf : ∀ a st', f s₀.store = some (a, st') → st'.WF ∧ Kept.Grows s₀.store st' ∧ Q st' a) :
    RunsA P env fe s₀ (Red.runW f) Q := by
  intro r s' hr
  obtain ⟨st', h1, rfl⟩ := runW_ok.mp hr
  obtain ⟨hwf, hg, hq⟩ := hf r st' h1
  exact ⟨hs.grow hwf hg, hg.ext, hq⟩

variable {eager : Bool} {k : KnotH}

theorem knot_inferIO (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat} {i : Handle}
    {e : Expr} (hs : KOKL P env fe s₀) (hd : s₀.store.decodeE i = some e) (hw : Expr.WScoped d e) :
    RunsA P env fe s₀ (k.inferIO d i) (SimE (inferTypeIO .verified eager env) d e) :=
  triple_iff_run.mp (hk.inferIO s₀ d i e hs hd hw)

theorem knot_whnf (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat} {i : Handle} {e : Expr}
    (hs : KOKL P env fe s₀) (hd : s₀.store.decodeE i = some e) (hw : Expr.WScoped d e) :
    RunsA P env fe s₀ (k.whnf d i) (SimE (whnf .verified eager env) d e) :=
  triple_iff_run.mp (hk.whnf s₀ d i e hs hd hw)

theorem knot_defeq (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat} {i j : Handle}
    {a b : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE i = some a)
    (hb : s₀.store.decodeE j = some b) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    RunsA P env fe s₀ (k.defeq d i j)
      (fun _ x => SimV (isDefEqCore .verified eager env) d a b x) :=
  triple_iff_run.mp (hk.defeq s₀ d i j a b hs ha hb hwa hwb)

/-- `zeroL`: the handle of the level `zero`. -/
theorem zeroL_runs {s₀ : RState} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ Red.zeroL (fun st h => st.decodeL h = some .zero) := by
  refine runs_runW hs fun a st' hi => ?_
  obtain ⟨hwf', -, hd⟩ := mkLZero_spec hs.wf hi
  exact ⟨hwf', Kept.intern_grows hs.wf (v := .l .zero) trivial hi, hd⟩

/-- `inst1 b v`: the handle of `B.instantiate1 V`. -/
theorem inst1_runs {s₀ : RState} {b v : Handle} {B V : Expr} (hs : KOKL P env fe s₀)
    (hb : s₀.store.decodeE b = some B) (hv : s₀.store.decodeE v = some V) :
    RunsA P env fe s₀ (Red.inst1 b v) (fun st h => st.decodeE h = some (B.instantiate1 V)) :=
  runs_runW hs fun _ _ hi => inst1W_spec hs.wf hb hv hi

/-- **A binder's body opened at the depth `d`**: the instance of the body is con-leche's, and what is known of the answer inside is known outside. `keep`: the
terms that were well scoped at `d` are what they were. -/
theorem open_runs {α : Type} (henv : EnvWF env) {s₀ : RState} {d : Nat} {b dom : Handle} {B DOM : Expr} {f : Handle → RM α} {Q Q' : Store → α → Prop}
    (hs : KOKL P env fe s₀) (hb : s₀.store.decodeE b = some B) (hdom : s₀.store.decodeE dom = some DOM) (hwD : Expr.WScoped d DOM) (hwB : Expr.WScoped d B)
    (hf : ∀ b' s₁, KOKL P env fe s₁ → (∀ g E, s₀.store.decodeE g = some E → Expr.WScoped d E → s₁.store.decodeE g = some E) →
      s₁.store.decodeE b' = some (B.instantiate1 (.fvar d DOM)) → RunsA P env fe s₁ (f b') Q')
    (hq : ∀ (st : Store) r, (s₀.store.withCtx st.ctx).Ext st → Q' st r →
      (∀ g E, st.decodeE g = some E → Expr.WScoped d E → (st.withCtx s₀.store.ctx).decodeE g = some E) → Q (st.withCtx s₀.store.ctx) r) :
    RunsA P env fe s₀ (withOpen d dom fun fv => do let b' ← Red.inst1 b fv; f b') Q :=
  withOpen_runs henv hs hdom hwD (fun v s₁ hO => runs_bind (inst1_runs hO.ok (hO.keep hs.wf hb hwB) hO.var) fun b' s₂ hs₂ hx₂ hb' =>
    hf b' s₂ hs₂ (fun g E hg hw => decodeE_ext hx₂ (hO.keep hs.wf hg hw)) hb') hq

/-- The same for an answer that does not see what is open. -/
theorem open_runsC {α : Type} (henv : EnvWF env) {s₀ : RState} {d : Nat} {b dom : Handle} {B DOM : Expr} {f : Handle → RM α} {Q : Store → α → Prop}
    (hs : KOKL P env fe s₀) (hb : s₀.store.decodeE b = some B) (hdom : s₀.store.decodeE dom = some DOM) (hw : Expr.WScoped d (.forallE DOM B))
    (hQ : ∀ st G r, Q st r → Q (st.withCtx G) r)
    (hf : ∀ b' s₁, KOKL P env fe s₁ → s₁.store.decodeE b' = some (B.instantiate1 (.fvar d DOM)) → RunsA P env fe s₁ (f b') Q) :
    RunsA P env fe s₀ (withOpen d dom fun fv => do let b' ← Red.inst1 b fv; f b') Q := by
  rw [Expr.WScoped] at hw
  exact open_runs henv hs hb hdom hw.1 hw.2 (fun b' s₁ h1 _ h2 => hf b' s₁ h1 h2) fun _ _ _ h _ => hQ _ _ _ h

/-- The same for an answer that does not name the store. -/
theorem open_runs' {α : Type} (henv : EnvWF env) {s₀ : RState} {d : Nat} {b dom : Handle} {B DOM : Expr} {f : Handle → RM α} {Q : α → Prop}
    (hs : KOKL P env fe s₀) (hb : s₀.store.decodeE b = some B) (hdom : s₀.store.decodeE dom = some DOM) (hw : Expr.WScoped d (.forallE DOM B))
    (hf : ∀ b' s₁, KOKL P env fe s₁ → s₁.store.decodeE b' = some (B.instantiate1 (.fvar d DOM)) → RunsA P env fe s₁ (f b') (fun _ r => Q r)) :
    RunsA P env fe s₀ (withOpen d dom fun fv => do let b' ← Red.inst1 b fv; f b') (fun _ r => Q r) := by
  rw [Expr.WScoped] at hw
  exact open_runs henv hs hb hdom hw.1 hw.2 (fun b' s₁ h1 _ h2 => hf b' s₁ h1 h2) fun _ _ _ h _ => h

/-- The level comparison through the memo. -/
theorem isEquivLH_runs {s₀ : RState} {u v : Handle} {lu lv : Level} (hs : KOKL P env fe s₀)
    (hu : s₀.store.decodeL u = some lu) (hv : s₀.store.decodeL v = some lv) :
    RunsA P env fe s₀ (isEquivLH u v) (fun _ r => r = some (Level.isEquiv lu lv)) := by
  intro r s' hr
  exact isEquivLH_spec_extL hs hu hv hr

/-- `fueled` passes a verdict on (a `none` declines, so it has no successful run). -/
theorem fueled_runs {s₀ : RState} {o : Option Bool} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.fueled o)
      (fun _ x => o = some x) := by
  cases o with
  | none => exact runs_throw
  | some b => exact runs_pure hs rfl

/-! ## Decodes read off a node -/

/-- A sort node decodes to a sort. -/
theorem decodeE_sort_of_view {st : Store} (hwf : st.WF) {h u : Handle} {E : Expr}
    (hv : st.viewE? h = some (.sort u)) (hd : st.decodeE h = some E) :
    ∃ U, E = .sort U ∧ st.decodeL u = some U := by
  rw [decodeE_of_view hwf hv] at hd
  obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.mp hd
  exact ⟨U, rfl, hU⟩

/-- A ∀ node decodes to a ∀. -/
theorem decodeE_forallE_of_view {st : Store} (hwf : st.WF) {h t b : Handle} {E : Expr}
    (hv : st.viewE? h = some (.forallE t b)) (hd : st.decodeE h = some E) :
    ∃ T B, E = .forallE T B ∧ st.decodeE t = some T ∧ st.decodeE b = some B := by
  rw [decodeE_of_view hwf hv] at hd
  obtain ⟨T, B, hT, hB, rfl⟩ := opt2_eq_some.mp hd
  exact ⟨T, B, rfl, hT, hB⟩

/-- A constant node decodes to a constant. -/
theorem decodeE_const_of_view {st : Store} (hwf : st.WF) {h n us : Handle} {E : Expr}
    (hv : st.viewE? h = some (.const n us)) (hd : st.decodeE h = some E) :
    ∃ N US, E = .const N US ∧ st.decodeN n = some N ∧ st.decodeLs us = some US := by
  rw [decodeE_of_view hwf hv] at hd
  obtain ⟨N, US, hN, hUS, rfl⟩ := opt2_eq_some.mp hd
  exact ⟨N, US, rfl, hN, hUS⟩

/-- A node that is no sort decodes to no sort. -/
theorem not_sort_of_view {st : Store} {h : Handle} {v : NodeE} {E : Expr}
    (hv : st.viewE? h = some v) (hns : ∀ u, v ≠ .sort u) (hd : st.decodeE h = some E) :
    ∀ U, E ≠ .sort U := by
  rintro U rfl
  obtain ⟨uh, hv', -, -⟩ := decodeE_sort_inv hd
  rw [hv] at hv'; cases hv'; exact hns _ rfl

/-- A node that is no ∀ decodes to no ∀. -/
theorem not_forallE_of_view {st : Store} {h : Handle} {v : NodeE} {E : Expr}
    (hv : st.viewE? h = some v) (hnf : ∀ t b, v ≠ .forallE t b) (hd : st.decodeE h = some E) :
    ∀ T B, E ≠ .forallE T B := by
  rintro T B rfl
  obtain ⟨t, b, hv', -, -, -, -⟩ := decodeE_forallE_inv hd
  rw [hv] at hv'; cases hv'; exact hnf _ _ rfl

/-- A node that is no constant decodes to no constant. -/
theorem not_const_of_view {st : Store} {h : Handle} {v : NodeE} {E : Expr}
    (hv : st.viewE? h = some v) (hnc : ∀ n us, v ≠ .const n us) (hd : st.decodeE h = some E) :
    ∀ N US, E ≠ .const N US := by
  rintro N US rfl
  obtain ⟨n, us, hv', -, -, -, -⟩ := decodeE_const_inv hd
  rw [hv] at hv'; cases hv'; exact hnc _ _ rfl

/-! ## Scope -/

/-- The domain of a well-scoped ∀ is well scoped. -/
theorem wsc_dom {d : Nat} {T B : Expr} (h : Expr.WScoped d (.forallE T B)) : Expr.WScoped d T := by
  rw [Expr.WScoped] at h; exact h.1

/-- The body of a well-scoped ∀, opened at the fresh variable `d`, is well scoped at `d + 1`. -/
theorem wsc_open {d : Nat} {T B : Expr} (h : Expr.WScoped d (.forallE T B)) :
    Expr.WScoped (d + 1) (B.instantiate1 (.fvar d T)) := by
  rw [Expr.WScoped] at h
  exact Expr.WScoped.instantiate1 h.1 0 h.2

/-! ## Lists of handles -/

theorem decL_nil_left {st : Store} {es : List Expr} (h : DecL st [] es) : es = [] := by
  unfold DecL at h
  cases es with
  | nil => rfl
  | cons _ _ => simp at h

theorem decL_cons_left {st : Store} {a : Handle} {as : List Handle} {es : List Expr}
    (h : DecL st (a :: as) es) :
    ∃ E Es, es = E :: Es ∧ st.decodeE a = some E ∧ DecL st as Es := by
  unfold DecL at h
  cases es with
  | nil => simp at h
  | cons E Es =>
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨E, Es, rfl, h.1, h.2⟩

theorem decL_ext {st st' : Store} (hx : st.Ext st') :
    ∀ {hs : List Handle} {es : List Expr}, DecL st hs es → DecL st' hs es
  | [], es, h => by rw [decL_nil_left h]; rfl
  | a :: as, es, h => by
    obtain ⟨E, Es, rfl, ha, has⟩ := decL_cons_left h
    have ih := decL_ext hx has
    unfold DecL at ih ⊢
    simp only [List.map_cons, decodeE_ext hx ha, ih]

/-! ## The stored result sort (`piResultS`) -/

/-- `Expr.piResult` of a term that is no ∀ is the term. -/
theorem piResult_of_not_forallE {E : Expr} (h : ∀ T B, E ≠ .forallE T B) : E.piResult = E := by
  cases E with
  | forallE T B => exact absurd rfl (h T B)
  | _ => rfl

/-- `piResultS` answers the handle of `Expr.piResult` of the decode. -/
theorem piResultS_decode {st : Store} (hwf : st.WF) :
    ∀ {h r : Handle} {E : Expr}, st.decodeE h = some E → Red.piResultS st h = some r →
      st.decodeE r = some E.piResult := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro r E hd hr
    rw [Red.piResultS] at hr
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hv] at hr
      cases v with
      | forallE t b =>
        simp only at hr
        split at hr
        · rename_i hb
          obtain ⟨T, B, rfl, -, hB⟩ := decodeE_forallE_of_view hwf hv hd
          rw [Expr.piResult]; exact ih b hb hB hr
        · cases hr
      | _ =>
        simp only [Option.some.injEq] at hr
        subst hr
        rw [hd, piResult_of_not_forallE (not_forallE_of_view hv (by intro t b h; cases h) hd)]

/-! ## More run lemmas -/

/-- The state read followed by `g`. -/
theorem runs_get_bind {β : Type} {s₀ : RState} {g : RState → RM β} {R : Store → β → Prop}
    (h : RunsA P env fe s₀ (g s₀) R) : RunsA P env fe s₀ (get >>= g) R := by
  intro r s' hr
  obtain ⟨a, s₁, h1, h2⟩ := rm_bind_ok.mp hr
  have he : (get : RM RState) s₀ = .ok (s₀, s₀) := rfl
  rw [he] at h1; cases h1
  exact h r s' h2

/-- A generic expression intern: the invariant is kept. -/
theorem mkE_runs {s₀ : RState} {v : NodeE} {Q : Store → Handle → Prop} (hs : KOKL P env fe s₀)
    (hk : s₀.store.KidsOK (.e v))
    (hq : ∀ h st', s₀.store.internE v = some (h, st') → st'.WF → Q st' h) :
    RunsA P env fe s₀ (Red.mkE v) Q :=
  runs_runW hs fun a st' hi =>
    have w := (intern_spec hs.wf hk hi).1
    ⟨w, Kept.intern_grows hs.wf hk hi, hq a st' hi w⟩

/-- A generic level intern. -/
theorem runL_runs {s₀ : RState} {v : NodeL} {Q : Store → Handle → Prop} (hs : KOKL P env fe s₀)
    (hk : s₀.store.KidsOK (.l v))
    (hq : ∀ h st', s₀.store.internL v = some (h, st') → st'.WF → Q st' h) :
    RunsA P env fe s₀ (Red.runW (·.internL v)) Q :=
  runs_runW hs fun a st' hi =>
    have w := (intern_spec hs.wf hk hi).1
    ⟨w, Kept.intern_grows hs.wf hk hi, hq a st' hi w⟩

/-! ## Interning a con-leche value (`Red.internName`, `internLevel`, `internLevels`, `internExpr`) -/

theorem internName_spec {st st' : Store} {n : Name} {h : Handle} (hwf : st.WF)
    (he : Red.internName st n = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeN h = some n := by
  induction n generalizing st st' h with
  | anonymous =>
    obtain ⟨w, -, d⟩ := mkNAnon_spec hwf he
    exact ⟨w, Kept.intern_grows hwf (v := .n .anonymous) trivial he, d⟩
  | str p x ih =>
    rw [Red.internName] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨hp, st1⟩, h1, ⟨hx, st2⟩, h2, h3⟩ := he
    obtain ⟨w1, g1, d1⟩ := ih hwf h1
    obtain ⟨w2, x2, d2⟩ := internS_spec w1 h2
    have g2 := Kept.intern_grows w1 (v := .s x) trivial h2
    have d1' := decodeN_ext x2 d1
    have hk3 : st2.KidsOK (.n (.str hp hx)) := by
      simp only [Store.KidsOK, d1', d2, Option.isSome_some, and_self]
    obtain ⟨w3, -, d3⟩ := mkNStr_spec w2 d1' d2 h3
    exact ⟨w3, (g1.trans g2).trans (Kept.intern_grows w2 hk3 h3), d3⟩
  | num p k ih =>
    rw [Red.internName] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨hp, st1⟩, h1, h2⟩ := he
    obtain ⟨w1, g1, d1⟩ := ih hwf h1
    have hk2 : st1.KidsOK (.n (.num hp k)) := by simp only [Store.KidsOK, d1, Option.isSome_some]
    obtain ⟨w2, -, d2⟩ := mkNNum_spec w1 d1 h2
    exact ⟨w2, g1.trans (Kept.intern_grows w1 hk2 h2), d2⟩

theorem nameH_runs {s₀ : RState} {n : Name} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.nameH n) (fun st h => st.decodeN h = some n) :=
  runs_runW hs fun _ _ hi => internName_spec hs.wf hi

theorem internLevel_runs : ∀ (u : Level) {s₀ : RState}, KOKL P env fe s₀ →
    RunsA P env fe s₀ (Red.internLevel u) (fun st h => st.decodeL h = some u)
  | .zero, s₀, hs => by
    rw [Red.internLevel]
    exact runL_runs hs trivial fun _ _ hi w => (mkLZero_spec hs.wf hi).2.2
  | .succ u, s₀, hs => by
    rw [Red.internLevel]
    refine runs_bind (internLevel_runs u hs) fun hu s₁ hs₁ _ hdu => ?_
    exact runL_runs hs₁ (by simp only [Store.KidsOK, hdu, Option.isSome_some])
      fun _ _ hi _ => (mkLSucc_spec hs₁.wf hdu hi).2.2
  | .max u v, s₀, hs => by
    rw [Red.internLevel]
    refine runs_bind (internLevel_runs u hs) fun hu s₁ hs₁ _ hdu => ?_
    refine runs_bind (internLevel_runs v hs₁) fun hv s₂ hs₂ hx₂ hdv => ?_
    have hdu' := decodeL_ext hx₂ hdu
    exact runL_runs hs₂ (by simp only [Store.KidsOK, hdu', hdv, Option.isSome_some, and_self])
      fun _ _ hi _ => (mkLMax_spec hs₂.wf hdu' hdv hi).2.2
  | .imax u v, s₀, hs => by
    rw [Red.internLevel]
    refine runs_bind (internLevel_runs u hs) fun hu s₁ hs₁ _ hdu => ?_
    refine runs_bind (internLevel_runs v hs₁) fun hv s₂ hs₂ hx₂ hdv => ?_
    have hdu' := decodeL_ext hx₂ hdu
    exact runL_runs hs₂ (by simp only [Store.KidsOK, hdu', hdv, Option.isSome_some, and_self])
      fun _ _ hi _ => (mkLIMax_spec hs₂.wf hdu' hdv hi).2.2
  | .param n, s₀, hs => by
    rw [Red.internLevel]
    refine runs_bind (nameH_runs hs) fun hn s₁ hs₁ _ hdn => ?_
    exact runL_runs hs₁ (by simp only [Store.KidsOK, hdn, Option.isSome_some])
      fun _ _ hi _ => (mkLParam_spec hs₁.wf hdn hi).2.2

theorem internLevels_runs : ∀ (us : List Level) {s₀ : RState}, KOKL P env fe s₀ →
    RunsA P env fe s₀ (Red.internLevels us) (fun st hs => st.decodeLList hs = some us)
  | [], s₀, hs => by
    rw [Red.internLevels]
    exact runs_pure hs rfl
  | u :: us, s₀, hs => by
    rw [Red.internLevels]
    refine runs_bind (internLevel_runs u hs) fun hu s₁ hs₁ _ hdu => ?_
    refine runs_bind (internLevels_runs us hs₁) fun hus s₂ hs₂ hx₂ hdus => ?_
    refine runs_pure hs₂ ?_
    simp only [Store.decodeLList, decodeL_ext hx₂ hdu, hdus, opt2]

theorem mkLs_runs {s₀ : RState} {hs : List Handle} {us : List Level} (hk : KOKL P env fe s₀)
    (hd : s₀.store.decodeLList hs = some us) :
    RunsA P env fe s₀ (Red.mkLs hs) (fun st h => st.decodeLs h = some us) := by
  have hkid : s₀.store.KidsOK (.ls hs) := by
    have h0 := decodeLList_isSome s₀.store hs
    rw [hd] at h0
    exact List.all_eq_true.mp h0.symm
  refine runs_runW hk fun a st' hi => ?_
  obtain ⟨w, -, d⟩ := internLs_spec hk.wf hd hi
  exact ⟨w, Kept.intern_grows hk.wf hkid hi, d⟩

/-- **`internExpr` puts the term into the store**: the answer decodes to the term. -/
theorem internExpr_runs : ∀ (E : Expr) {s₀ : RState}, KOKL P env fe s₀ →
    RunsA P env fe s₀ (Red.internExpr E) (fun st h => st.decodeE h = some E)
  | .bvar i, s₀, hs => by
    rw [Red.internExpr]
    exact mkE_runs hs trivial fun _ _ hi _ => (mkBVar_spec hs.wf hi).2.2
  | .fvar i ty, s₀, hs => by
    rw [Red.internExpr]
    exact runs_throw
  | .sort u, s₀, hs => by
    rw [Red.internExpr]
    refine runs_bind (internLevel_runs u hs) fun hu s₁ hs₁ _ hdu => ?_
    exact mkE_runs hs₁ (by simp only [Store.KidsOK, hdu, Option.isSome_some])
      fun _ _ hi _ => (mkSort_spec hs₁.wf hdu hi).2.2
  | .const n us, s₀, hs => by
    rw [Red.internExpr]
    refine runs_bind (nameH_runs hs) fun hn s₁ hs₁ _ hdn => ?_
    refine runs_bind (internLevels_runs us hs₁) fun hus s₂ hs₂ hx₂ hdus => ?_
    refine runs_bind (mkLs_runs hs₂ hdus) fun hl s₃ hs₃ hx₃ hdl => ?_
    have hdn' := decodeN_ext hx₃ (decodeN_ext hx₂ hdn)
    exact mkE_runs hs₃ (by simp only [Store.KidsOK, hdn', hdl, Option.isSome_some, and_self])
      fun _ _ hi _ => (mkConst_spec hs₃.wf hdn' hdl hi).2.2
  | .app f a, s₀, hs => by
    rw [Red.internExpr]
    refine runs_bind (internExpr_runs f hs) fun hf s₁ hs₁ _ hdf => ?_
    refine runs_bind (internExpr_runs a hs₁) fun ha s₂ hs₂ hx₂ hda => ?_
    have hdf' := decodeE_ext hx₂ hdf
    exact mkE_runs hs₂ (by simp only [Store.KidsOK, hdf', hda, Option.isSome_some, and_self])
      fun _ _ hi _ => (mkApp_spec hs₂.wf hdf' hda hi).2.2
  | .lam ty b, s₀, hs => by
    rw [Red.internExpr]
    refine runs_bind (internExpr_runs ty hs) fun ht s₁ hs₁ _ hdt => ?_
    refine runs_bind (internExpr_runs b hs₁) fun hb s₂ hs₂ hx₂ hdb => ?_
    have hdt' := decodeE_ext hx₂ hdt
    exact mkE_runs hs₂ (by simp only [Store.KidsOK, hdt', hdb, Option.isSome_some, and_self])
      fun _ _ hi _ => (mkLam_spec hs₂.wf hdt' hdb hi).2.2
  | .forallE ty b, s₀, hs => by
    rw [Red.internExpr]
    refine runs_bind (internExpr_runs ty hs) fun ht s₁ hs₁ _ hdt => ?_
    refine runs_bind (internExpr_runs b hs₁) fun hb s₂ hs₂ hx₂ hdb => ?_
    have hdt' := decodeE_ext hx₂ hdt
    exact mkE_runs hs₂ (by simp only [Store.KidsOK, hdt', hdb, Option.isSome_some, and_self])
      fun _ _ hi _ => (mkForallE_spec hs₂.wf hdt' hdb hi).2.2
  | .letE ty v b, s₀, hs => by
    rw [Red.internExpr]
    refine runs_bind (internExpr_runs ty hs) fun ht s₁ hs₁ _ hdt => ?_
    refine runs_bind (internExpr_runs v hs₁) fun hv s₂ hs₂ hx₂ hdv => ?_
    refine runs_bind (internExpr_runs b hs₂) fun hb s₃ hs₃ hx₃ hdb => ?_
    have hdt' := decodeE_ext hx₃ (decodeE_ext hx₂ hdt)
    have hdv' := decodeE_ext hx₃ hdv
    exact mkE_runs hs₃
      (by simp only [Store.KidsOK, hdt', hdv', hdb, Option.isSome_some, and_self])
      fun _ _ hi _ => (mkLetE_spec hs₃.wf hdt' hdv' hdb hi).2.2
  | .lit (.natVal v), s₀, hs => by
    rw [Red.internExpr]
    exact mkE_runs hs trivial fun _ _ hi _ => (mkNatLit_spec hs.wf hi).2.2
  | .lit (.strVal x), s₀, hs => by
    rw [Red.internExpr]
    refine runs_bind (Q := fun st h => st.decodeS h = some x)
      (runs_runW hs fun _ _ hi => ⟨(internS_spec hs.wf hi).1,
        Kept.intern_grows hs.wf (v := .s x) trivial hi, (internS_spec hs.wf hi).2.2⟩) ?_
    intro hx s₁ hs₁ _ hdx
    exact mkE_runs hs₁ (kidsOK_strLit hs₁.wf hdx)
      fun _ _ hi _ => (mkStrLit_spec hs₁.wf hdx hi).2.2
  | .lit (.byteArrayVal b), s₀, hs => by
    rw [Red.internExpr]
    refine runs_bind (Q := fun st h => st.decodeB h = some b)
      (runs_runW hs fun _ _ hi => ⟨(internB_spec hs.wf hi).1,
        Kept.intern_grows hs.wf (v := bytesNode b) (kidsOK_bytes _ b) hi, (internB_spec hs.wf hi).2.2⟩) ?_
    intro hx s₁ hs₁ _ hdx
    exact mkE_runs hs₁ (kidsOK_byteLit hdx)
      fun _ _ hi _ => (mkByteLit_spec hs₁.wf hdx hi).2.2
  | .proj sn i e, s₀, hs => by
    rw [Red.internExpr]
    refine runs_bind (nameH_runs hs) fun hn s₁ hs₁ _ hdn => ?_
    refine runs_bind (internExpr_runs e hs₁) fun he s₂ hs₂ hx₂ hde => ?_
    have hdn' := decodeN_ext hx₂ hdn
    exact mkE_runs hs₂ (by simp only [Store.KidsOK, hdn', hde, Option.isSome_some, and_self])
      fun _ _ hi _ => (mkProj_spec hs₂.wf hdn' hde hi).2.2

theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l'.length = l.length
  | [], l', h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha, bind] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl, bind] at h
      | some bs =>
        simp only [ha, hl, bind, Option.bind_some, pure, Option.some.injEq] at h
        subst h
        simp [mapM_length hl]

theorem mapM_some_of_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ {x : α}, x ∈ l → ∃ y, f x = some y
  | [], _, _, _, hx => by simp at hx
  | a :: l, l', h, x, hx => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha, bind] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl, bind] at h
      | some bs =>
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨b, ha⟩
        · exact mapM_some_of_mem hl hx'

theorem mapM_append_some {α β : Type} {f : α → Option β} {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : l₁.mapM f = some m₁) (h₂ : l₂.mapM f = some m₂) : (l₁ ++ l₂).mapM f = some (m₁ ++ m₂) := by
  rw [List.mapM_append, h₁, h₂]; rfl

theorem mapM_reverse_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l.reverse.mapM f = some l'.reverse
  | [], l', h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha, bind] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl, bind] at h
      | some bs =>
        simp only [ha, hl, bind, Option.bind_some, pure, Option.some.injEq] at h
        subst h
        rw [List.reverse_cons, List.reverse_cons]
        refine mapM_append_some (mapM_reverse_some hl) ?_
        rw [List.mapM_cons, List.mapM_nil, ha]; rfl

/-- A successful `mapM` survives a map that answers at least where the first one did. -/
theorem mapM_mono {α β : Type} {f g : α → Option β} (hfg : ∀ a b, f a = some b → g a = some b) :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l.mapM g = some l'
  | [], l', h => h
  | a :: l, l', h => by
    rw [List.mapM_cons] at h ⊢
    cases ha : f a with
    | none => simp [ha, bind] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl, bind] at h
      | some bs =>
        simp only [ha, hl, bind, Option.bind_some, pure, Option.some.injEq] at h
        subst h
        rw [hfg a b ha, mapM_mono hfg hl]; rfl

/-- `find?` through a successful `mapM` whose map keeps the predicate. -/
theorem find?_mapM {α β : Type} {f : α → Option β} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, f a = some b → p a = q b) :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ {a : α}, l.find? p = some a →
      ∃ b, l'.find? q = some b ∧ f a = some b
  | [], _, _, _, hf => by simp at hf
  | x :: l, l', h, a, hf => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx, bind] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hx, hl, bind] at h
      | some bs =>
        simp only [hx, hl, bind, Option.bind_some, pure, Option.some.injEq] at h
        subst h
        have hq := hpq x b hx
        rw [List.find?_cons] at hf
        rw [List.find?_cons]
        cases hpx : p x with
        | true =>
          rw [hpx] at hf
          simp only [Option.some.injEq] at hf
          subst hf
          rw [← hq, hpx]
          exact ⟨b, rfl, hx⟩
        | false =>
          rw [hpx] at hf
          rw [← hq, hpx]
          exact find?_mapM hpq hl hf

theorem decNs_ext {st st' : Store} (hx : st.Ext st') {hs : List Handle} {Ns : List Name}
    (h : st.decNs hs = some Ns) : st'.decNs hs = some Ns :=
  mapM_mono (fun _ _ hb => decodeN_ext hx hb) h

theorem decNs_length {st : Store} {hs : List Handle} {Ns : List Name} (h : st.decNs hs = some Ns) :
    Ns.length = hs.length :=
  mapM_length h

theorem decCV_inv {st : Store} {cv : CValH} {CV : ConstantVal} (h : st.decCV cv = some CV) :
    st.decodeN cv.name = some CV.name ∧ st.decNs cv.lps = some CV.levelParams ∧
      st.decodeE cv.type = some CV.type := by
  unfold Store.decCV at h
  cases h1 : st.decodeN cv.name <;> cases h2 : st.decNs cv.lps <;> cases h3 : st.decodeE cv.type <;>
    simp [h1, h2, h3, bind, pure] at h
  subst h
  exact ⟨rfl, rfl, rfl⟩

theorem decCaps_inv {st : Store} {c : IndCapsH} {C : IndCaps} (h : st.decCaps c = some C) :
    c.nparams = C.nparams ∧ c.nIdx = C.nIdx := by
  unfold Store.decCaps at h
  cases h1 : st.decNs c.all <;> cases h2 : st.decNs c.ctors <;> simp [h1, h2, bind, pure] at h
  subst h
  exact ⟨rfl, rfl⟩

theorem decCI_cv {st : Store} {c : CInfoH} {C : ConstantInfo} (h : st.decCI c = some C) :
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

theorem decCI_indInfo {st : Store} {cv : CValH} {caps : IndCapsH} {C : ConstantInfo}
    (h : st.decCI (.indInfo cv caps) = some C) :
    ∃ CV CAPS, C = .indInfo CV CAPS ∧ st.decCV cv = some CV ∧ st.decCaps caps = some CAPS := by
  unfold Store.decCI at h
  cases h1 : st.decCV cv <;> cases h2 : st.decCaps caps <;> simp [h1, h2, bind, pure] at h
  subst h
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- A projection table's decode. -/
theorem decPT_inv {st : Store} {t : ProjTableH} {TT : ProjTable} (h : st.decPT t = some TT) :
    st.decodeN t.structName = some TT.structName ∧ st.decNs t.levelParams = some TT.levelParams ∧
      t.numParams = TT.numParams ∧ st.decodeN t.ctor = some TT.ctor ∧ t.numFields = TT.numFields ∧
      t.bodies.toList.mapM st.decodeE = some TT.bodies.toList := by
  unfold Store.decPT at h
  cases h1 : st.decodeN t.structName <;> cases h2 : st.decNs t.levelParams <;>
    cases h3 : st.decodeN t.ctor <;> cases h4 : t.bodies.toList.mapM st.decodeE <;>
    simp [h1, h2, h3, h4, bind, pure] at h
  subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl, by simp⟩

/-! ## The view's environment -/

/-- What `EnvOKV.decode` says, in parts. -/
theorem envOKV_decode_parts {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) :
    ∃ cs ts os, V.base.consts.toList.mapM st.decCI = some cs ∧
      V.base.tables.toList.mapM st.decPT = some ts ∧ V.ovl.mapM st.decCI = some os ∧
      env = ⟨os ++ cs.reverse, ts.reverse⟩ := by
  have hd := hV.decode
  unfold EnvV.decode EnvT.decode at hd
  cases h1 : V.base.consts.toList.mapM st.decCI <;> cases h2 : V.base.tables.toList.mapM st.decPT <;>
    cases h3 : V.ovl.mapM st.decCI <;> simp [h1, h2, h3, bind, pure] at hd
  exact ⟨_, _, _, rfl, rfl, rfl, hd.symm⟩

/-- Every record the view finds decodes. -/
theorem findV_decCI {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) {h : Handle}
    {c : CInfoH} (hf : V.findV st h = some c) : ∃ C, st.decCI c = some C := by
  obtain ⟨cs, ts, os, hcs, -, hos, -⟩ := envOKV_decode_parts hV
  unfold EnvV.findV at hf
  split at hf
  · rename_i c' hc'
    simp only [Option.some.injEq] at hf
    subst hf
    exact mapM_some_of_mem hos (List.mem_of_find?_eq_some hc')
  · unfold EnvT.findH at hf
    split at hf
    · exact mapM_some_of_mem hcs (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf))
    · simp at hf

/-- **`findV` is `Env.find?` on the decoded name**: a record found by handle decodes to the constant
con-leche finds. -/
theorem findV_spec {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) {n : Handle} {N : Name}
    (hn : st.decodeN n = some N) {c : CInfoH} (hf : V.findV st n = some c) :
    ∃ C, st.decCI c = some C ∧ env.find? N = some C := by
  obtain ⟨C, hC⟩ := findV_decCI hV hf
  refine ⟨C, hC, ?_⟩
  rw [← hV.find n N hn, hf, Option.bind_some, hC]

theorem findV_isSome {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) {n : Handle} {N : Name}
    (hn : st.decodeN n = some N) (hf : (V.findV st n).isSome = true) : (env.find? N).isSome = true := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hf
  obtain ⟨C, -, hC⟩ := findV_spec hV hn hc
  rw [hC]; rfl

/-- **`findTableV` is `Env.findTable?` on the decoded name**. -/
theorem findTableV_spec {st : Store} (hwf : st.WF) {V : EnvV} {env : Env} (hV : EnvOKV st V env)
    {T : Handle} {TN : Name} (hT : st.decodeN T = some TN) {t : ProjTableH}
    (h : V.findTableV st T = some t) :
    ∃ TT, env.findTable? TN = some TT ∧ st.decPT t = some TT := by
  unfold EnvV.findTableV at h
  split at h
  · rename_i hfv
    obtain ⟨cs, ts, os, -, hts, -, rfl⟩ := envOKV_decode_parts hV
    have hfe := findV_isSome hV hT hfv
    have hpq : ∀ (a : ProjTableH) (b : ProjTable), st.decPT a = some b →
        (a.structName == T) = (b.structName == TN) := fun a b hab =>
      (beq_decodeN hwf (decPT_inv hab).1 hT).symm
    obtain ⟨TT, hfind, hdec⟩ := find?_mapM hpq (mapM_reverse_some hts) h
    refine ⟨TT, ?_, hdec⟩
    unfold Env.findTable?
    have hfe' : ((⟨os ++ cs.reverse, ts.reverse⟩ : Env).find? TN).isSome = true := hfe
    simp only [hfe', ↓reduceIte]
    exact hfind
  · exact absurd h (by simp)

/-- `appFnS` answers the handle of `Expr.getAppFn` of the decode. -/
theorem appFnS_decode {st : Store} :
    ∀ {h r : Handle} {E : Expr}, st.decodeE h = some E → Red.appFnS st h = some r →
      st.decodeE r = some E.getAppFn := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro r E hd hr
    rw [Red.appFnS] at hr
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hv] at hr
      cases v with
      | app f a =>
        simp only at hr
        split at hr
        · rename_i hf
          rw [Store.decodeE.eq_def, hv] at hd
          simp only [hf, dite_true] at hd
          split at hd
          · obtain ⟨F, A, hF, hA, rfl⟩ := opt2_eq_some.mp hd
            have := ih f hf hF hr
            simpa only [Expr.getAppFn] using this
          · cases hd
        · cases hr
      | _ =>
        simp only [Option.some.injEq] at hr
        subst hr
        rw [hd]
        cases E with
        | app F A =>
          obtain ⟨f', a', hv', -⟩ := decodeE_app_inv hd
          rw [hv] at hv'; cases hv'
        | _ => rfl

/-- The node at a handle and its decode: an application. -/
theorem decodeE_app_of_view {st : Store} {h f a : Handle} {E : Expr} (hv : st.viewE? h = some (.app f a))
    (hd : st.decodeE h = some E) :
    ∃ F A, E = .app F A ∧ st.decodeE f = some F ∧ st.decodeE a = some A := by
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  split at hd
  · split at hd
    · obtain ⟨F, A, hF, hA, rfl⟩ := opt2_eq_some.mp hd
      exact ⟨F, A, rfl, hF, hA⟩
    · cases hd
  · cases hd

/-- A decode that is not an application has no arguments (by the node's kind). -/
theorem getAppArgs_of_view_ne_app {st : Store} {h : Handle} {v : NodeE} {E : Expr}
    (hv : st.viewE? h = some v) (hna : ∀ f a, v ≠ .app f a) (hd : st.decodeE h = some E) :
    E.getAppArgs = [] := by
  cases E with
  | app F A =>
    obtain ⟨f', a', hv', -⟩ := decodeE_app_inv hd
    rw [hv] at hv'; cases hv'; exact absurd rfl (hna _ _)
  | _ => rfl

/-- The decodes of a list of handles, element by element (`decEs` of a snoc). -/
theorem decEs_snoc {st : Store} {hs : List Handle} {a : Handle} {Es : List Expr} {A : Expr}
    (h1 : st.decEs hs = some Es) (h2 : st.decodeE a = some A) :
    st.decEs (hs ++ [a]) = some (Es ++ [A]) := by
  simp only [Store.decEs, List.mapM_append] at h1 ⊢
  rw [h1]
  simp [List.mapM_cons, h2]

/-- `appArgsAccS` answers the handles of `Expr.getAppArgs` of the decode, in front of `acc`. -/
theorem appArgsAccS_decode {st : Store} :
    ∀ {h : Handle} {acc l : List Handle} {E : Expr}, st.decodeE h = some E →
      Red.appArgsAccS st h acc = some l →
      ∃ hs, l = hs ++ acc ∧ st.decEs hs = some E.getAppArgs := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc l E hd hr
    rw [Red.appArgsAccS] at hr
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hv] at hr
      by_cases happ : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := happ
        simp only at hr
        split at hr
        · rename_i hf
          obtain ⟨F, A, rfl, hF, hA⟩ := decodeE_app_of_view hv hd
          obtain ⟨hs', rfl, hdec⟩ := ih f hf hF hr
          exact ⟨hs' ++ [a], by simp, by
            simpa only [Expr.getAppArgs] using decEs_snoc hdec hA⟩
        · cases hr
      · have hna : ∀ f a, v ≠ .app f a := fun f a h => happ ⟨f, a, h⟩
        have hargs := getAppArgs_of_view_ne_app hv hna hd
        have hl : l = acc := by
          cases v <;> first | exact (hna _ _ rfl).elim | (simp only [Option.some.injEq] at hr; exact hr.symm)
        exact ⟨[], by simp [hl], by rw [hargs]; rfl⟩

/-- The decodes of a list of handles, pointwise. -/
theorem decEs_getElem {st : Store} :
    ∀ {hs : List Handle} {Es : List Expr}, st.decEs hs = some Es →
      hs.length = Es.length ∧ ∀ i (h1 : i < hs.length) (h2 : i < Es.length),
        st.decodeE hs[i] = some Es[i]
  | [], Es, h => by
    simp only [Store.decEs, List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i h1 _ => by simp at h1⟩
  | a :: as, Es, h => by
    simp only [Store.decEs, List.mapM_cons] at h
    cases ha : st.decodeE a with
    | none => simp [ha] at h
    | some A =>
      cases has : as.mapM st.decodeE with
      | none => simp [ha, has] at h
      | some As =>
        simp only [ha, has, bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        obtain ⟨hsz, hel⟩ := decEs_getElem (st := st) (hs := as) (Es := As) has
        refine ⟨by simp [hsz], fun i h1 h2 => ?_⟩
        cases i with
        | zero => exact ha
        | succ j => exact hel j (by simp at h1; omega) (by simp at h2; omega)

/-- The decodes of a list of handles as `ArgsDec` of the arrays. -/
theorem argsDec_of_decEs {st : Store} {hs : List Handle} {Es : List Expr}
    (h : st.decEs hs = some Es) : ArgsDec st hs.toArray Es.toArray := by
  obtain ⟨hl, hel⟩ := decEs_getElem h
  exact ⟨by simp [hl], fun i h1 h2 => by
    simp only [List.getElem_toArray]
    exact hel i (by simpa using h1) (by simpa using h2)⟩

/-- `find?` through a successful `mapM` whose map keeps the predicate: no hit, no hit. -/
theorem find?_mapM_none {α β : Type} {f : α → Option β} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, f a = some b → p a = q b) :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l.find? p = none → l'.find? q = none
  | [], l', h, _ => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | x :: l, l', h, hf => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx, bind] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hx, hl, bind] at h
      | some bs =>
        simp only [hx, hl, bind, Option.bind_some, pure, Option.some.injEq] at h
        subst h
        rw [List.find?_cons] at hf
        rw [List.find?_cons, ← hpq x b hx]
        cases hpx : p x with
        | true => rw [hpx] at hf; cases hf
        | false => rw [hpx] at hf; exact find?_mapM_none hpq hl hf

/-- No record found by handle: con-leche finds none either. -/
theorem findV_none {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) {n : Handle}
    {N : Name} (hn : st.decodeN n = some N) (h : V.findV st n = none) : env.find? N = none := by
  rw [← hV.find n N hn, h]; rfl

/-- No table found by handle: con-leche finds none either. -/
theorem findTableV_none {st : Store} (hwf : st.WF) {V : EnvV} {env : Env} (hV : EnvOKV st V env)
    {T : Handle} {TN : Name} (hT : st.decodeN T = some TN) (h : V.findTableV st T = none) :
    env.findTable? TN = none := by
  unfold EnvV.findTableV at h
  split at h
  · rename_i hfv
    have hfe := findV_isSome hV hT hfv
    obtain ⟨cs, ts, os, -, hts, -, rfl⟩ := envOKV_decode_parts hV
    have hpq : ∀ (a : ProjTableH) (b : ProjTable), st.decPT a = some b →
        (a.structName == T) = (b.structName == TN) := fun a b hab =>
      (beq_decodeN hwf (decPT_inv hab).1 hT).symm
    have hn := find?_mapM_none hpq (mapM_reverse_some hts) h
    unfold Env.findTable?
    have hfe' : ((⟨os ++ cs.reverse, ts.reverse⟩ : Env).find? TN).isSome = true := hfe
    simp only [hfe', ↓reduceIte]
    exact hn
  · rename_i hfv
    have hnone : V.findV st T = none := by simpa using hfv
    have hn := findV_none hV hT hnone
    unfold Env.findTable?
    simp [hn]

/-- The η flag survives the decode of the capabilities. -/
theorem decCaps_eta {st : Store} {c : IndCapsH} {C : IndCaps} (h : st.decCaps c = some C) :
    C.eta = c.eta := by
  unfold Store.decCaps at h
  cases h1 : st.decNs c.all <;> cases h2 : st.decNs c.ctors <;> simp [h1, h2, bind, pure] at h
  subst h; rfl

theorem decCI_ctorInfo {st : Store} {cv : CValH} {nP nF : Nat} {T : Handle} {C : ConstantInfo}
    (h : st.decCI (.ctorInfo cv nP nF T) = some C) :
    ∃ CV TN, C = .ctorInfo CV nP nF TN ∧ st.decCV cv = some CV := by
  unfold Store.decCI at h
  cases h1 : st.decCV cv <;> cases h2 : st.decodeN T <;> simp [h1, h2, bind, pure] at h
  subst h
  exact ⟨_, _, rfl, rfl⟩

/-- A record that is no inductive decodes to no inductive. -/
theorem decCI_not_ind {st : Store} {c : CInfoH} {C : ConstantInfo} (h : st.decCI c = some C)
    (hc : ∀ cv caps, c ≠ .indInfo cv caps) : ∀ CV CAPS, C ≠ .indInfo CV CAPS := by
  rintro CV CAPS rfl
  cases c with
  | indInfo cv caps => exact hc cv caps rfl
  | _ => simp [Store.decCI, bind, pure, Option.bind_eq_some_iff] at h

/-- A record that is no constructor decodes to no constructor. -/
theorem decCI_not_ctor {st : Store} {c : CInfoH} {C : ConstantInfo} (h : st.decCI c = some C)
    (hc : ∀ cv a b t, c ≠ .ctorInfo cv a b t) : ∀ CV a b T, C ≠ .ctorInfo CV a b T := by
  rintro CV a b T rfl
  cases c with
  | ctorInfo cv a' b' t => exact hc cv a' b' t rfl
  | _ => simp [Store.decCI, bind, pure, Option.bind_eq_some_iff] at h

/-- M1's list decode of level handles is M4a's `decLs`. -/
theorem decodeLList_eq_decLs {st : Store} : ∀ (hs : List Handle), st.decodeLList hs = st.decLs hs
  | [] => rfl
  | u :: us => by
    have ih := decodeLList_eq_decLs (st := st) us
    simp only [Store.decodeLList, Store.decLs, List.mapM_cons] at ih ⊢
    rw [ih]
    cases st.decodeL u <;> cases us.mapM st.decodeL <;> rfl

theorem decEs_ext {st st' : Store} (hx : st.Ext st') {hs : List Handle} {Es : List Expr}
    (h : st.decEs hs = some Es) : st'.decEs hs = some Es :=
  mapM_mono (fun _ _ hb => decodeE_ext hx hb) h

/-! ## The telescope peel (`peelPisS`) and the walks used by the shape read -/

/-- Two optional answers: both absent, or a handle that decodes to the term. -/
def OptDecE (st : Store) : Option Handle → Option Expr → Prop
  | some b, some B => st.decodeE b = some B
  | none, none => True
  | _, _ => False

/-- **`peelPisS` is `Expr.peelPis` of the decode** (found or not). -/
theorem peelPisS_decode {st : Store} (hwf : st.WF) :
    ∀ (n : Nat) {h : Handle} {E : Expr}, st.decodeE h = some E →
      OptDecE st (Red.peelPisS st n h) (Expr.peelPis n E)
  | 0, h, E, hd => by simp only [Red.peelPisS, Expr.peelPis, OptDecE]; exact hd
  | n + 1, h, E, hd => by
    rw [Red.peelPisS]
    cases hv : st.viewE? h with
    | none => rw [Store.decodeE.eq_def, hv] at hd; cases hd
    | some v =>
      by_cases hf : ∃ t b, v = .forallE t b
      · obtain ⟨t, b, rfl⟩ := hf
        obtain ⟨T, B, rfl, -, hB⟩ := decodeE_forallE_of_view hwf hv hd
        simp only [Expr.peelPis]
        exact peelPisS_decode hwf n hB
      · have hnf : ∀ t b, v ≠ .forallE t b := fun t b h => hf ⟨t, b, h⟩
        have hnE := not_forallE_of_view hv hnf hd
        have hp : Expr.peelPis (n + 1) E = none := by
          cases E <;> first | rfl | exact absurd rfl (hnE _ _)
        rw [hp]
        cases v <;> first | exact absurd rfl (hnf _ _) | trivial

/-- `instRev e args 0`: the handle of the bulk substitution (con-leche `instantiateRev_spec`). -/
theorem instRev_runs {s₀ : RState} {e : Handle} {E : Expr} {args : Array Handle} {As : Array Expr}
    (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) (ha : ArgsDec s₀.store args As) :
    RunsA P env fe s₀ (Red.instRev e args 0)
      (fun st h => st.decodeE h = some (E.instantiateList As.toList.reverse 0)) :=
  runs_runW hs fun _ _ hi => by
    have h := instRevW_spec hs.wf he ha hi
    rw [Expr.instantiateRev_spec] at h
    exact h

/-! ## The shape read of the unit-like test (`unitLikeShapeH` against `unitLikeShape`) -/

/-- The shape answers: both absent, or both present with the same field count and the handle of
the telescope. -/
def ShapeRel (st : Store) : Option (Handle × Nat) → Option (Expr × Nat) → Prop
  | none, none => True
  | some (t, n), some (T, m) => n = m ∧ st.decodeE t = some T
  | _, _ => False

/-- **`unitLikeShapeH` reads con-leche's `unitLikeShape`** of the decode,
through M4a's view (`EnvOKV`). -/
theorem unitLikeShapeH_runs {s₀ : RState} {w : Handle} {W : Expr} (hs : KOKL P env fe s₀)
    (hw : s₀.store.decodeE w = some W) :
    RunsA P env fe s₀ (unitLikeShapeH fe w) (fun st o => ShapeRel st o (unitLikeShape env W)) := by
  unfold unitLikeShapeH
  refine runs_readS_bind fun f hf => ?_
  have hfd := appFnS_decode hw hf
  refine runs_view_bind fun v hv => ?_
  by_cases hc : ∃ S us, v = .const S us
  rotate_left
  · have hnc : ∀ S us, v ≠ .const S us := fun S us h => hc ⟨S, us, h⟩
    have hnC := not_const_of_view hv hnc hfd
    have hpure : unitLikeShape env W = none := by
      unfold unitLikeShape
      split
      · rename_i S us hS; exact absurd hS (hnC S us)
      · rfl
    rw [hpure]
    cases v <;> first | exact absurd rfl (hnc _ _) | exact runs_pure hs trivial
  obtain ⟨S, us, rfl⟩ := hc
  obtain ⟨SN, US, hFn, hSN, hUS⟩ := decodeE_const_of_view hs.wf hv hfd
  refine runs_findC_bind ?_
  cases hfS : fe.findV s₀.store S with
  | none =>
    have hn := findV_none hs.view hSN hfS
    have hpure : unitLikeShape env W = none := by
      unfold unitLikeShape; rw [hFn]; simp only [hn]
    rw [hpure]; exact runs_pure hs trivial
  | some ci =>
    obtain ⟨C, hC, hfind⟩ := findV_spec hs.view hSN hfS
    by_cases hci : ∃ cv caps, ci = .indInfo cv caps
    rotate_left
    · have hnC := decCI_not_ind hC (fun cv caps h => hci ⟨cv, caps, h⟩)
      have hpure : unitLikeShape env W = none := by
        unfold unitLikeShape; rw [hFn]; simp only [hfind]
        cases C <;> first | rfl | exact absurd rfl (hnC _ _)
      rw [hpure]
      cases ci <;> first | exact absurd ⟨_, _, rfl⟩ hci | exact runs_pure hs trivial
    obtain ⟨cvS, caps, rfl⟩ := hci
    obtain ⟨CV, CAPS, rfl, hCV, hCAPS⟩ := decCI_indInfo hC
    have heta : CAPS.eta = caps.eta := decCaps_eta hCAPS
    have hlps : CV.levelParams.length = cvS.lps.length := decNs_length (decCV_inv hCV).2.1
    refine runs_readS_bind fun nus hnus => ?_
    have hnus' : nus = US.length := by
      simp only [lsLen_spec hUS, Option.some.injEq] at hnus; exact hnus.symm
    have hiff : (caps.eta = true ∧ nus = cvS.lps.length) ↔
        (CAPS.eta = true ∧ US.length = CV.levelParams.length) := by
      rw [heta, hlps, hnus']
    by_cases hcond : caps.eta = true ∧ nus = cvS.lps.length
    rotate_left
    · rw [if_neg hcond]
      have hpure : unitLikeShape env W = none := by
        unfold unitLikeShape; rw [hFn]; simp only [hfind]
        rw [if_neg (fun h => hcond (hiff.mpr h))]
      rw [hpure]; exact runs_pure hs trivial
    rw [if_pos hcond]
    have hcond' := hiff.mp hcond
    refine runs_findTable_bind ?_
    cases hft : fe.findTableV s₀.store S with
    | none =>
      have hn := findTableV_none hs.wf hs.view hSN hft
      have hpure : unitLikeShape env W = none := by
        unfold unitLikeShape; rw [hFn]; simp only [hfind]
        rw [if_pos hcond']; simp only [hn]
      rw [hpure]; exact runs_pure hs trivial
    | some tbl =>
      obtain ⟨TT, hTT, hdecT⟩ := findTableV_spec hs.wf hs.view hSN hft
      obtain ⟨-, -, hnp, hct, hnf, -⟩ := decPT_inv hdecT
      refine runs_readS_bind fun args hargs => ?_
      have hargsDec : s₀.store.decEs args = some W.getAppArgs := by
        obtain ⟨hs', h1, h2⟩ := appArgsAccS_decode hw hargs
        rw [h1, List.append_nil]; exact h2
      have hlen : args.length = W.getAppArgs.length := (mapM_length hargsDec).symm
      by_cases hc2 : args.length = tbl.numParams
      rotate_left
      · rw [if_neg hc2]
        have hpure : unitLikeShape env W = none := by
          unfold unitLikeShape; rw [hFn]; simp only [hfind]
          rw [if_pos hcond']; simp only [hTT]
          rw [if_neg (by rw [← hlen, ← hnp]; exact hc2)]
        rw [hpure]; exact runs_pure hs trivial
      rw [if_pos hc2]
      have hc2' : W.getAppArgs.length = TT.numParams := by rw [← hlen, ← hnp]; exact hc2
      refine runs_findC_bind ?_
      cases hfc : fe.findV s₀.store tbl.ctor with
      | none =>
        have hn := findV_none hs.view hct hfc
        have hpure : unitLikeShape env W = none := by
          unfold unitLikeShape; rw [hFn]; simp only [hfind]
          rw [if_pos hcond']; simp only [hTT]
          rw [if_pos hc2']; simp only [hn]
        rw [hpure]; exact runs_pure hs trivial
      | some ci' =>
        obtain ⟨C', hC', hfind'⟩ := findV_spec hs.view hct hfc
        by_cases hci' : ∃ cv a b t, ci' = .ctorInfo cv a b t
        rotate_left
        · have hnC := decCI_not_ctor hC' (fun cv a b t h => hci' ⟨cv, a, b, t, h⟩)
          have hpure : unitLikeShape env W = none := by
            unfold unitLikeShape; rw [hFn]; simp only [hfind]
            rw [if_pos hcond']; simp only [hTT]
            rw [if_pos hc2']; simp only [hfind']
            cases C' <;> first | rfl | exact absurd rfl (hnC _ _ _ _)
          rw [hpure]
          cases ci' <;> first | exact absurd ⟨_, _, _, _, rfl⟩ hci' | exact runs_pure hs trivial
        obtain ⟨cvC, nP, nF, ind, rfl⟩ := hci'
        obtain ⟨CVC, IND, rfl, hCVC⟩ := decCI_ctorInfo hC'
        obtain ⟨-, hlpsC, htyC⟩ := decCV_inv hCVC
        refine runs_readS_bind fun usL husL => ?_
        have hUSL : s₀.store.decLs usL = some US := by
          obtain ⟨hs', hv', -, hl⟩ := decodeLs_inv hUS
          simp only [hv', Option.some.injEq] at husL
          subst husL
          rw [← decodeLList_eq_decLs]; exact hl
        refine runs_bind (Red.instLPH_runsA hs hlpsC hUSL htyC) fun ty s₁ hs₁ hx₁ hty => ?_
        refine runs_get_bind ?_
        have hpp := peelPisS_decode hs₁.wf tbl.numParams hty
        cases hpk : Red.peelPisS s₁.store tbl.numParams ty with
        | none =>
          rw [hpk, hnp] at hpp
          have hpeel : Expr.peelPis TT.numParams
              (CVC.type.instantiateLevelParams CVC.levelParams US) = none := by
            cases h' : Expr.peelPis TT.numParams
                (CVC.type.instantiateLevelParams CVC.levelParams US) with
            | none => rfl
            | some _ => rw [h'] at hpp; exact hpp.elim
          have hpure : unitLikeShape env W = none := by
            unfold unitLikeShape; rw [hFn]; simp only [hfind]
            rw [if_pos hcond']; simp only [hTT]
            rw [if_pos hc2']; simp only [hfind', unitFieldTele, hpeel, Option.map_none]
          rw [hpure]; exact runs_pure hs₁ trivial
        | some body =>
          rw [hpk, hnp] at hpp
          cases hpeel : Expr.peelPis TT.numParams
              (CVC.type.instantiateLevelParams CVC.levelParams US) with
          | none => rw [hpeel] at hpp; exact hpp.elim
          | some BODY =>
            rw [hpeel] at hpp
            refine runs_bind (instRev_runs hs₁ hpp
              (argsDec_of_decEs (decEs_ext hx₁ hargsDec))) fun tele s₂ hs₂ hx₂ htele => ?_
            refine runs_pure hs₂ ?_
            have hpure : unitLikeShape env W =
                some (BODY.instantiateList W.getAppArgs.reverse, TT.numFields) := by
              unfold unitLikeShape; rw [hFn]; simp only [hfind]
              rw [if_pos hcond']; simp only [hTT]
              rw [if_pos hc2']; simp only [hfind', unitFieldTele, hpeel, Option.map_some]
            rw [hpure]
            refine ⟨hnf, ?_⟩
            simpa using htele

end ConLecheX86.Link.SharedL
