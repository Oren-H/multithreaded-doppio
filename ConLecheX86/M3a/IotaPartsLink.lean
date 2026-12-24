-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M1.LinkLit
public import ConLecheX86.M3a.IotaLinkShared
public import ConLecheX86.M3a.ScopeLink
public import ConLecheX86.M3b.GuardShift
public import ConLecheX86.M3a.IotaOpsLinkA
public import ConLecheX86.M3k.Grow
public import ConLecheX86.M1.Link
public import ConLecheX86.M4a.NamesLink
public import ConLeche.Verify.Cached.DiscC3
public import ConLeche.Verify.Cached.OpsC
public import ConLeche.Verify.InstLevels
public import ConLeche.Verify.PropWhen
public import ConLecheX86.M3a.SubstLLink
public import ConLecheX86.M3c.Link.PropPW
import ConLecheX86.M3k.Fresh
import ConLecheX86.Hand.Link.ProjOneDelta

public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model Std.WP
open scoped Lean.Order

namespace IP

/-! ## Run equations of `RM` -/

/-- Unfold `RM`'s monad operations. -/
syntax "rmA_simp" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| rmA_simp $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| simp [$ls,*, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, set, StateT.set,
      MonadStateOf.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet])

theorem bind_ok {α β : Type} {x : RM α} {f : α → RM β} {s s' : RState} {r : β} :
    (x >>= f) s = .ok (r, s') ↔ ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (r, s') := by
  simp only [bind, StateT.bind]
  cases h : x s with
  | error e => simp [Except.bind]
  | ok p =>
    obtain ⟨a, s₁⟩ := p; simp only [Except.bind]
    exact ⟨fun h => ⟨a, s₁, rfl, h⟩, fun ⟨_, _, h1, h2⟩ => by cases h1; exact h2⟩

theorem pure_ok {α : Type} {a r : α} {s s' : RState} :
    (pure a : RM α) s = .ok (r, s') ↔ r = a ∧ s' = s := by
  show Except.ok (a, s) = _ ↔ _
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

theorem throw_ok {α : Type} {e : Stop} {r : α} {s s' : RState} :
    ¬ ((throw e : RM α) s = .ok (r, s')) := by
  intro h; cases h

variable {P env : Env} {fe : EnvV}

/-! ## `RunsA`: combinators -/

theorem runs_pure {α : Type} {s₀ : RState} {a : α} {Q : Store → α → Prop}
    (hs : KOKL P env fe s₀) (hq : Q s₀.store a) : RunsA P env fe s₀ (pure a) Q := by
  intro r s' h
  obtain ⟨rfl, rfl⟩ := pure_ok.mp h
  exact ⟨hs, Store.Ext.refl _, hq⟩

theorem runs_throw {α : Type} {s₀ : RState} {e : Stop} {Q : Store → α → Prop} :
    RunsA P env fe s₀ (throw e) Q := fun _ _ h => absurd h throw_ok

theorem runs_mono {α : Type} {s₀ : RState} {c : RM α} {Q Q' : Store → α → Prop}
    (h : RunsA P env fe s₀ c Q) (hq : ∀ st r, s₀.store.Ext st → Q st r → Q' st r) :
    RunsA P env fe s₀ c Q' := by
  intro r s' hr
  obtain ⟨h1, h2, h3⟩ := h r s' hr
  exact ⟨h1, h2, hq _ _ h2 h3⟩

theorem runs_bind {α β : Type} {s₀ : RState} {c : RM α} {f : α → RM β} {Q : Store → α → Prop}
    {R : Store → β → Prop} (hc : RunsA P env fe s₀ c Q)
    (hf : ∀ a s₁, KOKL P env fe s₁ → s₀.store.Ext s₁.store → Q s₁.store a →
      RunsA P env fe s₁ (f a) R) :
    RunsA P env fe s₀ (c >>= f) R := by
  intro r s' h
  obtain ⟨a, s₁, h1, h2⟩ := bind_ok.mp h
  obtain ⟨k1, x1, q1⟩ := hc a s₁ h1
  obtain ⟨k2, x2, q2⟩ := hf a s₁ k1 x1 q1 r s' h2
  exact ⟨k2, x1.trans x2, q2⟩

theorem runs_read {α β : Type} {s₀ : RState} {c : RM α} {f : α → RM β} {Q : Store → β → Prop}
    {R : α → Prop} (hc : ∀ a s₁, c s₀ = .ok (a, s₁) → s₁ = s₀ ∧ R a)
    (hf : ∀ a, R a → RunsA P env fe s₀ (f a) Q) :
    RunsA P env fe s₀ (c >>= f) Q := by
  intro r s' h
  obtain ⟨a, s₁, h1, h2⟩ := bind_ok.mp h
  obtain ⟨rfl, hR⟩ := hc a s₁ h1
  exact hf a hR r s' h2

/-- A read as the last step. -/
theorem runs_last {α : Type} {s₀ : RState} {c : RM α} {Q : Store → α → Prop} {R : α → Prop}
    (hs : KOKL P env fe s₀) (hc : ∀ a s₁, c s₀ = .ok (a, s₁) → s₁ = s₀ ∧ R a)
    (hq : ∀ a, R a → Q s₀.store a) : RunsA P env fe s₀ c Q := by
  intro r s' h
  obtain ⟨rfl, hR⟩ := hc r s' h
  exact ⟨hs, Store.Ext.refl _, hq r hR⟩

/-- Moving the start state's facts along: a run from a state whose store extends `s₀`'s. -/
theorem runs_ext {α : Type} {s₀ s₁ : RState} {c : RM α} {Q : Store → α → Prop}
    (h : RunsA P env fe s₁ c Q) (hx : s₀.store.Ext s₁.store) :
    ∀ r s', c s₁ = .ok (r, s') → KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ Q s'.store r := by
  intro r s' hr
  obtain ⟨h1, h2, h3⟩ := h r s' hr
  exact ⟨h1, hx.trans h2, h3⟩

variable {eager : Bool} {k : KnotH}

theorem inferIO_runs (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat} {i : Handle}
    {e : Expr} (hs : KOKL P env fe s₀) (hd : s₀.store.decodeE i = some e) (hw : Expr.WScoped d e) :
    RunsA P env fe s₀ (k.inferIO d i) (SimE (inferTypeIO .verified eager env) d e) :=
  triple_iff_run.mp (hk.inferIO s₀ d i e hs hd hw)

theorem whnf_runs (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat} {i : Handle} {e : Expr}
    (hs : KOKL P env fe s₀) (hd : s₀.store.decodeE i = some e) (hw : Expr.WScoped d e) :
    RunsA P env fe s₀ (k.whnf d i) (SimE (whnf .verified eager env) d e) :=
  triple_iff_run.mp (hk.whnf s₀ d i e hs hd hw)

theorem defeq_runs (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat} {i j : Handle}
    {a b : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE i = some a)
    (hb : s₀.store.decodeE j = some b) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    RunsA P env fe s₀ (k.defeq d i j) (fun _ x => isDefEqCore .verified eager env d a b = .ok x) :=
  triple_iff_run.mp (hk.defeq s₀ d i j a b hs ha hb hwa hwb)

theorem infer_runs (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat} {i : Handle} {e : Expr}
    (hs : KOKL P env fe s₀) (hd : s₀.store.decodeE i = some e) (hw : Expr.WScoped d e) :
    RunsA P env fe s₀ (k.infer d i) (SimE (inferTypeCore .verified eager env) d e) :=
  triple_iff_run.mp (hk.infer s₀ d i e hs hd hw)

/-! ## Run equations of the reads -/

theorem readS_ok {α : Type} {f : Store → Option α} {s s' : RState} {a : α} :
    Red.readS f s = .ok (a, s') ↔ f s.store = some a ∧ s' = s := by
  unfold Red.readS
  cases hv : f s.store <;> rmA_simp [hv, eq_comm]

theorem runW_ok {α : Type} {f : Store → Option (α × Store)} {s s' : RState} {a : α} :
    Red.runW f s = .ok (a, s') ↔ ∃ st', f s.store = some (a, st') ∧ s' = { s with store := st' } := by
  unfold Red.runW
  cases hf : f s.store with
  | none => rmA_simp [hf]
  | some p =>
    obtain ⟨b, st'⟩ := p; rmA_simp [hf, eq_comm]
    exact ⟨fun ⟨h1, h2⟩ => ⟨st', ⟨h1, rfl⟩, h2⟩, fun ⟨_, ⟨h1, h3⟩, h2⟩ => ⟨h1, h3 ▸ h2⟩⟩

/-- A read in the form `runs_read` takes. -/
theorem readS_read {α : Type} {f : Store → Option α} {s₀ : RState} :
    ∀ a s₁, Red.readS f s₀ = .ok (a, s₁) → s₁ = s₀ ∧ f s₀.store = some a := by
  intro a s₁ h
  obtain ⟨h1, h2⟩ := readS_ok.mp h
  exact ⟨h2, h1⟩

theorem view_read {h : Handle} {s₀ : RState} :
    ∀ a s₁, Red.view h s₀ = .ok (a, s₁) → s₁ = s₀ ∧ s₀.store.viewE? h = some a := readS_read

theorem lsLen_read {h : Handle} {s₀ : RState} :
    ∀ a s₁, Red.lsLen h s₀ = .ok (a, s₁) → s₁ = s₀ ∧ s₀.store.lsLen? h = some a := readS_read

theorem lsView_read {h : Handle} {s₀ : RState} :
    ∀ a s₁, Red.lsView h s₀ = .ok (a, s₁) → s₁ = s₀ ∧ s₀.store.viewLs? h = some a := readS_read

theorem appFn_read {h : Handle} {s₀ : RState} :
    ∀ a s₁, Red.appFn h s₀ = .ok (a, s₁) → s₁ = s₀ ∧ Red.appFnS s₀.store h = some a := readS_read

theorem appArgs_read {h : Handle} {s₀ : RState} :
    ∀ a s₁, Red.appArgs h s₀ = .ok (a, s₁) → s₁ = s₀ ∧ Red.appArgsAccS s₀.store h [] = some a :=
  readS_read

theorem strOf_read {h : Handle} {s₀ : RState} :
    ∀ a s₁, Red.strOf h s₀ = .ok (a, s₁) → s₁ = s₀ ∧ s₀.store.viewS? h = some a := readS_read

theorem get_read {s₀ : RState} :
    ∀ a s₁, (get : RM RState) s₀ = .ok (a, s₁) → s₁ = s₀ ∧ a = s₀ := by
  intro a s₁ h
  cases h
  exact ⟨rfl, rfl⟩

theorem findC_read {n : Handle} {s₀ : RState} :
    ∀ a s₁, Red.findC fe n s₀ = .ok (a, s₁) → s₁ = s₀ ∧ a = fe.findV s₀.store n := by
  intro a s₁ h
  unfold Red.findC at h
  obtain ⟨b, s₂, h1, h2⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := get_read b s₂ h1
  obtain ⟨rfl, rfl⟩ := pure_ok.mp h2
  exact ⟨rfl, rfl⟩

theorem findTable_read {n : Handle} {s₀ : RState} :
    ∀ a s₁, Red.findTable fe n s₀ = .ok (a, s₁) → s₁ = s₀ ∧ a = fe.findTableV s₀.store n := by
  intro a s₁ h
  unfold Red.findTable at h
  obtain ⟨b, s₂, h1, h2⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := get_read b s₂ h1
  obtain ⟨rfl, rfl⟩ := pure_ok.mp h2
  exact ⟨rfl, rfl⟩

theorem findProj_read {n : Handle} {i : Nat} {s₀ : RState} :
    ∀ a s₁, Red.findProj fe n i s₀ = .ok (a, s₁) → s₁ = s₀ ∧ a = fe.findProjV s₀.store n i := by
  intro a s₁ h
  unfold Red.findProj at h
  obtain ⟨b, s₂, h1, h2⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := get_read b s₂ h1
  obtain ⟨rfl, rfl⟩ := pure_ok.mp h2
  exact ⟨rfl, rfl⟩

/-- A computation that cannot change the state and answers `a`: `pure a`. -/
theorem pure_read {α : Type} {x : α} {s₀ : RState} :
    ∀ a s₁, (pure x : RM α) s₀ = .ok (a, s₁) → s₁ = s₀ ∧ a = x := by
  intro a s₁ h
  obtain ⟨h1, h2⟩ := pure_ok.mp h
  exact ⟨h2, h1⟩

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

theorem decodeE_app_of_view {st : Store} {h f a : Handle} {E : Expr}
    (hv : st.viewE? h = some (.app f a)) (hd : st.decodeE h = some E) :
    ∃ F A, E = .app F A ∧ st.decodeE f = some F ∧ st.decodeE a = some A := by
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  split at hd
  · split at hd
    · obtain ⟨F, A, hF, hA, rfl⟩ := opt2_eq_some.mp hd
      exact ⟨F, A, rfl, hF, hA⟩
    · cases hd
  · cases hd

theorem decodeE_const_of_view {st : Store} {h n us : Handle} {E : Expr}
    (hv : st.viewE? h = some (.const n us)) (hd : st.decodeE h = some E) :
    ∃ N US, E = .const N US ∧ st.decodeN n = some N ∧ st.decodeLs us = some US := by
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  obtain ⟨N, US, hN, hUS, rfl⟩ := opt2_eq_some.mp hd
  exact ⟨N, US, rfl, (below_of_isSome (by rw [hN]; rfl)).2 ▸ hN,
    (below_of_isSome (by rw [hUS]; rfl)).2 ▸ hUS⟩

/-- The node at a handle and its decode: a natural literal. -/
theorem decodeE_natLit_of_view {st : Store} {h : Handle} {n : Nat} {E : Expr}
    (hv : st.viewE? h = some (.natLit n)) (hd : st.decodeE h = some E) :
    E = .lit (.natVal n) := by
  rw [Store.decodeE.eq_def, hv] at hd
  simp only [Option.some.injEq] at hd
  exact hd.symm

theorem getAppArgs_of_view_ne_app {st : Store} {h : Handle} {v : NodeE} {E : Expr}
    (hv : st.viewE? h = some v) (hna : ∀ f a, v ≠ .app f a) (hd : st.decodeE h = some E) :
    E.getAppArgs = [] := by
  cases E with
  | app F A =>
    obtain ⟨f', a', hv', -⟩ := decodeE_app_inv hd
    rw [hv] at hv'; cases hv'; exact absurd rfl (hna _ _)
  | _ => rfl

theorem decEs_snoc {st : Store} {hs : List Handle} {a : Handle} {Es : List Expr} {A : Expr}
    (h1 : st.decEs hs = some Es) (h2 : st.decodeE a = some A) :
    st.decEs (hs ++ [a]) = some (Es ++ [A]) := by
  simp only [Store.decEs, List.mapM_append] at h1 ⊢
  rw [h1]
  simp [List.mapM_cons, h2]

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

/-- The arguments of a spine (at the empty accumulator). -/
theorem appArgs_decode {st : Store} {h : Handle} {l : List Handle} {E : Expr}
    (hd : st.decodeE h = some E) (hr : Red.appArgsAccS st h [] = some l) :
    st.decEs l = some E.getAppArgs := by
  obtain ⟨hs, rfl, hdec⟩ := appArgsAccS_decode hd hr
  simpa using hdec

/-! ## Decodes of lists of handles -/

theorem decEs_ext {st st' : Store} (hx : st.Ext st') {hs : List Handle} {Es : List Expr}
    (h : st.decEs hs = some Es) : st'.decEs hs = some Es :=
  decodeList_ext hx h

theorem decEs_length {st : Store} :
    ∀ {hs : List Handle} {Es : List Expr}, st.decEs hs = some Es → hs.length = Es.length
  | [], Es, h => by
    simp only [Store.decEs, List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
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
        simp [decEs_length (st := st) (hs := as) has]

theorem decEs_cons {st : Store} {a : Handle} {as : List Handle} {Es : List Expr} :
    st.decEs (a :: as) = some Es ↔ ∃ A As, Es = A :: As ∧ st.decodeE a = some A ∧ st.decEs as = some As := by
  simp only [Store.decEs, List.mapM_cons]
  cases ha : st.decodeE a with
  | none => simp
  | some A =>
    cases has : as.mapM st.decodeE with
    | none => simp
    | some As => simp [eq_comm]

theorem decEs_nil {st : Store} {Es : List Expr} : st.decEs [] = some Es ↔ Es = [] := by
  simp [Store.decEs, eq_comm]

theorem decEs_take {st : Store} :
    ∀ {hs : List Handle} {Es : List Expr} (n : Nat), st.decEs hs = some Es →
      st.decEs (hs.take n) = some (Es.take n)
  | [], Es, n, h => by
    rw [decEs_nil.mp h]; simp [Store.decEs]
  | a :: as, Es, 0, h => by simp [Store.decEs]
  | a :: as, Es, n + 1, h => by
    obtain ⟨A, As, rfl, ha, has⟩ := decEs_cons.mp h
    simp only [List.take_succ_cons]
    exact decEs_cons.mpr ⟨A, As.take n, rfl, ha, decEs_take n has⟩

theorem decEs_append {st : Store} {as bs : List Handle} {As Bs : List Expr}
    (ha : st.decEs as = some As) (hb : st.decEs bs = some Bs) :
    st.decEs (as ++ bs) = some (As ++ Bs) := by
  simp only [Store.decEs, List.mapM_append] at ha hb ⊢
  rw [ha, hb]; rfl

theorem decNs_length {st : Store} :
    ∀ {hs : List Handle} {Ns : List Name}, st.decNs hs = some Ns → hs.length = Ns.length
  | [], Ns, h => by
    simp only [Store.decNs, List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | a :: as, Ns, h => by
    simp only [Store.decNs, List.mapM_cons] at h
    cases ha : st.decodeN a with
    | none => simp [ha] at h
    | some A =>
      cases has : as.mapM st.decodeN with
      | none => simp [ha, has] at h
      | some As =>
        simp only [ha, has, bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        simp [decNs_length (st := st) (hs := as) has]

theorem decNs_ext {st st' : Store} (hx : st.Ext st') :
    ∀ {hs : List Handle} {Ns : List Name}, st.decNs hs = some Ns → st'.decNs hs = some Ns
  | [], Ns, h => h
  | a :: as, Ns, h => by
    simp only [Store.decNs, List.mapM_cons] at h ⊢
    cases ha : st.decodeN a with
    | none => simp [ha] at h
    | some A =>
      cases has : as.mapM st.decodeN with
      | none => simp [ha, has] at h
      | some As =>
        simp only [ha, has, bind, Option.bind] at h
        have h1 := decodeN_ext hx ha
        have h2 := decNs_ext hx (hs := as) has
        simp only [Store.decNs] at h2
        simp only [h1, h2, bind, Option.bind]
        exact h

/-- On decoding name lists, con-leche's `==` of the decoded lists is the handle compare. -/
theorem beq_decNs {st : Store} (hwf : st.WF) :
    ∀ {as bs : List Handle} {As Bs : List Name}, st.decNs as = some As → st.decNs bs = some Bs →
      (As == Bs) = (as == bs)
  | [], [], As, Bs, ha, hb => by
    simp only [Store.decNs, List.mapM_nil, pure, Option.some.injEq] at ha hb
    subst ha hb; rfl
  | [], b :: bs, As, Bs, ha, hb => by
    simp only [Store.decNs, List.mapM_nil, pure, Option.some.injEq] at ha
    subst ha
    have := decNs_length hb
    cases Bs with
    | nil => simp at this
    | cons _ _ => rfl
  | a :: as, [], As, Bs, ha, hb => by
    simp only [Store.decNs, List.mapM_nil, pure, Option.some.injEq] at hb
    subst hb
    have := decNs_length ha
    cases As with
    | nil => simp at this
    | cons _ _ => rfl
  | a :: as, b :: bs, As, Bs, ha, hb => by
    simp only [Store.decNs, List.mapM_cons] at ha hb
    cases ha1 : st.decodeN a with
    | none => simp [ha1] at ha
    | some A =>
      cases ha2 : as.mapM st.decodeN with
      | none => simp [ha1, ha2] at ha
      | some As' =>
        cases hb1 : st.decodeN b with
        | none => simp [hb1] at hb
        | some B =>
          cases hb2 : bs.mapM st.decodeN with
          | none => simp [hb1, hb2] at hb
          | some Bs' =>
            simp only [ha1, ha2, hb1, hb2, bind, Option.bind, pure, Option.some.injEq] at ha hb
            subst ha hb
            have e1 := beq_decodeN hwf ha1 hb1
            have e2 := beq_decNs hwf (as := as) (bs := bs) ha2 hb2
            simp only [List.cons_beq_cons, e1, e2]

/-- A level-list node's handles decode pointwise to the node's decode. -/
theorem decLs_of_viewLs {st : Store} {h : Handle} {hs : List Handle} {us : List Level}
    (hd : st.decodeLs h = some us) (hv : st.viewLs? h = some hs) : st.decLs hs = some us := by
  obtain ⟨hs', hv', -, hl⟩ := decodeLs_inv hd
  rw [hv] at hv'
  cases hv'
  have : ∀ (l : List Handle) (L : List Level), st.decodeLList l = some L → l.mapM st.decodeL = some L := by
    intro l
    induction l with
    | nil => intro L h; simp only [Store.decodeLList, Option.some.injEq] at h; subst h; rfl
    | cons u us ih =>
      intro L h
      simp only [Store.decodeLList] at h
      obtain ⟨a, b, ha, hb, rfl⟩ := opt2_eq_some.mp h
      simp only [List.mapM_cons, ha, ih b hb, bind, Option.bind, pure]
  exact this _ _ hl

theorem decLs_length {st : Store} :
    ∀ {hs : List Handle} {Ls : List Level}, st.decLs hs = some Ls → hs.length = Ls.length
  | [], Ls, h => by
    simp only [Store.decLs, List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | a :: as, Ls, h => by
    simp only [Store.decLs, List.mapM_cons] at h
    cases ha : st.decodeL a with
    | none => simp [ha] at h
    | some A =>
      cases has : as.mapM st.decodeL with
      | none => simp [ha, has] at h
      | some As =>
        simp only [ha, has, bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        simp [decLs_length (st := st) (hs := as) has]

theorem decLs_ext {st st' : Store} (hx : st.Ext st') :
    ∀ {hs : List Handle} {Ls : List Level}, st.decLs hs = some Ls → st'.decLs hs = some Ls
  | [], Ls, h => h
  | a :: as, Ls, h => by
    simp only [Store.decLs, List.mapM_cons] at h ⊢
    cases ha : st.decodeL a with
    | none => simp [ha] at h
    | some A =>
      cases has : as.mapM st.decodeL with
      | none => simp [ha, has] at h
      | some As =>
        simp only [ha, has, bind, Option.bind] at h
        have h1 := decodeL_ext hx ha
        have h2 := decLs_ext hx (hs := as) has
        simp only [Store.decLs] at h2
        simp only [h1, h2, bind, Option.bind]
        exact h

theorem decCV_ext {st st' : Store} (hx : st.Ext st') {cv : CValH} {cvE : ConstantVal}
    (h : st.decCV cv = some cvE) : st'.decCV cv = some cvE := by
  simp only [Store.decCV] at h ⊢
  cases h1 : st.decodeN cv.name with
  | none => simp [h1] at h
  | some n =>
    cases h2 : st.decNs cv.lps with
    | none => simp [h1, h2] at h
    | some ls =>
      cases h3 : st.decodeE cv.type with
      | none => simp [h1, h2, h3] at h
      | some t =>
        simp only [h1, h2, h3, bind, Option.bind, pure] at h
        simp only [decodeN_ext hx h1, decNs_ext hx h2, decodeE_ext hx h3, bind, Option.bind, pure]
        exact h

theorem decCV_inv {st : Store} {cv : CValH} {cvE : ConstantVal} (h : st.decCV cv = some cvE) :
    st.decodeN cv.name = some cvE.name ∧ st.decNs cv.lps = some cvE.levelParams ∧
      st.decodeE cv.type = some cvE.type := by
  simp only [Store.decCV] at h
  cases h1 : st.decodeN cv.name with
  | none => simp [h1] at h
  | some n =>
    cases h2 : st.decNs cv.lps with
    | none => simp [h1, h2] at h
    | some ls =>
      cases h3 : st.decodeE cv.type with
      | none => simp [h1, h2, h3] at h
      | some t =>
        simp only [h1, h2, h3, bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        exact ⟨rfl, rfl, rfl⟩

theorem intern_runs {s₀ : RState} {v : Node} (hs : KOKL P env fe s₀) (hk : s₀.store.KidsOK v) :
    RunsA P env fe s₀ (Red.runW (fun st => st.intern v))
      (fun st h => s₀.store.intern v = some (h, st)) := by
  intro r s' hr
  obtain ⟨st', hi, rfl⟩ := runW_ok.mp hr
  obtain ⟨hwf', hx, -, -⟩ := intern_spec hs.wf hk hi
  exact ⟨hs.grow hwf' (Kept.intern_grows hs.wf hk hi), hx, hi⟩

/-- `mkE` of a node whose children decode: the intern's answer. -/
theorem mkE_runs {s₀ : RState} {v : NodeE} (hs : KOKL P env fe s₀) (hk : s₀.store.KidsOK (.e v)) :
    RunsA P env fe s₀ (Red.mkE v) (fun st h => s₀.store.intern (.e v) = some (h, st)) :=
  intern_runs hs hk

theorem mkApp_runs {s₀ : RState} {f a : Handle} {F A : Expr} (hs : KOKL P env fe s₀)
    (hf : s₀.store.decodeE f = some F) (ha : s₀.store.decodeE a = some A) :
    RunsA P env fe s₀ (Red.mkApp f a) (fun st h => st.decodeE h = some (.app F A)) :=
  runs_mono (mkE_runs (v := .app f a) hs (by simp only [Store.KidsOK, hf, ha, Option.isSome_some, and_self]))
    fun _ _ _ hi => (mkApp_spec hs.wf hf ha hi).2.2

theorem mkConst_runs {s₀ : RState} {n us : Handle} {N : Name} {US : List Level}
    (hs : KOKL P env fe s₀) (hn : s₀.store.decodeN n = some N) (hus : s₀.store.decodeLs us = some US) :
    RunsA P env fe s₀ (Red.mkE (.const n us)) (fun st h => st.decodeE h = some (.const N US)) :=
  runs_mono (mkE_runs (v := .const n us) hs (by simp only [Store.KidsOK, hn, hus, Option.isSome_some, and_self]))
    fun _ _ _ hi => (mkConst_spec hs.wf hn hus hi).2.2

theorem mkProj_runs {s₀ : RState} {sn e : Handle} {i : Nat} {N : Name} {E : Expr}
    (hs : KOKL P env fe s₀) (hn : s₀.store.decodeN sn = some N) (he : s₀.store.decodeE e = some E) :
    RunsA P env fe s₀ (Red.mkE (.proj sn i e)) (fun st h => st.decodeE h = some (.proj N i E)) :=
  runs_mono (mkE_runs (v := .proj sn i e) hs (by simp only [Store.KidsOK, hn, he, Option.isSome_some, and_self]))
    fun _ _ _ hi => (mkProj_spec hs.wf hn he hi).2.2

theorem mkBVar_runs {s₀ : RState} {i : Nat} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.mkE (.bvar i)) (fun st h => st.decodeE h = some (.bvar i)) :=
  runs_mono (mkE_runs (v := .bvar i) hs trivial) fun _ _ _ hi => (mkBVar_spec hs.wf hi).2.2

theorem mkNatLit_runs {s₀ : RState} {n : Nat} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.mkE (.natLit n)) (fun st h => st.decodeE h = some (.lit (.natVal n))) :=
  runs_mono (mkE_runs (v := .natLit n) hs trivial) fun _ _ _ hi => (mkNatLit_spec hs.wf hi).2.2

/-! ## Names: interning and the read-only lookup -/

/-- `Red.internName` keeps `WF`, grows the store and answers a handle of the
name (the pattern of M4a's `internName_spec`). -/
theorem internName_grows :
    ∀ (N : Name) {st st' : Store} {h : Handle}, st.WF → Red.internName st N = some (h, st') →
      st'.WF ∧ Kept.Grows st st' ∧ st'.decodeN h = some N
  | .anonymous, st, st', h, hwf, hi => by
    simp only [Red.internName] at hi
    obtain ⟨wf', -, d'⟩ := mkNAnon_spec hwf hi
    exact ⟨wf', Kept.intern_grows (v := .n .anonymous) hwf trivial hi, d'⟩
  | .str p s, st, st', h, hwf, hi => by
    simp only [Red.internName, Option.bind_eq_bind, Option.bind_eq_some_iff] at hi
    obtain ⟨⟨hp, st₁⟩, hp₁, ⟨hs, st₂⟩, hs₂, hi⟩ := hi
    obtain ⟨wf₁, g₁, d₁⟩ := internName_grows p hwf hp₁
    obtain ⟨wf₂, x₂, d₂⟩ := internS_spec wf₁ hs₂
    have g₂ := Kept.intern_grows (v := .s s) wf₁ trivial hs₂
    have hk : st₂.KidsOK (.n (.str hp hs)) := by
      simp only [Store.KidsOK, decodeN_ext x₂ d₁, d₂, Option.isSome_some, and_self]
    obtain ⟨wf₃, -, d₃⟩ := mkNStr_spec wf₂ (decodeN_ext x₂ d₁) d₂ hi
    exact ⟨wf₃, g₁.trans (g₂.trans (Kept.intern_grows wf₂ hk hi)), d₃⟩
  | .num p k, st, st', h, hwf, hi => by
    simp only [Red.internName, Option.bind_eq_bind, Option.bind_eq_some_iff] at hi
    obtain ⟨⟨hp, st₁⟩, hp₁, hi⟩ := hi
    obtain ⟨wf₁, g₁, d₁⟩ := internName_grows p hwf hp₁
    have hk : st₁.KidsOK (.n (.num hp k)) := by
      simp only [Store.KidsOK, d₁, Option.isSome_some]
    obtain ⟨wf₂, -, d₂⟩ := mkNNum_spec wf₁ d₁ hi
    exact ⟨wf₂, g₁.trans (Kept.intern_grows wf₁ hk hi), d₂⟩

/-- `nameH`: a handle of the name. -/
theorem nameH_runs {s₀ : RState} {N : Name} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.nameH N) (fun st h => st.decodeN h = some N) := by
  intro r s' hr
  obtain ⟨st', hi, rfl⟩ := runW_ok.mp hr
  obtain ⟨wf', g, d⟩ := internName_grows N hs.wf hi
  exact ⟨hs.grow wf' g, g.ext, d⟩

/-- The read-only name lookup answers a handle of the name. -/
theorem lookupNameS_sound {st : Store} (hwf : st.WF) :
    ∀ {N : Name} {h : Handle}, Red.lookupNameS st N = some h → st.decodeN h = some N
  | .anonymous, h, hl => by
    simp only [Red.lookupNameS] at hl
    have hn := (hwf.index _ _).mp hl
    rw [decodeN_view_lt (viewN_of_node hn) (hwf.kids_lt hn)]
  | .str p x, h, hl => by
    simp only [Red.lookupNameS, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
    obtain ⟨hp, hlp, hx, hlx, hh⟩ := hl
    have dp := lookupNameS_sound hwf hlp
    have nx := (hwf.index _ _).mp hlx
    have nh := (hwf.index _ _).mp hh
    rw [decodeN_view_lt (viewN_of_node nh) (hwf.kids_lt nh)]
    simp only [dp, Store.decodeS, viewS_of_node nx, opt2]
  | .num p k, h, hl => by
    simp only [Red.lookupNameS, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
    obtain ⟨hp, hlp, hh⟩ := hl
    have dp := lookupNameS_sound hwf hlp
    have nh := (hwf.index _ _).mp hh
    rw [decodeN_view_lt (viewN_of_node nh) (hwf.kids_lt nh)]
    simp only [dp, Option.map_some]

/-- The read-only name lookup finds every name the store holds. -/
theorem lookupNameS_complete {st : Store} (hwf : st.WF) :
    ∀ {N : Name} {h : Handle}, st.decodeN h = some N → Red.lookupNameS st N = some h
  | .anonymous, h, hd => by
    have hv := decodeN_inv hd
    simp only [Red.lookupNameS]
    exact (hwf.index _ _).mpr (node?_of_viewN hv)
  | .str p x, h, hd => by
    obtain ⟨ph, xh, hv, -, -, dp, dx⟩ := decodeN_inv hd
    have lp := lookupNameS_complete hwf dp
    have hx : st.index[Node.s x]? = some xh := by
      apply (hwf.index _ _).mpr
      unfold Store.decodeS Store.viewS? at dx
      split at dx
      · rename_i w hn; cases dx; exact hn
      · cases dx
    simp only [Red.lookupNameS, lp, hx]
    exact (hwf.index _ _).mpr (node?_of_viewN hv)
  | .num p k, h, hd => by
    obtain ⟨ph, hv, -, dp⟩ := decodeN_inv hd
    have lp := lookupNameS_complete hwf dp
    simp only [Red.lookupNameS, lp]
    exact (hwf.index _ _).mpr (node?_of_viewN hv)

/-! ## The records' decodes -/

theorem mapM_mem_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ {y : β}, y ∈ l' → ∃ x ∈ l, f x = some y
  | [], l', h, y, hy => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; simp at hy
  | a :: l, l', h, y, hy => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp only [ha, hl, bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨x, hx, hfx⟩ := mapM_mem_some hl hy'
          exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem mapM_reverse_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l.reverse.mapM f = some l'.reverse
  | [], l', h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp only [ha, hl, bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        simp only [List.reverse_cons, List.mapM_append, mapM_reverse_some hl, List.mapM_cons,
          List.mapM_nil, ha, bind, Option.bind, pure]

theorem decCI_cv {st : Store} {c : CInfoH} {ci : ConstantInfo} (h : st.decCI c = some ci) :
    st.decCV c.cv = some ci.toConstantVal := by
  cases c <;> simp only [Store.decCI, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  all_goals first
    | (obtain ⟨cv, hcv, rfl⟩ := h; exact hcv)
    | (obtain ⟨cv, hcv, x, -, rfl⟩ := h; exact hcv)

/-- Every constant `env` finds has a name the store holds. -/
theorem find_handle {st : Store} {V : EnvV} (hV : EnvOKV st V env) {N : Name} {ci : ConstantInfo}
    (hf : env.find? N = some ci) : ∃ h, st.decodeN h = some N := by
  have hd := hV.decode
  simp only [EnvV.decode, EnvT.decode, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hd
  obtain ⟨benv, ⟨cs, hcs, ts, -, rfl⟩, os, hos, rfl⟩ := hd
  unfold Env.find? at hf
  have hmem := List.mem_of_find?_eq_some hf
  have hname : ci.name = N := by simpa using List.find?_some hf
  rcases List.mem_append.mp hmem with h1 | h1
  · obtain ⟨c, -, hc⟩ := mapM_mem_some hos h1
    exact ⟨c.cv.name, hname ▸ (decCV_inv (decCI_cv hc)).1⟩
  · obtain ⟨c, -, hc⟩ := mapM_mem_some hcs (List.mem_reverse.mp h1)
    exact ⟨c.cv.name, hname ▸ (decCV_inv (decCI_cv hc)).1⟩

/-- **`findD` is `env.find?`** under the view's invariant. -/
theorem findD_eq {st : Store} (hwf : st.WF) (hV : EnvOKV st fe env) : Red.findD st fe = env.find? := by
  funext N
  unfold Red.findD
  cases hl : Red.lookupNameS st N with
  | some h => exact hV.find h N (lookupNameS_sound hwf hl)
  | none =>
    cases hf : env.find? N with
    | none => rfl
    | some ci =>
      obtain ⟨h, hd⟩ := find_handle hV hf
      rw [lookupNameS_complete hwf hd] at hl
      cases hl

/-! ## Projection tables -/

theorem decPT_inv {st : Store} {t : ProjTableH} {tE : ProjTable} (h : st.decPT t = some tE) :
    st.decodeN t.structName = some tE.structName ∧ st.decNs t.levelParams = some tE.levelParams ∧
      t.numParams = tE.numParams ∧ st.decodeN t.ctor = some tE.ctor ∧
      t.numFields = tE.numFields := by
  simp only [Store.decPT, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, c, hc, x, -, rfl⟩ := h
  exact ⟨ha, hb, rfl, hc, rfl⟩

theorem find_decPT {st : Store} (hwf : st.WF) {T : Handle} {TN : Name} (hT : st.decodeN T = some TN) :
    ∀ {L : List ProjTableH} {LE : List ProjTable}, L.mapM st.decPT = some LE →
      (L.find? (·.structName == T)).bind st.decPT = LE.find? (·.structName == TN)
  | [], LE, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | t :: L, LE, h => by
    rw [List.mapM_cons] at h
    cases ht : st.decPT t with
    | none => simp [ht] at h
    | some tE =>
      cases hl : L.mapM st.decPT with
      | none => simp [ht, hl] at h
      | some LE' =>
        simp only [ht, hl, bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        have hb := beq_decodeN hwf (decPT_inv ht).1 hT
        simp only [List.find?_cons]
        rw [hb]
        cases (t.structName == T)
        · exact find_decPT hwf hT hl
        · simp [ht]

/-- **The view's table lookup by handle is `env.findTable?` of the decoded name**, and what it
finds decodes. -/
theorem findTableV_dec {st : Store} (hwf : st.WF) {V : EnvV} (hV : EnvOKV st V env) {T : Handle}
    {TN : Name} (hT : st.decodeN T = some TN) :
    (V.findTableV st T).bind st.decPT = env.findTable? TN ∧
      ∀ t, V.findTableV st T = some t → (st.decPT t).isSome := by
  have hd := hV.decode
  simp only [EnvV.decode, EnvT.decode, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hd
  obtain ⟨benv, ⟨cs, -, ts, hts, rfl⟩, os, -, henv⟩ := hd
  have hiso := findV_isSome_iff hV hT
  subst henv
  unfold EnvV.findTableV Env.findTable?
  rw [hiso]
  have hrev := mapM_reverse_some hts
  refine ⟨?_, ?_⟩
  · split
    · exact find_decPT hwf hT hrev
    · rfl
  · intro t ht
    split at ht
    · exact mapM_isSome_of_mem hrev (List.mem_of_find?_eq_some ht)
    · cases ht

/-- **`findTableD` is `env.findTable?`** under the view's invariant. -/
theorem findTableD_eq {st : Store} (hwf : st.WF) (hV : EnvOKV st fe env) :
    Red.findTableD st fe = env.findTable? := by
  funext N
  unfold Red.findTableD
  cases hl : Red.lookupNameS st N with
  | some h => exact (findTableV_dec hwf hV (lookupNameS_sound hwf hl)).1
  | none =>
    unfold Env.findTable?
    cases hf : env.find? N with
    | none => rfl
    | some ci =>
      obtain ⟨h, hd⟩ := find_handle hV hf
      rw [lookupNameS_complete hwf hd] at hl
      cases hl

/-- The view's projection lookup by handle against `env.findProj?`: the same entry, as far as the
`And` rescue reads it (constructor, parameter and field counts). -/
@[expose] def ProjRel (st : Store) : Option ProjEntryH → Option ProjEntry → Prop
  | none, none => True
  | some e, some eE => st.decodeN e.ctor = some eE.ctor ∧ e.numParams = eE.numParams ∧
      e.numFields = eE.numFields
  | _, _ => False

theorem findProjV_rel {st : Store} (hwf : st.WF) {V : EnvV} (hV : EnvOKV st V env) {T : Handle}
    {TN : Name} (hT : st.decodeN T = some TN) (i : Nat) :
    ProjRel st (V.findProjV st T i) (env.findProj? TN i) := by
  obtain ⟨h1, h2⟩ := findTableV_dec hwf hV hT
  unfold EnvV.findProjV Env.findProj?
  cases ht : V.findTableV st T with
  | none =>
    rw [ht] at h1
    simp only [Option.bind_none] at h1
    rw [← h1]; trivial
  | some t =>
    obtain ⟨tE, htE⟩ := Option.isSome_iff_exists.mp (h2 t ht)
    rw [ht] at h1
    simp only [Option.bind_some, htE] at h1
    rw [← h1]
    obtain ⟨-, -, hnp, hc, hnf⟩ := decPT_inv htE
    simp only
    rw [hnf]
    split
    · exact ⟨hc, hnp, hnf⟩
    · trivial

/-! ## The records found by handle -/

/-- The view's lookup and its decode, as one relation: what the dispatch reads. -/
theorem find_rel {s : RState} (hs : KOK P env fe s) {n : Handle} {N : Name}
    (hn : s.store.decodeN n = some N) :
    (fe.findV s.store n).bind s.store.decCI = env.find? N ∧
      ∀ c, fe.findV s.store n = some c → (s.store.decCI c).isSome :=
  ⟨hs.view.find n N hn, fun _ hc => findV_decCI_isSome hs.view hc⟩

theorem decCI_ctorInfo {st : Store} {v : CValH} {nP nF : Nat} {T : Handle} {ci : ConstantInfo}
    (h : st.decCI (.ctorInfo v nP nF T) = some ci) :
    ∃ cvE TN, st.decCV v = some cvE ∧ st.decodeN T = some TN ∧ ci = .ctorInfo cvE nP nF TN := by
  simp only [Store.decCI, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨cvE, h1, TN, h2, rfl⟩ := h
  exact ⟨cvE, TN, h1, h2, rfl⟩

theorem decCI_indInfo {st : Store} {v : CValH} {caps : IndCapsH} {ci : ConstantInfo}
    (h : st.decCI (.indInfo v caps) = some ci) :
    ∃ cvE capsE, st.decCV v = some cvE ∧ st.decCaps caps = some capsE ∧ ci = .indInfo cvE capsE := by
  simp only [Store.decCI, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨cvE, h1, capsE, h2, rfl⟩ := h
  exact ⟨cvE, capsE, h1, h2, rfl⟩

theorem decCI_recInfo {st : Store} {v : CValH} {mI rP : Nat} {isK : Bool} {rs : List RecRuleH}
    {ci : ConstantInfo} (h : st.decCI (.recInfo v mI rP isK rs) = some ci) :
    ∃ cvE rsE, st.decCV v = some cvE ∧ rs.mapM st.decRule = some rsE ∧
      ci = .recInfo cvE mI rP isK rsE := by
  simp only [Store.decCI, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨cvE, h1, rsE, h2, rfl⟩ := h
  exact ⟨cvE, rsE, h1, h2, rfl⟩

/-- A decoded record of constructor kind comes from a handle record of that kind. -/
theorem bind_decCI_ctorInfo {st : Store} {o : Option CInfoH} {cvE : ConstantVal} {nP nF : Nat}
    {TN : Name} (h : o.bind st.decCI = some (.ctorInfo cvE nP nF TN)) :
    ∃ v T, o = some (.ctorInfo v nP nF T) ∧ st.decCV v = some cvE ∧ st.decodeN T = some TN := by
  cases o with
  | none => cases h
  | some c =>
    simp only [Option.bind_some] at h
    cases c <;> simp only [Store.decCI, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      reduceCtorEq, and_false, exists_false] at h
    obtain ⟨cv', h1, T', h2, h3⟩ := h
    cases h3
    exact ⟨_, _, rfl, h1, h2⟩

theorem bind_decCI_indInfo {st : Store} {o : Option CInfoH} {cvE : ConstantVal} {capsE : IndCaps}
    (h : o.bind st.decCI = some (.indInfo cvE capsE)) :
    ∃ v caps, o = some (.indInfo v caps) ∧ st.decCV v = some cvE ∧ st.decCaps caps = some capsE := by
  cases o with
  | none => cases h
  | some c =>
    simp only [Option.bind_some] at h
    cases c <;> simp only [Store.decCI, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      reduceCtorEq, and_false, exists_false] at h
    obtain ⟨cv', h1, c', h2, h3⟩ := h
    cases h3
    exact ⟨_, _, rfl, h1, h2⟩

theorem bind_decCI_recInfo {st : Store} {o : Option CInfoH} {cvE : ConstantVal} {mI rP : Nat}
    {isK : Bool} {rsE : List RecRule}
    (h : o.bind st.decCI = some (.recInfo cvE mI rP isK rsE)) :
    ∃ v rs, o = some (.recInfo v mI rP isK rs) ∧ st.decCV v = some cvE ∧
      rs.mapM st.decRule = some rsE := by
  cases o with
  | none => cases h
  | some c =>
    simp only [Option.bind_some] at h
    cases c <;> simp only [Store.decCI, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      reduceCtorEq, and_false, exists_false] at h
    obtain ⟨cv', h1, rs', h2, h3⟩ := h
    cases h3
    exact ⟨_, _, rfl, h1, h2⟩

theorem decCaps_inv {st : Store} {c : IndCapsH} {cE : IndCaps} (h : st.decCaps c = some cE) :
    cE.eta = c.eta ∧ cE.nparams = c.nparams ∧ cE.nIdx = c.nIdx ∧ cE.neverZero = c.neverZero := by
  simp only [Store.decCaps, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨a, -, b, -, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem decRule_inv {st : Store} {r : RecRuleH} {rE : RecRule} (h : st.decRule r = some rE) :
    st.decodeN r.ctor = some rE.ctor ∧ r.nfields = rE.nfields ∧ st.decFire r.fire = some rE.fire ∧
      st.decodeE r.rhs = some rE.rhs := by
  simp only [Store.decRule, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
  exact ⟨ha, rfl, hb, hc⟩

/-! ## Interning a con-leche value -/

theorem internL_runs {s₀ : RState} {v : NodeL} (hs : KOKL P env fe s₀) (hk : s₀.store.KidsOK (.l v)) :
    RunsA P env fe s₀ (Red.runW (fun st => st.internL v))
      (fun st h => s₀.store.intern (.l v) = some (h, st)) :=
  intern_runs hs hk

theorem internLevel_runs : ∀ (u : Level) {s₀ : RState}, KOKL P env fe s₀ →
    RunsA P env fe s₀ (Red.internLevel u) (fun st h => st.decodeL h = some u)
  | .zero, s₀, hs => runs_mono (internL_runs (v := .zero) hs trivial)
      fun _ _ _ hi => (mkLZero_spec hs.wf hi).2.2
  | .succ u, s₀, hs => by
    refine runs_bind (internLevel_runs u hs) fun hu s₁ hs₁ _ hd₁ => ?_
    exact runs_mono (internL_runs (v := .succ hu) hs₁ (by simp only [Store.KidsOK, hd₁, Option.isSome_some]))
      fun _ _ _ hi => (mkLSucc_spec hs₁.wf hd₁ hi).2.2
  | .max u v, s₀, hs => by
    refine runs_bind (internLevel_runs u hs) fun hu s₁ hs₁ _ hd₁ => ?_
    refine runs_bind (internLevel_runs v hs₁) fun hv s₂ hs₂ hx₂ hd₂ => ?_
    have hd₁' := decodeL_ext hx₂ hd₁
    exact runs_mono (internL_runs (v := .max hu hv) hs₂
      (by simp only [Store.KidsOK, hd₁', hd₂, Option.isSome_some, and_self]))
      fun _ _ _ hi => (mkLMax_spec hs₂.wf hd₁' hd₂ hi).2.2
  | .imax u v, s₀, hs => by
    refine runs_bind (internLevel_runs u hs) fun hu s₁ hs₁ _ hd₁ => ?_
    refine runs_bind (internLevel_runs v hs₁) fun hv s₂ hs₂ hx₂ hd₂ => ?_
    have hd₁' := decodeL_ext hx₂ hd₁
    exact runs_mono (internL_runs (v := .imax hu hv) hs₂
      (by simp only [Store.KidsOK, hd₁', hd₂, Option.isSome_some, and_self]))
      fun _ _ _ hi => (mkLIMax_spec hs₂.wf hd₁' hd₂ hi).2.2
  | .param n, s₀, hs => by
    refine runs_bind (nameH_runs hs) fun hn s₁ hs₁ _ hd₁ => ?_
    exact runs_mono (internL_runs (v := .param hn) hs₁ (by simp only [Store.KidsOK, hd₁, Option.isSome_some]))
      fun _ _ _ hi => (mkLParam_spec hs₁.wf hd₁ hi).2.2

theorem internLevels_runs : ∀ (us : List Level) {s₀ : RState}, KOKL P env fe s₀ →
    RunsA P env fe s₀ (Red.internLevels us) (fun st hs => st.decLs hs = some us)
  | [], s₀, hs => runs_pure hs rfl
  | u :: us, s₀, hs => by
    refine runs_bind (internLevel_runs u hs) fun hu s₁ hs₁ _ hd₁ => ?_
    refine runs_bind (internLevels_runs us hs₁) fun hus s₂ hs₂ hx₂ hd₂ => ?_
    refine runs_pure hs₂ ?_
    simp only [Store.decLs, List.mapM_cons, decodeL_ext hx₂ hd₁]
    simp only [Store.decLs] at hd₂
    simp only [hd₂, bind, Option.bind, pure]

theorem decodeLList_of_decLs {st : Store} :
    ∀ {hs : List Handle} {us : List Level}, st.decLs hs = some us → st.decodeLList hs = some us
  | [], us, h => by
    simp only [Store.decLs, List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | a :: as, us, h => by
    simp only [Store.decLs, List.mapM_cons] at h
    cases ha : st.decodeL a with
    | none => simp [ha] at h
    | some A =>
      cases has : as.mapM st.decodeL with
      | none => simp [ha, has] at h
      | some As =>
        simp only [ha, has, bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        simp only [Store.decodeLList, ha, decodeLList_of_decLs (st := st) (hs := as) has, opt2]

theorem mkLs_runs {s₀ : RState} {hs : List Handle} {us : List Level} (h₀ : KOKL P env fe s₀)
    (hd : s₀.store.decLs hs = some us) :
    RunsA P env fe s₀ (Red.mkLs hs) (fun st h => st.decodeLs h = some us) := by
  have hl := decodeLList_of_decLs hd
  have hk : s₀.store.KidsOK (.ls hs) := by
    have h0 := decodeLList_isSome s₀.store hs
    rw [hl] at h0
    exact List.all_eq_true.mp h0.symm
  exact runs_mono (intern_runs (v := .ls hs) h₀ hk) fun _ _ _ hi => (internLs_spec h₀.wf hl hi).2.2

theorem internExpr_runs : ∀ (e : Expr) {s₀ : RState}, KOKL P env fe s₀ →
    RunsA P env fe s₀ (Red.internExpr e) (fun st h => st.decodeE h = some e)
  | .bvar i, s₀, hs => mkBVar_runs hs
  | .fvar i ty, s₀, hs => by
    rw [Red.internExpr]
    exact runs_throw
  | .sort u, s₀, hs => by
    refine runs_bind (internLevel_runs u hs) fun hu s₁ hs₁ _ hd₁ => ?_
    exact runs_mono (mkE_runs (v := .sort hu) hs₁ (by simp only [Store.KidsOK, hd₁, Option.isSome_some]))
      fun _ _ _ hi => (mkSort_spec hs₁.wf hd₁ hi).2.2
  | .const n us, s₀, hs => by
    refine runs_bind (nameH_runs hs) fun hn s₁ hs₁ _ hd₁ => ?_
    refine runs_bind (internLevels_runs us hs₁) fun hus s₂ hs₂ hx₂ hd₂ => ?_
    refine runs_bind (mkLs_runs hs₂ hd₂) fun hl s₃ hs₃ hx₃ hd₃ => ?_
    exact mkConst_runs hs₃ (decodeN_ext hx₃ (decodeN_ext hx₂ hd₁)) hd₃
  | .app f a, s₀, hs => by
    refine runs_bind (internExpr_runs f hs) fun hf s₁ hs₁ _ hd₁ => ?_
    refine runs_bind (internExpr_runs a hs₁) fun ha s₂ hs₂ hx₂ hd₂ => ?_
    exact mkApp_runs hs₂ (decodeE_ext hx₂ hd₁) hd₂
  | .lam ty b, s₀, hs => by
    refine runs_bind (internExpr_runs ty hs) fun ht s₁ hs₁ _ hd₁ => ?_
    refine runs_bind (internExpr_runs b hs₁) fun hb s₂ hs₂ hx₂ hd₂ => ?_
    have hd₁' := decodeE_ext hx₂ hd₁
    exact runs_mono (mkE_runs (v := .lam ht hb) hs₂
      (by simp only [Store.KidsOK, hd₁', hd₂, Option.isSome_some, and_self]))
      fun _ _ _ hi => (mkLam_spec hs₂.wf hd₁' hd₂ hi).2.2
  | .forallE ty b, s₀, hs => by
    refine runs_bind (internExpr_runs ty hs) fun ht s₁ hs₁ _ hd₁ => ?_
    refine runs_bind (internExpr_runs b hs₁) fun hb s₂ hs₂ hx₂ hd₂ => ?_
    have hd₁' := decodeE_ext hx₂ hd₁
    exact runs_mono (mkE_runs (v := .forallE ht hb) hs₂
      (by simp only [Store.KidsOK, hd₁', hd₂, Option.isSome_some, and_self]))
      fun _ _ _ hi => (mkForallE_spec hs₂.wf hd₁' hd₂ hi).2.2
  | .letE ty v b, s₀, hs => by
    refine runs_bind (internExpr_runs ty hs) fun ht s₁ hs₁ _ hd₁ => ?_
    refine runs_bind (internExpr_runs v hs₁) fun hv s₂ hs₂ hx₂ hd₂ => ?_
    refine runs_bind (internExpr_runs b hs₂) fun hb s₃ hs₃ hx₃ hd₃ => ?_
    have hd₁' := decodeE_ext hx₃ (decodeE_ext hx₂ hd₁)
    have hd₂' := decodeE_ext hx₃ hd₂
    exact runs_mono (mkE_runs (v := .letE ht hv hb) hs₃
      (by simp only [Store.KidsOK, hd₁', hd₂', hd₃, Option.isSome_some, and_self]))
      fun _ _ _ hi => (mkLetE_spec hs₃.wf hd₁' hd₂' hd₃ hi).2.2
  | .lit (.natVal v), s₀, hs => mkNatLit_runs hs
  | .lit (.strVal x), s₀, hs => by
    refine runs_bind (intern_runs (v := .s x) hs trivial) fun hx s₁ hs₁ _ hi₁ => ?_
    have hd₁ := (internS_spec hs.wf hi₁).2.2
    exact runs_mono (mkE_runs (v := .strLit hx) hs₁ (kidsOK_strLit hs₁.wf hd₁))
      fun _ _ _ hi => (mkStrLit_spec hs₁.wf hd₁ hi).2.2
  | .lit (.byteArrayVal b), s₀, hs => by
    refine runs_bind (Q := fun st h => st.decodeB h = some b)
      (runs_mono (intern_runs (v := bytesNode b) hs (kidsOK_bytes _ b))
        fun _ _ _ hi => (internB_spec hs.wf hi).2.2) fun hx s₁ hs₁ _ hd₁ => ?_
    exact runs_mono (mkE_runs (v := .strLit (hx + byteMark)) hs₁ (kidsOK_byteLit hd₁))
      fun _ _ _ hi => (mkByteLit_spec hs₁.wf hd₁ hi).2.2
  | .proj sn i e, s₀, hs => by
    refine runs_bind (nameH_runs hs) fun hn s₁ hs₁ _ hd₁ => ?_
    refine runs_bind (internExpr_runs e hs₁) fun he s₂ hs₂ hx₂ hd₂ => ?_
    exact mkProj_runs hs₂ (decodeN_ext hx₂ hd₁) hd₂

theorem internExprs_runs : ∀ (es : List Expr) {s₀ : RState}, KOKL P env fe s₀ →
    RunsA P env fe s₀ (Red.internExprs es) (fun st hs => st.decEs hs = some es)
  | [], s₀, hs => runs_pure hs rfl
  | e :: es, s₀, hs => by
    refine runs_bind (internExpr_runs e hs) fun he s₁ hs₁ _ hd₁ => ?_
    refine runs_bind (internExprs_runs es hs₁) fun hes s₂ hs₂ hx₂ hd₂ => ?_
    exact runs_pure hs₂ (decEs_cons.mpr ⟨e, es, rfl, decodeE_ext hx₂ hd₁, hd₂⟩)

/-! ## Decoding in the monad -/

theorem decE_read {h : Handle} {s₀ : RState} :
    ∀ a s₁, Red.decE h s₀ = .ok (a, s₁) → s₁ = s₀ ∧ s₀.store.decodeE h = some a := readS_read

theorem decL_read {h : Handle} {s₀ : RState} :
    ∀ a s₁, Red.decL h s₀ = .ok (a, s₁) → s₁ = s₀ ∧ s₀.store.decodeL h = some a := readS_read

theorem decEs_read {hs : List Handle} {s₀ : RState} :
    ∀ a s₁, Red.decEs hs s₀ = .ok (a, s₁) → s₁ = s₀ ∧ s₀.store.decEs hs = some a := readS_read

theorem decLs_read {hs : List Handle} {s₀ : RState} :
    ∀ a s₁, Red.decLs hs s₀ = .ok (a, s₁) → s₁ = s₀ ∧ s₀.store.decLs hs = some a := readS_read

theorem decNs_read {hs : List Handle} {s₀ : RState} :
    ∀ a s₁, Red.decNs hs s₀ = .ok (a, s₁) → s₁ = s₀ ∧ s₀.store.decNs hs = some a := readS_read

theorem decCV_read {cv : CValH} {s₀ : RState} :
    ∀ a s₁, Red.decCV cv s₀ = .ok (a, s₁) → s₁ = s₀ ∧ s₀.store.decCV cv = some a := readS_read

/-! ## The decode-based term and level operations -/

/-- `fabGuardD`: con-leche's fabrication guard on the decodes, in `majorToCtor`'s form. -/
theorem fabGuardD_runs {s₀ : RState} {d : Nat} {fab major : Handle} {fabE majorE : Expr}
    (hs : KOKL P env fe s₀) (hf : s₀.store.decodeE fab = some fabE) (hw : Expr.WScoped d fabE)
    (hm : s₀.store.decodeE major = some majorE) :
    RunsA P env fe s₀ (Red.fabGuardD d fab major)
      (fun _ b => b = (fabE.wscopedB d && fabE.looseBVarsBounded 0 &&
        Cached.leafGuardP fabE majorE)) := by
  unfold Red.fabGuardD
  split
  · exact runs_throw
  rename_i hd
  have hd29 : d ≤ 2 ^ 29 := Nat.le_of_not_lt hd
  refine runs_read readS_read fun w hb0 => ?_
  rw [wscopedBW_true hs.wf fabE d fab hd29 hf hw, ← hw.to_wscopedB] at hb0
  cases hb0
  refine runs_read decE_read fun a ha => ?_
  refine runs_read decE_read fun b hb => ?_
  rw [hf] at ha; rw [hm] at hb
  cases ha; cases hb
  exact runs_pure hs (by rw [Cached.leafGuard_eq])

/-- `notProofFastD`: con-leche's `notProofFast` at the view's environment. -/
theorem notProofFastD_runs {s₀ : RState} {m : Handle} {mE : Expr} (hs : KOKL P env fe s₀)
    (hm : s₀.store.decodeE m = some mE) :
    RunsA P env fe s₀ (Red.notProofFastD fe m)
      (fun _ b => b = notProofFast env.find? env.findTable? mE) := by
  unfold Red.notProofFastD
  refine runs_read decE_read fun a ha => ?_
  rw [hm] at ha; cases ha
  refine runs_read get_read fun g hg => ?_
  subst hg
  exact runs_pure hs (by rw [findD_eq hs.wf hs.view, findTableD_eq hs.wf hs.view])

/-- `isProofFastD`: con-leche's `isProofFast` at the view's environment. -/
theorem isProofFastD_runs {s₀ : RState} {m : Handle} {mE : Expr} (hs : KOKL P env fe s₀)
    (hm : s₀.store.decodeE m = some mE) :
    RunsA P env fe s₀ (Red.isProofFastD fe m)
      (fun _ b => b = isProofFast env.find? env.findTable? mE) := by
  unfold Red.isProofFastD
  refine runs_read decE_read fun a ha => ?_
  rw [hm] at ha; cases ha
  refine runs_read get_read fun g hg => ?_
  subst hg
  exact runs_pure hs (by rw [findD_eq hs.wf hs.view, findTableD_eq hs.wf hs.view])

/-- `formerNeverZeroD`: con-leche's `formerNeverZero` of the decodes. -/
theorem formerNeverZeroD_runs {s₀ : RState} {cvT : CValH} {us : List Handle} {cvTE : ConstantVal}
    {usL : List Level} (hs : KOKL P env fe s₀) (hcv : s₀.store.decCV cvT = some cvTE)
    (hus : s₀.store.decLs us = some usL) :
    RunsA P env fe s₀ (Red.formerNeverZeroD cvT us) (fun _ b => b = formerNeverZero cvTE usL) := by
  unfold Red.formerNeverZeroD
  refine runs_read decCV_read fun a ha => ?_
  refine runs_read decLs_read fun b hb => ?_
  rw [hcv] at ha; rw [hus] at hb
  cases ha; cases hb
  exact runs_pure hs rfl

/-- `zeronessNeverD`: con-leche's never-zero test of the decode. -/
theorem zeronessNeverD_runs {s₀ : RState} {u : Handle} {uL : Level} (hs : KOKL P env fe s₀)
    (hu : s₀.store.decodeL u = some uL) :
    RunsA P env fe s₀ (Red.zeronessNeverD u) (fun _ b => b = (Level.zeronessOf uL).isNever) := by
  unfold Red.zeronessNeverD
  refine runs_read decL_read fun a ha => ?_
  rw [hu] at ha; cases ha
  exact runs_pure hs rfl

/-! ## Head shapes: a node's kind is its decode's kind -/

theorem not_const_of_view {st : Store} {h : Handle} {nv : NodeE} {E : Expr}
    (hv : st.viewE? h = some nv) (hne : ∀ c us, nv = .const c us → False)
    (hd : st.decodeE h = some E) : ∀ N US, E ≠ .const N US := by
  rintro N US rfl
  obtain ⟨nh, ush, hv', -⟩ := decodeE_const_inv hd
  rw [hv] at hv'; cases hv'
  exact hne _ _ rfl

theorem not_app_of_view {st : Store} {h : Handle} {nv : NodeE} {E : Expr}
    (hv : st.viewE? h = some nv) (hne : ∀ f a, nv = .app f a → False)
    (hd : st.decodeE h = some E) : ∀ F A, E ≠ .app F A := by
  rintro F A rfl
  obtain ⟨f, a, hv', -⟩ := decodeE_app_inv hd
  rw [hv] at hv'; cases hv'
  exact hne _ _ rfl

theorem not_natLit_of_view {st : Store} {h : Handle} {nv : NodeE} {E : Expr}
    (hv : st.viewE? h = some nv) (hne : ∀ n, nv = .natLit n → False)
    (hd : st.decodeE h = some E) : ∀ n, E ≠ .lit (.natVal n) := by
  rintro n rfl
  have hv' := decodeE_natLit_inv hd
  rw [hv] at hv'; cases hv'
  exact hne _ rfl

/-! ## `Expr.mkAppN` on handles -/

theorem mkAppN_runs : ∀ (as : List Handle) {s₀ : RState} {f : Handle} {F : Expr} {AS : List Expr},
    KOKL P env fe s₀ → s₀.store.decodeE f = some F → s₀.store.decEs as = some AS →
    RunsA P env fe s₀ (Red.mkAppN f as) (fun st h => st.decodeE h = some (Expr.mkAppN F AS))
  | [], s₀, f, F, AS, hs, hf, ha => by
    rw [decEs_nil.mp ha]
    exact runs_pure hs hf
  | a :: as, s₀, f, F, AS, hs, hf, ha => by
    obtain ⟨A, AS', rfl, hA, hAS⟩ := decEs_cons.mp ha
    refine runs_bind (mkApp_runs hs hf hA) fun g s₁ hs₁ hx₁ hd₁ => ?_
    exact (mkAppN_runs (F := .app F A) as hs₁ hd₁ (decEs_ext hx₁ hAS) :)

/-! ## The classified major -/

end IP

/-- **What a classified major claims**: the view's term decodes to `vE`, well scoped at `d`; a `.ctor` view's term is headed by the
named constructor, stored with that record (every handle field decoded); a `.stuck` view's term is
headed by no stored constructor. -/
@[expose] def MVSim (env : Env) (d : Nat) (st : Store) (v : MajorViewH) (vE : Expr) : Prop :=
  st.decodeE v.expr = some vE ∧ Expr.WScoped d vE ∧
  match v with
  | .ctor _ cj usj cvj nP nF induct => ∃ cjN usjL cvjE inductN,
      st.decodeN cj = some cjN ∧ st.decodeLs usj = some usjL ∧ vE.getAppFn = .const cjN usjL ∧
      st.decCV cvj = some cvjE ∧ st.decodeN induct = some inductN ∧
      env.find? cjN = some (.ctorInfo cvjE nP nF inductN)
  | .stuck _ => isCtorApp env vE = false

namespace IP

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH}

theorem MVSim.ext {d : Nat} {st st' : Store} (hx : st.Ext st') {v : MajorViewH} {vE : Expr}
    (h : MVSim env d st v vE) : MVSim env d st' v vE := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨decodeE_ext hx h1, h2, ?_⟩
  cases v with
  | ctor e cj usj cvj nP nF induct =>
    obtain ⟨a, b, c, e', ha, hb, hc, hd, he, hf⟩ := h3
    exact ⟨a, b, c, e', decodeN_ext hx ha, decodeLs_ext hx hb, hc, decCV_ext hx hd,
      decodeN_ext hx he, hf⟩
  | stuck e => exact h3

/-- A view's flag is the spec's constructor-application test of its term. -/
theorem MVSim.isCtor {d : Nat} {st : Store} {v : MajorViewH} {vE : Expr} (h : MVSim env d st v vE) :
    v.isCtor = isCtorApp env vE := by
  obtain ⟨-, -, h3⟩ := h
  cases v with
  | ctor e cj usj cvj nP nF induct =>
    obtain ⟨a, b, c, e', -, -, hc, -, -, hf⟩ := h3
    simp only [MajorViewH.isCtor, isCtorApp, hc, hf]
  | stuck e => exact h3.symm

/-- `ctorViewH`: the classification of the major. -/
theorem ctorViewH_runs {s₀ : RState} {d : Nat} {e : Handle} {E : Expr} (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE e = some E) (hw : Expr.WScoped d E) :
    RunsA P env fe s₀ (ctorViewH fe e) (fun st v => MVSim env d st v E ∧ v.expr = e) := by
  unfold ctorViewH
  refine runs_read appFn_read fun f hf => ?_
  have hfd := appFnS_decode he hf
  refine runs_read view_read fun nv hnv => ?_
  split
  · rename_i cj usj
    obtain ⟨N, US, hEq, hN, hUS⟩ := decodeE_const_of_view hnv hfd
    refine runs_read findC_read fun o ho => ?_
    subst ho
    obtain ⟨hrel, hiso⟩ := find_rel hs.toKOK hN
    split
    · rename_i cvj nP nF induct heq
      obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hiso _ heq)
      obtain ⟨cvE, TN, h1, h2, rfl⟩ := decCI_ctorInfo hci
      rw [heq, Option.bind_some, hci] at hrel
      exact runs_pure hs ⟨⟨he, hw, N, US, cvE, TN, hN, hUS, hEq, h1, h2, hrel.symm⟩, rfl⟩
    · rename_i hne
      refine runs_pure hs ⟨⟨he, hw, ?_⟩, rfl⟩
      show isCtorApp env E = false
      unfold isCtorApp
      rw [hEq]
      simp only
      split
      · rename_i cvE nP nF TN hf2
        rw [← hrel] at hf2
        obtain ⟨v, T, ho, -, -⟩ := bind_decCI_ctorInfo hf2
        exact absurd ho (hne v nP nF T)
      · rfl
  · rename_i hne
    refine runs_pure hs ⟨⟨he, hw, ?_⟩, rfl⟩
    show isCtorApp env E = false
    unfold isCtorApp
    split
    · rename_i c us hc
      exact absurd hc (not_const_of_view hnv hne hfd c us)
    · rfl

/-! ## Small readers on handles -/

theorem isNatSuccAppH_runs {s₀ : RState} {e : Handle} {E : Expr} (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE e = some E) :
    RunsA P env fe s₀ (isNatSuccAppH e) (fun _ b => b = E.isNatSuccApp) := by
  unfold isNatSuccAppH
  refine runs_read view_read fun nv hnv => ?_
  split
  · rename_i f a
    obtain ⟨F, A, rfl, hF, -⟩ := decodeE_app_of_view hnv he
    refine runs_read view_read fun nf hnf => ?_
    split
    · rename_i c us
      obtain ⟨N, US, rfl, hN, hUS⟩ := decodeE_const_of_view hnf hF
      refine runs_read lsLen_read fun n hn => ?_
      have hlen : n = US.length := by
        rw [lsLen_spec hUS] at hn; exact (Option.some.inj hn).symm
      split
      · rename_i h0
        have hUS0 : US = [] := List.eq_nil_of_length_eq_zero (hlen ▸ h0)
        subst hUS0
        refine runs_bind (nameH_runs hs) fun hsucc s₁ hs₁ hx₁ hd₁ => ?_
        exact runs_pure hs₁ (by
          rw [← beq_decodeN hs₁.wf (decodeN_ext hx₁ hN) hd₁]; rfl)
      · rename_i h0
        refine runs_pure hs ?_
        cases US with
        | nil => exact absurd hlen h0
        | cons _ _ => rfl
    · rename_i hne
      refine runs_pure hs ?_
      cases F with
      | const N US => exact absurd rfl (not_const_of_view hnf hne hF N US)
      | _ => rfl
  · rename_i hne
    refine runs_pure hs ?_
    cases E with
    | app F A => exact absurd rfl (not_app_of_view hnv hne he F A)
    | _ => rfl

/-- The family of a constructor, on handles against con-leche's: absent together, or both
records decoding. -/
@[expose] def CFRel (st : Store) : Option (CValH × IndCapsH) → Option (ConstantVal × IndCaps) → Prop
  | none, none => True
  | some (cvT, caps), some (cvTE, capsE) => st.decCV cvT = some cvTE ∧ st.decCaps caps = some capsE
  | _, _ => False

theorem ctorFamilyH_runs {s₀ : RState} {T : Handle} {TN : Name} (hs : KOKL P env fe s₀)
    (hT : s₀.store.decodeN T = some TN) :
    RunsA P env fe s₀ (ctorFamilyH fe T) (fun st o => CFRel st o (ctorFamily env.find? TN)) := by
  unfold ctorFamilyH ctorFamily
  refine runs_read findC_read fun o ho => ?_
  subst ho
  obtain ⟨hrel, hiso⟩ := find_rel hs.toKOK hT
  split
  · rename_i cvT caps heq
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hiso _ heq)
    obtain ⟨cvE, capsE, h1, h2, rfl⟩ := decCI_indInfo hci
    rw [heq, Option.bind_some, hci] at hrel
    rw [← hrel]
    exact runs_pure hs ⟨h1, h2⟩
  · rename_i hne
    refine runs_pure hs ?_
    split
    · rename_i cvE capsE hf2
      rw [← hrel] at hf2
      obtain ⟨v, c, ho, -, -⟩ := bind_decCI_indInfo hf2
      exact absurd ho (hne v c)
    · trivial

theorem rulesNeverZeroH_runs {s₀ : RState} {rules : List RecRuleH} {rulesE : List RecRule}
    (hs : KOKL P env fe s₀) (hr : rules.mapM s₀.store.decRule = some rulesE) :
    RunsA P env fe s₀ (rulesNeverZeroH fe rules) (fun _ b => b = rulesNeverZero env.find? rulesE) := by
  cases rules with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at hr
    subst hr
    exact runs_pure hs rfl
  | cons rl rest =>
    rw [List.mapM_cons] at hr
    cases h1 : s₀.store.decRule rl with
    | none => simp [h1] at hr
    | some rlE =>
      cases h2 : rest.mapM s₀.store.decRule with
      | none => simp [h1, h2] at hr
      | some restE =>
        simp only [h1, h2, bind, Option.bind, pure, Option.some.injEq] at hr
        subst hr
        obtain ⟨hc, -, -, -⟩ := decRule_inv h1
        unfold rulesNeverZeroH
        simp only [rulesNeverZero]
        refine runs_read findC_read fun o ho => ?_
        subst ho
        obtain ⟨hrel, hiso⟩ := find_rel hs.toKOK hc
        split
        · rename_i cvj nP nF T heq
          obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hiso _ heq)
          obtain ⟨cvE, TN, -, hTN, rfl⟩ := decCI_ctorInfo hci
          rw [heq, Option.bind_some, hci] at hrel
          rw [← hrel]
          simp only
          refine runs_bind (ctorFamilyH_runs hs hTN) fun o s₁ hs₁ _ hq => ?_
          revert hq
          cases o with
          | none =>
            intro hq
            cases hcf : ctorFamily env.find? TN with
            | none => exact runs_pure hs₁ rfl
            | some _ => rw [hcf] at hq; exact hq.elim
          | some p =>
            obtain ⟨cvT, caps⟩ := p
            intro hq
            cases hcf : ctorFamily env.find? TN with
            | none => rw [hcf] at hq; exact hq.elim
            | some pE =>
              obtain ⟨cvTE, capsE⟩ := pE
              rw [hcf] at hq
              exact runs_pure hs₁ (decCaps_inv hq.2).2.2.2.symm
        · rename_i hne
          refine runs_pure hs ?_
          split
          · rename_i cvE nP nF TN hf2
            rw [← hrel] at hf2
            obtain ⟨v, T, ho, -, -⟩ := bind_decCI_ctorInfo hf2
            exact absurd ho (hne v nP nF T)
          · rfl

/-- `etaRescueTableH` against `etaRescueTable?`: the same table, or none on both sides. -/
theorem etaRescueTableH_rel {st : Store} (hwf : st.WF) {tbl? : Option ProjTableH}
    {tblE? : Option ProjTable} {ctor : Handle} {ctorN : Name} {cvj cvT : CValH}
    {cvjE cvTE : ConstantVal} {caps : IndCapsH} {capsE : IndCaps}
    (ht : tbl?.bind st.decPT = tblE?) (ht' : ∀ t, tbl? = some t → (st.decPT t).isSome)
    (hc : st.decodeN ctor = some ctorN) (hj : st.decCV cvj = some cvjE)
    (hT : st.decCV cvT = some cvTE) (hcaps : st.decCaps caps = some capsE) :
    (etaRescueTableH tbl? ctor cvj cvT caps).bind st.decPT =
      etaRescueTable? tblE? ctorN cvjE cvTE capsE ∧
    ∀ t, etaRescueTableH tbl? ctor cvj cvT caps = some t → (st.decPT t).isSome := by
  subst ht
  unfold etaRescueTableH etaRescueTable?
  cases htb : tbl? with
  | none => exact ⟨rfl, fun _ h => by cases h⟩
  | some t =>
    obtain ⟨tE, htE⟩ := Option.isSome_iff_exists.mp (ht' t htb)
    simp only [Option.bind_some, htE]
    obtain ⟨-, -, -, htc, -⟩ := decPT_inv htE
    have e1 := beq_decodeN hwf htc hc
    have e2 := beq_decNs hwf (decCV_inv hj).2.1 (decCV_inv hT).2.1
    have e4 := (decCaps_inv hcaps).1
    have : (capsE.eta && tE.ctor == ctorN && cvjE.levelParams == cvTE.levelParams) =
        (caps.eta && t.ctor == ctor && cvj.lps == cvT.lps) := by
      rw [e1, e2, e4]
    rw [this]
    split
    · exact ⟨by simp only [Option.bind_some, htE], fun _ h => by
        cases h; exact (Option.isSome_iff_exists.mpr ⟨tE, htE⟩)⟩
    · exact ⟨rfl, fun _ h => by cases h⟩

/-! ## Spines and ranges -/

theorem projNodesH_runs {T b : Handle} {TN : Name} {B : Expr} :
    ∀ (is : List Nat) {s₀ : RState}, KOKL P env fe s₀ → s₀.store.decodeN T = some TN →
      s₀.store.decodeE b = some B →
      RunsA P env fe s₀ (projNodesH T b is) (fun st hs => st.decEs hs = some (is.map fun i => .proj TN i B))
  | [], s₀, hs, _, _ => runs_pure hs rfl
  | i :: rest, s₀, hs, hT, hb => by
    unfold projNodesH
    refine runs_bind (mkProj_runs (i := i) hs hT hb) fun r s₁ hs₁ hx₁ hd₁ => ?_
    refine runs_bind (projNodesH_runs rest hs₁ (decodeN_ext hx₁ hT) (decodeE_ext hx₁ hb))
      fun rs s₂ hs₂ hx₂ hd₂ => ?_
    exact runs_pure hs₂ (decEs_cons.mpr ⟨_, _, rfl, decodeE_ext hx₂ hd₁, hd₂⟩)

/-- A pointwise decode, at one index. -/
theorem DecL_get {st : Store} {hs : List Handle} {es : List Expr} (h : DecL st hs es) {i : Nat}
    (hi : i < hs.length) : ∃ hE : i < es.length, st.decodeE hs[i] = some es[i] := by
  have hl : hs.length = es.length := by simpa using congrArg List.length h
  refine ⟨hl ▸ hi, ?_⟩
  have := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi),
    Option.map_some, Option.some.injEq] at this
  exact this

theorem DecL_length {st : Store} {hs : List Handle} {es : List Expr} (h : DecL st hs es) :
    hs.length = es.length := by simpa using congrArg List.length h

/-- `spineArgH`: the argument at `i`, `bvar 0` past the end (con-leche `spineArg`). -/
theorem spineArgH_runs {s₀ : RState} {args : Array Handle} {argsE : List Expr} {i : Nat}
    (hs : KOKL P env fe s₀) (ha : DecL s₀.store args.toList argsE) :
    RunsA P env fe s₀ (spineArgH args i)
      (fun st h => st.decodeE h = some (argsE.getD i (.bvar 0))) := by
  unfold spineArgH
  have hlen : args.size = argsE.length := by simpa using DecL_length ha
  split
  · rename_i hi
    obtain ⟨hE, h1⟩ := DecL_get ha (i := i) (by simpa using hi)
    refine runs_pure hs ?_
    rw [Array.getElem_toList] at h1
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hE]
    rfl
  · rename_i hi
    refine runs_mono (mkBVar_runs hs) fun _ _ _ h => ?_
    rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by lia)]
    rfl

/-- `paramLs`: the handles of `Level.param p` for each name. -/
theorem paramLs_runs : ∀ (ps : List Handle) {s₀ : RState} {psN : List Name}, KOKL P env fe s₀ →
    s₀.store.decNs ps = some psN →
    RunsA P env fe s₀ (paramLs ps) (fun st hs => st.decLs hs = some (psN.map Level.param))
  | [], s₀, psN, hs, hp => by
    simp only [Store.decNs, List.mapM_nil, pure, Option.some.injEq] at hp
    subst hp
    exact runs_pure hs rfl
  | p :: ps, s₀, psN, hs, hp => by
    simp only [Store.decNs, List.mapM_cons] at hp
    cases h1 : s₀.store.decodeN p with
    | none => simp [h1] at hp
    | some pN =>
      cases h2 : ps.mapM s₀.store.decodeN with
      | none => simp [h1, h2] at hp
      | some psN' =>
        simp only [h1, h2, bind, Option.bind, pure, Option.some.injEq] at hp
        subst hp
        unfold paramLs
        refine runs_bind (internL_runs (v := .param p) hs (by simp only [Store.KidsOK, h1, Option.isSome_some]))
          fun h s₁ hs₁ hx₁ hi₁ => ?_
        have hd₁ := (mkLParam_spec hs.wf h1 hi₁).2.2
        refine runs_bind (paramLs_runs ps hs₁ (decNs_ext hx₁ h2)) fun hs' s₂ hs₂ hx₂ hd₂ => ?_
        refine runs_pure hs₂ ?_
        simp only [List.map_cons, Store.decLs, List.mapM_cons, decodeL_ext hx₂ hd₁]
        simp only [Store.decLs] at hd₂
        simp only [hd₂, bind, Option.bind, pure]

/-! ## The literal flags and the literal conversions -/

theorem findName_runs {s₀ : RState} {N : Name} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.findName fe N) (fun _ o => o.isSome = (env.find? N).isSome) := by
  unfold Red.findName
  refine runs_bind (nameH_runs hs) fun h s₁ hs₁ _ hd₁ => ?_
  exact runs_last hs₁ findC_read fun o ho => by subst ho; exact findV_isSome_iff hs₁.view hd₁

/-- `Red.natLitH`: con-leche's `natLitStored` at the view's environment. -/
theorem natLitH_runs {s₀ : RState} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.natLitH fe) (fun _ b => b = natLitStored env) := by
  unfold Red.natLitH
  refine runs_bind (findName_runs hs) fun a s₁ hs₁ _ ha => ?_
  refine runs_bind (findName_runs hs₁) fun b s₂ hs₂ _ hb => ?_
  refine runs_bind (findName_runs hs₂) fun c s₃ hs₃ _ hc => ?_
  exact runs_pure hs₃ (by rw [ha, hb, hc]; rfl)

theorem lsNil_runs {s₀ : RState} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ Red.lsNil (fun st h => st.decodeLs h = some []) :=
  mkLs_runs hs rfl

theorem const0_runs {s₀ : RState} {N : Name} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.const0 N) (fun st h => st.decodeE h = some (.const N [])) := by
  unfold Red.const0
  refine runs_bind (nameH_runs hs) fun n s₁ hs₁ _ hd₁ => ?_
  refine runs_bind (lsNil_runs hs₁) fun l s₂ hs₂ hx₂ hd₂ => ?_
  exact mkConst_runs hs₂ (decodeN_ext hx₂ hd₁) hd₂

theorem constZ_runs {s₀ : RState} {N : Name} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.constZ N) (fun st h => st.decodeE h = some (.const N [.zero])) := by
  unfold Red.constZ
  refine runs_bind (internL_runs (v := .zero) hs trivial) fun z s₁ hs₁ _ hi₁ => ?_
  have hz := (mkLZero_spec hs.wf hi₁).2.2
  refine runs_bind (nameH_runs hs₁) fun n s₂ hs₂ hx₂ hd₂ => ?_
  refine runs_bind (mkLs_runs (hs := [z]) (us := [.zero]) hs₂
    (by simp only [Store.decLs, List.mapM_cons, List.mapM_nil, decodeL_ext hx₂ hz, bind,
      Option.bind, pure])) fun l s₃ hs₃ hx₃ hd₃ => ?_
  exact mkConst_runs hs₃ (decodeN_ext hx₃ hd₂) hd₃

/-- `natLitToCtor`: con-leche's `natLitToConstructor`. -/
theorem natLitToCtor_runs {s₀ : RState} {n : Nat} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.natLitToCtor n) (fun st h => st.decodeE h = some (natLitToConstructor n)) := by
  cases n with
  | zero => exact const0_runs hs
  | succ k =>
    unfold Red.natLitToCtor
    refine runs_bind (const0_runs hs) fun c s₁ hs₁ _ hd₁ => ?_
    refine runs_bind (mkNatLit_runs hs₁) fun l s₂ hs₂ hx₂ hd₂ => ?_
    exact mkApp_runs hs₂ (decodeE_ext hx₂ hd₁) hd₂

theorem hasFvar_natLitToConstructor (n : Nat) : (natLitToConstructor n).hasFvar = false := by
  cases n <;> rfl

/-! ### The way back from a long number's constructor form -/

/-- A literal is its own head normal form, in one round. -/
theorem whnf_natLit (eager : Bool) (env : Env) (d k : Nat) : whnf .verified eager env d (.lit (.natVal k)) = .ok (.lit (.natVal k)) := by
  have h1 : RoundBudget.loopAt .verified eager env 1 d (.lit (.natVal k)) = .ok (.lit (.natVal k)) := by
    unfold RoundBudget.loopAt whnfLoop whnfStep
    rw [show (pureFns .verified eager env).whnfCore false d (.lit (.natVal k)) = .ok (.lit (.natVal k)) from by rw [whnfCore_def, whnfCore_unfold]; rfl]
    rfl
  have hf : 1 ≤ whnfLoopFuel := by unfold whnfLoopFuel; decide
  rw [whnf_unfold]; exact RoundBudget.loop_mono hf h1

/-- **The head normal form of `Nat.succ` on a literal is the next literal**, in one round, where the literals' names are stored and no recursor has the name
`Nat.succ`. -/
theorem loop_succLit {eager : Bool} {env : Env} (hrec : RecFree env) (hl : natLitStored env = true) (d k : Nat) :
    RoundBudget.loopAt .verified eager env 1 d (.app (.const natSuccName []) (.lit (.natVal k))) = .ok (.lit (.natVal (k + 1))) := by
  have h0 : (pureFns .verified eager env).whnfCore false d (.app (.const natSuccName []) (.lit (.natVal k))) = .ok (.app (.const natSuccName []) (.lit (.natVal k))) :=
    Hand.Link.ProjOneDelta.whnfCore_const_spine false natSuccName [] [.lit (.natVal k)] fun cv mI rP isK rules hf => (hrec _ _ _ _ _ _ hf).2 rfl
  have hr : reduceNat (pureFns .verified eager env) env d (.app (.const natSuccName []) (.lit (.natVal k))) = .ok (some (.lit (.natVal (k + 1)))) := by
    unfold reduceNat
    simp only [hl, and_self, if_true]
    rw [show (pureFns .verified eager env).whnf d (.lit (.natVal k)) = .ok (.lit (.natVal k)) from whnf_natLit eager env d k]
    rfl
  unfold RoundBudget.loopAt whnfLoop whnfStep
  rw [h0]
  show (reduceNat (pureFns .verified eager env) env d _ >>= _) = _
  rw [hr]
  rfl

/-- `putWhnfM` is the put of the slot `whnf`. -/
theorem putWhnfM_eq (fe : EnvV) (eager : Bool) (k v : Handle) : putWhnfM fe eager k v = putUM fe eager .whnf k v := by
  unfold putWhnfM putUM
  congr 1; funext _; congr 1; funext s
  unfold RState.putU
  cases eager <;> simp [RState.putURaw, Slot.kept]

/-- **The kept way back is right**: `keepLongH` keeps the invariant. -/
theorem keepLongH_runs (henv : EnvWF env) {s₀ : RState} {n : Nat} {c e : Handle} (hs : KOKL P env fe s₀) (hl : natLitStored env = true)
    (hc : s₀.store.decodeE c = some (natLitToConstructor n)) (he : s₀.store.decodeE e = some (.lit (.natVal n))) :
    RunsA P env fe s₀ (keepLongH fe eager n c e) (fun _ _ => True) := by
  intro r s' h0
  unfold keepLongH at h0
  obtain ⟨s, s₁, h1, hr⟩ := bind_ok.mp h0
  clear h0
  cases h1
  split at hr
  · rename_i hn
    cases n with
    | zero => exact absurd hn.1 (by decide)
    | succ k =>
      have hw : ∀ d, Expr.WScoped d (natLitToConstructor (k + 1)) := fun d => Expr.WScoped.of_not_hasFvar rfl
      have hop : ∀ d, whnf .verified eager env d (natLitToConstructor (k + 1)) = .ok (.lit (.natVal (k + 1))) ∧
          SlotCount P env eager s₀.store .whnf (natLitToConstructor (k + 1)) := fun d =>
        whnf_of_own henv (hw d) (by rw [RoundBudget.ownRounds_eq]; decide) (loop_succLit hs.tabC.recs hl d k)
      rw [putWhnfM_eq, putUM_run] at hr
      cases hf : s₀.freshFor fe c with
      | none => simp only [hf] at hr; cases hr
      | some s₂ =>
        simp only [hf, Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, rfl⟩ := hr
        obtain ⟨hs₂, -, -, hx₂, -⟩ := hs.freshFor hc hf
        refine ⟨hs₂.putU henv (decodeE_ext hx₂ hc) (decodeE_ext hx₂ he) (hw 0) (fun d _ => (hop d).1) ((hop 0).2.ext hx₂), ?_, trivial⟩
        rw [RState.store_putU]
        exact hx₂
  · cases hr
    exact ⟨hs, Store.Ext.refl _, trivial⟩

/-- `litToCtorIfNatH`: con-leche's `litToCtorIfNat`. -/
theorem litToCtorIfNatH_runs (henv : EnvWF env) {s₀ : RState} {e : Handle} {E : Expr} (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE e = some E) :
    RunsA P env fe s₀ (litToCtorIfNatH fe eager e) (fun st h => st.decodeE h = some (litToCtorIfNat env E)) := by
  unfold litToCtorIfNatH
  refine runs_read view_read fun nv hnv => ?_
  split
  · rename_i n
    have hE := decodeE_natLit_of_view hnv he
    subst hE
    refine runs_bind (natLitH_runs hs) fun b s₁ hs₁ hx₁ hb => ?_
    subst hb
    simp only [litToCtorIfNat]
    split
    · rename_i hl
      refine runs_bind (natLitToCtor_runs hs₁) fun c s₂ hs₂ hx₂ hc => ?_
      refine runs_bind (keepLongH_runs henv hs₂ hl hc (decodeE_ext (hx₁.trans hx₂) he)) fun _ s₃ hs₃ hx₃ _ => ?_
      exact runs_pure hs₃ (decodeE_ext hx₃ hc)
    · exact runs_pure hs₁ (decodeE_ext hx₁ he)
  · rename_i hne
    refine runs_pure hs ?_
    rw [he]
    cases E with
    | lit l =>
      cases l with
      | natVal n => exact absurd rfl (not_natLit_of_view hnv hne he n)
      | strVal x => rfl
      | byteArrayVal x => rfl
    | _ => rfl

theorem wscoped_litToCtorIfNat {d : Nat} {E : Expr} (hw : Expr.WScoped d E) :
    Expr.WScoped d (litToCtorIfNat env E) := by
  unfold litToCtorIfNat
  split
  · split
    · exact Expr.WScoped.of_not_hasFvar (hasFvar_natLitToConstructor _)
    · exact hw
  · exact hw

/-! ## The proof test and the family's sort -/

theorem proofPWLH_runsA {s₀ : RState} {a : Handle} {A : Expr} (hs : KOKL P env fe s₀)
    (ha : s₀.store.decodeE a = some A) :
    RunsA P env fe s₀ (M3c.proofPWLH fe a) (fun _ r => r = proofPW env.find? env.findTable? A) :=
  fun r s' h => ConLecheX86.Link.M3c.proofPWLH_spec hs ha r s' h

/-- `majorIsProofH`: con-leche's `majorIsProof` over the pure knot (I1's `isPropTypeH_sim`); the
head-symbol reader is ONE `proofPWLH` call. -/
theorem majorIsProofH_runs (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat}
    {rules : List RecRuleH} {rulesE : List RecRule} {m : Handle} {mE : Expr}
    (hs : KOKL P env fe s₀) (hr : rules.mapM s₀.store.decRule = some rulesE)
    (hm : s₀.store.decodeE m = some mE) (hw : Expr.WScoped d mE) :
    RunsA P env fe s₀ (majorIsProofH fe eager k d rules m)
      (fun _ b => majorIsProof (pureFns .verified eager env) env d rulesE mE = .ok b) := by
  unfold majorIsProofH
  refine runs_bind (rulesNeverZeroH_runs hs hr) fun b₁ s₁ hs₁ hx₁ hb₁ => ?_
  subst hb₁
  unfold majorIsProof
  split
  · rename_i h1
    exact runs_pure hs₁ rfl
  · rename_i h1
    have e1 : notProofFast env.find? env.findTable? mE =
        M3c.notPWO (proofPW env.find? env.findTable? mE) := rfl
    have e2 : isProofFast env.find? env.findTable? mE =
        M3c.isPWO (proofPW env.find? env.findTable? mE) := rfl
    rw [e1, e2]
    refine runs_bind (proofPWLH_runsA hs₁ (decodeE_ext hx₁ hm)) fun pw s₂ hs₂ hx₂ hpw => ?_
    subst hpw
    have hm₂ := decodeE_ext (hx₁.trans hx₂) hm
    split
    · rename_i h2
      exact runs_pure hs₂ rfl
    · rename_i h2
      split
      · rename_i h3
        exact runs_pure hs₂ rfl
      · rename_i h3
        refine runs_bind (RunsA.asks (inferIO_runs hk hs₂.asked hm₂ hw)) fun t s₄ hs₄ _ ht => ?_
        obtain ⟨tE, htd, htw, hinf⟩ := ht
        refine runs_mono (isPropTypeH_sim hk hs₄ htd htw) fun _ _ _ h => ?_
        show (inferTypeIO .verified eager env d mE >>= fun t => isPropType (pureFns .verified eager env) d t) = _
        rw [hinf]
        exact h

/-- `formerNeverZeroH`: con-leche's `formerNeverZeroAt` over the pure knot's `whnf` (I1's
`formerResSortH_sim`, `formerSortLoopH_sim`); the former's stored type is closed. -/
theorem formerNeverZeroH_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat} {cvT : CValH}
    {caps : IndCapsH} {us : List Handle} {cvTE : ConstantVal} {capsE : IndCaps} {usL : List Level}
    (hs : KOKL P env fe s₀) (hcv : s₀.store.decCV cvT = some cvTE)
    (hcaps : s₀.store.decCaps caps = some capsE) (hus : s₀.store.decLs us = some usL)
    (hcl : cvTE.type.hasFvar = false) :
    RunsA P env fe s₀ (formerNeverZeroH fe eager k d cvT caps us)
      (fun _ b => formerNeverZeroAt (pureFns .verified eager env).whnf cvTE capsE usL = .ok b) := by
  obtain ⟨-, hlps, hty⟩ := decCV_inv hcv
  unfold formerNeverZeroH formerNeverZeroAt
  refine runs_bind (formerResSortH_sim hs hty) fun o s₁ hs₁ hx₁ hq => ?_
  revert hq
  cases o with
  | some sh =>
    cases hfr : formerResSort cvTE.type with
    | none => intro h; exact h.elim
    | some sL =>
      intro hsh
      simp only
      refine runs_bind (Red.substLH_runsA hs₁ (decNs_ext hx₁ hlps) (decLs_ext hx₁ hus) hsh)
        fun s' s₂ hs₂ _ hd₂ => ?_
      refine runs_mono (zeronessNeverD_runs hs₂ hd₂) fun _ _ _ h => ?_
      have hz : formerZ cvTE = Level.zeronessOf sL := by
        show (match formerResSort cvTE.type with
          | some s => Level.zeronessOf s
          | none => .ifAllZero []) = _
        rw [hfr]
      have hn : formerNeverZero cvTE usL =
          (Level.zeronessOf (sL.subst cvTE.levelParams usL)).isNever := by
        show (Level.substPW cvTE.levelParams usL (formerZ cvTE)).isNever = _
        rw [hz, Level.zeronessOf_subst]
      rw [h, ← hn]; rfl
  | none =>
    cases hfr : formerResSort cvTE.type with
    | some _ => intro h; exact h.elim
    | none =>
      intro _
      simp only
      refine runs_bind (Red.instLPH_runsA hs₁ (decNs_ext hx₁ hlps) (decLs_ext hx₁ hus)
        (decodeE_ext hx₁ hty)) fun ty s₂ hs₂ hx₂ hd₂ => ?_
      have hclo : (cvTE.type.instantiateLevelParams cvTE.levelParams usL).hasFvar = false := by rw [Expr.hasFvar_instantiateLevelParams]; exact hcl
      refine runs_bind (formerSortLoopH_sim henv hk _ _ _ _ _ hs₂ hd₂ (Expr.WScoped.of_not_hasFvar hclo)) fun o' s₃ hs₃ hx₃ hq' => ?_
      obtain ⟨oL, hrel, hloop⟩ := hq'
      rw [formerSortLoop_closed (RenLaw.pure henv) d _ hclo] at hloop
      revert hrel
      cases o' with
      | some sh =>
        cases oL with
        | none => intro h; exact h.elim
        | some sL =>
          intro hsL
          refine runs_mono (zeronessNeverD_runs hs₃ hsL) fun _ _ _ h => ?_
          rw [(decCaps_inv hcaps).2.1, (decCaps_inv hcaps).2.2.1, hloop, h]; rfl
      | none =>
        cases oL with
        | some _ => intro h; exact h.elim
        | none =>
          intro _
          refine runs_pure hs₃ ?_
          rw [(decCaps_inv hcaps).2.1, (decCaps_inv hcaps).2.2.1, hloop]; rfl

section MtcBlocks

open Red

/-- `majorToCtorH`'s K rescue block. -/
@[expose] def mtcKH (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (major : Handle) (rl : RecRuleH)
    (cvj : CValH) (cnP : Nat) (T : Handle) : RM MajorViewH := do
          let tmaj₀ ← asks (k.inferIO d major)
          let tmaj ← k.whnf d tmaj₀
          match ← view (← appFn tmaj) with
          | .const T' ust => do
            let nust ← Red.lsLen ust
            if T' == T ∧ cvj.lps.length = nust then do
              let margs ← appArgs tmaj
              if cnP ≤ margs.length then do
                let h ← Red.mkE (.const rl.ctor ust)
                let fab ← mkAppN h (margs.take cnP)
                if ← fabGuardD d fab major then do
                  let tfab ← k.inferIO d fab
                  if ← k.defeq d tmaj tfab then
                    if ← proofIrrelH fe eager k d fab major then ctorViewH fe fab
                    else pure (.stuck major)
                  else pure (.stuck major)
                else pure (.stuck major)
              else pure (.stuck major)
            else pure (.stuck major)
          | _ => pure (.stuck major)

theorem exc_bind_ok {α β ε : Type} {x : Except ε α} {a : α} {f : α → Except ε β} (h : x = .ok a) :
    (x >>= f) = f a := by rw [h]; rfl

theorem mtcKH_runs (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat} {major : Handle}
    {majorE : Expr} {rl : RecRuleH} {rlE : RecRule} {cvj : CValH} {cvjE : ConstantVal} {cnP : Nat}
    {T : Handle} {TN : Name}
    (hs : KOKL P env fe s₀) (hm : s₀.store.decodeE major = some majorE) (hw : Expr.WScoped d majorE)
    (hst : isCtorApp env majorE = false) (hrl : s₀.store.decRule rl = some rlE)
    (hcvj : s₀.store.decCV cvj = some cvjE) (hT : s₀.store.decodeN T = some TN) :
    RunsA P env fe s₀ (mtcKH fe eager k d major rl cvj cnP T) (fun st v => ∃ vE, MVSim env d st v vE ∧
      ((pureFns .verified eager env).inferIO d majorE >>= fun tm => (pureFns .verified eager env).whnf d tm >>=
        Cached.mtcKCont .verified (pureFns .verified eager env) d majorE rlE cvjE cnP TN) = .ok vE) := by
  have hstuck : ∀ st, s₀.store.Ext st → MVSim env d st (.stuck major) majorE :=
    fun st hx => ⟨decodeE_ext hx hm, hw, hst⟩
  unfold mtcKH
  refine runs_bind (RunsA.asks (inferIO_runs hk hs.asked hm hw)) fun t0 s₁ hs₁ hx₁ ht0 => ?_
  obtain ⟨t0E, ht0d, ht0w, hinf⟩ := ht0
  refine runs_bind (whnf_runs hk hs₁ ht0d ht0w) fun t s₂ hs₂ hx₂ ht => ?_
  obtain ⟨tE, htd, htw, hwh⟩ := ht
  have hx₀₂ := hx₁.trans hx₂
  refine runs_mono (Q := fun st v => ∃ vE, MVSim env d st v vE ∧
    Cached.mtcKCont .verified (pureFns .verified eager env) d majorE rlE cvjE cnP TN tE = .ok vE) ?_
    (fun st v _ ⟨vE, h1, h2⟩ => ⟨vE, h1, by
      rw [exc_bind_ok (show (pureFns .verified eager env).inferIO d majorE = .ok t0E from hinf),
        exc_bind_ok (show (pureFns .verified eager env).whnf d t0E = .ok tE from hwh)]
      exact h2⟩)
  refine runs_read appFn_read fun f hf => ?_
  have hfd := appFnS_decode htd hf
  refine runs_read view_read fun nv hnv => ?_
  split
  · rename_i T' ust
    obtain ⟨T'N, ustL, hEq, hT', hust⟩ := decodeE_const_of_view hnv hfd
    simp only [Cached.mtcKCont, hEq]
    refine runs_read lsLen_read fun nust hnust => ?_
    have hlen : nust = ustL.length := by
      rw [lsLen_spec hust] at hnust; exact (Option.some.inj hnust).symm
    have hT₂ := decodeN_ext hx₀₂ hT
    have hbeq := beq_decodeN hs₂.wf hT' hT₂
    have hlps := decNs_length (decCV_inv (decCV_ext hx₀₂ hcvj)).2.1
    by_cases hc : T'N = TN ∧ cvjE.levelParams.length = ustL.length
    · have hc' : (T' == T) = true ∧ cvj.lps.length = nust :=
        ⟨by rw [← hbeq, hc.1]; exact beq_self_eq_true _, by rw [hlps, hlen, hc.2]⟩
      rw [ite_eq_left hc', ite_eq_left hc]
      refine runs_read appArgs_read fun margs hmargs => ?_
      have hmd := appArgs_decode htd hmargs
      have hml := decEs_length hmd
      by_cases hcn : cnP ≤ tE.getAppArgs.length
      · rw [ite_eq_left (hml ▸ hcn : cnP ≤ margs.length), ite_eq_left hcn]
        have hrl₂ := (decRule_inv hrl).1
        refine runs_bind (mkConst_runs hs₂ (decodeN_ext hx₀₂ hrl₂) hust) fun h s₃ hs₃ hx₃ hd₃ => ?_
        refine runs_bind (mkAppN_runs _ hs₃ hd₃ (decEs_take cnP (decEs_ext hx₃ hmd)))
          fun fab s₄ hs₄ hx₄ hd₄ => ?_
        have hfw0 : Expr.WScoped d (Expr.mkAppN (Expr.const rlE.ctor ustL) (List.take cnP tE.getAppArgs)) :=
          Expr.WScoped.mkAppN (by rw [Expr.WScoped]; trivial) fun x hx => Expr.WScoped.getAppArgs htw x (List.mem_of_mem_take hx)
        generalize hF : Expr.mkAppN (Expr.const rlE.ctor ustL) (List.take cnP tE.getAppArgs) = fabE at hd₄ hfw0 ⊢
        have hm₄ := decodeE_ext (hx₀₂.trans (hx₃.trans hx₄)) hm
        refine runs_bind (fabGuardD_runs (d := d) hs₄ hd₄ hfw0 hm₄) fun g s₅ hs₅ hx₅ hg => ?_
        subst hg
        by_cases hgd : (fabE.wscopedB d && fabE.looseBVarsBounded 0 && Cached.leafGuardP fabE majorE) = true
        · rw [ite_eq_left hgd, ite_eq_left hgd]
          have hfw : Expr.WScoped d fabE :=
            Expr.WScoped.of_wscopedB (by simp only [Bool.and_eq_true] at hgd; exact hgd.1.1)
          refine runs_bind (inferIO_runs hk hs₅ (decodeE_ext hx₅ hd₄) hfw) fun tf s₆ hs₆ hx₆ htf => ?_
          obtain ⟨tfE, htfd, htfw, hinf2⟩ := htf
          rw [exc_bind_ok (show (pureFns .verified eager env).inferIO d fabE = .ok tfE from hinf2)]
          refine runs_bind (defeq_runs hk hs₆ (decodeE_ext (hx₃.trans (hx₄.trans (hx₅.trans hx₆))) htd)
            htfd htw htfw) fun rd s₇ hs₇ hx₇ hrd => ?_
          rw [exc_bind_ok (show (pureFns .verified eager env).defeq d tE tfE = .ok rd from hrd)]
          have hx₄₇ := hx₅.trans (hx₆.trans hx₇)
          cases rd
          · exact runs_pure hs₇ ⟨majorE, hstuck _ (hx₀₂.trans (hx₃.trans (hx₄.trans hx₄₇))), rfl⟩
          · refine runs_bind (proofIrrelH_sim hk hs₇ (decodeE_ext hx₄₇ hd₄) (decodeE_ext hx₄₇ hm₄) hfw hw)
              fun ok s₈ hs₈ hx₈ hok => ?_
            rw [Cached.proofIrrelGate_of, exc_bind_ok hok]
            cases ok
            · exact runs_pure hs₈ ⟨majorE, hstuck _ (hx₀₂.trans (hx₃.trans (hx₄.trans (hx₄₇.trans hx₈)))), rfl⟩
            · exact runs_mono (ctorViewH_runs hs₈ (decodeE_ext (hx₄₇.trans hx₈) hd₄) hfw)
                fun _ _ _ h => ⟨fabE, h.1, rfl⟩
        · rw [ite_eq_right hgd, ite_eq_right hgd]
          exact runs_pure hs₅ ⟨majorE, hstuck _ (hx₀₂.trans (hx₃.trans (hx₄.trans hx₅))), rfl⟩
      · rw [ite_eq_right (by rw [hml]; exact hcn), ite_eq_right hcn]
        exact runs_pure hs₂ ⟨majorE, hstuck _ hx₀₂, rfl⟩
    · have hc' : ¬((T' == T) = true ∧ cvj.lps.length = nust) := fun h =>
        hc ⟨beq_iff_eq.mp (by rw [hbeq]; exact h.1), by rw [← hlps, ← hlen]; exact h.2⟩
      rw [ite_eq_right hc', ite_eq_right hc]
      exact runs_pure hs₂ ⟨majorE, hstuck _ hx₀₂, rfl⟩
  · rename_i hne
    refine runs_pure hs₂ ⟨majorE, hstuck _ hx₀₂, ?_⟩
    unfold Cached.mtcKCont
    split
    · rename_i c us hc
      exact absurd hc (not_const_of_view hnv hne hfd c us)
    · rfl

/-- `majorToCtorH`'s η rescue block. -/
@[expose] def mtcEtaH (fe : EnvV) (k : KnotH) (d : Nat) (major : Handle) (T : Handle)
    (cvT : CValH) (tbl : ProjTableH) : RM MajorViewH := do
            let tmaj₀ ← asks (k.inferIO d major)
            let tmaj ← k.whnf d tmaj₀
            match ← view (← appFn tmaj) with
            | .const T' ust => do
              let margs ← appArgs tmaj
              let ustL ← lsView ust
              if T' == T ∧ margs.length = tbl.numParams ∧ ustL.length = cvT.lps.length then do
                let projs ← projNodesH T major (List.range tbl.numFields)
                let h ← Red.mkE (.const tbl.ctor ust)
                let fab ← mkAppN h (margs ++ projs)
                if ← fabGuardD d fab major then ctorViewH fe fab
                else pure (.stuck major)
              else pure (.stuck major)
            | _ => pure (.stuck major)

theorem mtcEtaH_runs (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat} {major : Handle}
    {majorE : Expr} {T : Handle} {TN : Name} {cvT : CValH} {cvTE : ConstantVal}
    {tbl : ProjTableH} {tblE : ProjTable}
    (hs : KOKL P env fe s₀) (hm : s₀.store.decodeE major = some majorE) (hw : Expr.WScoped d majorE)
    (hst : isCtorApp env majorE = false) (hT : s₀.store.decodeN T = some TN)
    (hcvT : s₀.store.decCV cvT = some cvTE) (htbl : s₀.store.decPT tbl = some tblE) :
    RunsA P env fe s₀ (mtcEtaH fe k d major T cvT tbl) (fun st v => ∃ vE, MVSim env d st v vE ∧
      ((pureFns .verified eager env).inferIO d majorE >>= fun tm => (pureFns .verified eager env).whnf d tm >>=
        Cached.mtcEtaCont d majorE TN cvTE tblE) = .ok vE) := by
  have hstuck : ∀ st, s₀.store.Ext st → MVSim env d st (.stuck major) majorE :=
    fun st hx => ⟨decodeE_ext hx hm, hw, hst⟩
  obtain ⟨-, -, htP, htC, htF⟩ := decPT_inv htbl
  unfold mtcEtaH
  refine runs_bind (RunsA.asks (inferIO_runs hk hs.asked hm hw)) fun t0 s₁ hs₁ hx₁ ht0 => ?_
  obtain ⟨t0E, ht0d, ht0w, hinf⟩ := ht0
  refine runs_bind (whnf_runs hk hs₁ ht0d ht0w) fun t s₂ hs₂ hx₂ ht => ?_
  obtain ⟨tE, htd, htw, hwh⟩ := ht
  have hx₀₂ := hx₁.trans hx₂
  refine runs_mono (Q := fun st v => ∃ vE, MVSim env d st v vE ∧
    Cached.mtcEtaCont d majorE TN cvTE tblE tE = .ok vE) ?_
    (fun st v _ ⟨vE, h1, h2⟩ => ⟨vE, h1, by
      rw [exc_bind_ok (show (pureFns .verified eager env).inferIO d majorE = .ok t0E from hinf),
        exc_bind_ok (show (pureFns .verified eager env).whnf d t0E = .ok tE from hwh)]
      exact h2⟩)
  refine runs_read appFn_read fun f hf => ?_
  have hfd := appFnS_decode htd hf
  refine runs_read view_read fun nv hnv => ?_
  split
  · rename_i T' ust
    obtain ⟨T'N, ustL, hEq, hT', hust⟩ := decodeE_const_of_view hnv hfd
    simp only [Cached.mtcEtaCont, hEq]
    refine runs_read appArgs_read fun margs hmargs => ?_
    have hmd := appArgs_decode htd hmargs
    have hml := decEs_length hmd
    refine runs_read lsView_read fun ul hul => ?_
    have hulE := decLs_of_viewLs hust hul
    have hull := decLs_length hulE
    have hT₂ := decodeN_ext hx₀₂ hT
    have hbeq := beq_decodeN hs₂.wf hT' hT₂
    have hlps := decNs_length (decCV_inv (decCV_ext hx₀₂ hcvT)).2.1
    by_cases hc : T'N = TN ∧ tE.getAppArgs.length = tblE.numParams ∧
        ustL.length = cvTE.levelParams.length
    · have hc' : (T' == T) = true ∧ margs.length = tbl.numParams ∧ ul.length = cvT.lps.length :=
        ⟨by rw [← hbeq, hc.1]; exact beq_self_eq_true _, by rw [hml, htP, hc.2.1],
          by rw [hull, hlps, hc.2.2]⟩
      rw [ite_eq_left hc', ite_eq_left hc]
      rw [htF]
      refine runs_bind (projNodesH_runs (List.range tblE.numFields) hs₂ (decodeN_ext hx₀₂ hT)
        (decodeE_ext hx₀₂ hm)) fun projs s₄ hs₄ hx₄ hpr => ?_
      have hx₀₄ := hx₀₂.trans hx₄
      refine runs_bind (mkConst_runs hs₄ (decodeN_ext hx₀₄ htC) (decodeLs_ext hx₄ hust))
        fun h s₅ hs₅ hx₅ hd₅ => ?_
      refine runs_bind (mkAppN_runs _ hs₅ hd₅ (decEs_append (decEs_ext (hx₄.trans hx₅) hmd)
        (decEs_ext hx₅ hpr))) fun fab s₆ hs₆ hx₆ hd₆ => ?_
      have hd₆' : s₆.store.decodeE fab = some (Expr.mkAppN (Expr.const tblE.ctor ustL)
          (etaFabArgsE TN tE.getAppArgs majorE tblE.numFields)) := hd₆
      have hfw0 : Expr.WScoped d (Expr.mkAppN (Expr.const tblE.ctor ustL)
          (etaFabArgsE TN tE.getAppArgs majorE tblE.numFields)) := by
        refine Expr.WScoped.mkAppN (by rw [Expr.WScoped]; trivial) fun x hx => ?_
        unfold etaFabArgsE at hx
        rcases List.mem_append.mp hx with h1 | h1
        · exact Expr.WScoped.getAppArgs htw x h1
        · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h1
          rw [Expr.WScoped]; exact hw
      generalize Expr.mkAppN (Expr.const tblE.ctor ustL)
          (etaFabArgsE TN tE.getAppArgs majorE tblE.numFields) = fabE at hd₆' hfw0 ⊢
      have hx₀₆ := hx₀₄.trans (hx₅.trans hx₆)
      refine runs_bind (fabGuardD_runs (d := d) hs₆ hd₆' hfw0 (decodeE_ext hx₀₆ hm)) fun g s₇ hs₇ hx₇ hg => ?_
      subst hg
      by_cases hgd : (fabE.wscopedB d && fabE.looseBVarsBounded 0 && Cached.leafGuardP fabE majorE) = true
      · rw [ite_eq_left hgd, ite_eq_left hgd]
        have hfw : Expr.WScoped d fabE :=
          Expr.WScoped.of_wscopedB (by simp only [Bool.and_eq_true] at hgd; exact hgd.1.1)
        exact runs_mono (ctorViewH_runs hs₇ (decodeE_ext hx₇ hd₆') hfw)
          fun _ _ _ h => ⟨fabE, h.1, rfl⟩
      · rw [ite_eq_right hgd, ite_eq_right hgd]
        exact runs_pure hs₇ ⟨majorE, hstuck _ (hx₀₆.trans hx₇), rfl⟩
    · have hc' : ¬((T' == T) = true ∧ margs.length = tbl.numParams ∧ ul.length = cvT.lps.length) :=
        fun h => hc ⟨beq_iff_eq.mp (by rw [hbeq]; exact h.1), by rw [← hml, ← htP]; exact h.2.1,
          by rw [← hull, ← hlps]; exact h.2.2⟩
      rw [ite_eq_right hc', ite_eq_right hc]
      exact runs_pure hs₂ ⟨majorE, hstuck _ hx₀₂, rfl⟩
  · rename_i hne
    refine runs_pure hs₂ ⟨majorE, hstuck _ hx₀₂, ?_⟩
    unfold Cached.mtcEtaCont
    split
    · rename_i c us hc
      exact absurd hc (not_const_of_view hnv hne hfd c us)
    · rfl

/-- `majorToCtorH` past its syntactic gates (con-leche `mtcBodyP`). -/
@[expose] def mtcBodyH (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (major : Handle) (isK : Bool)
    (rl : RecRuleH) (cvj : CValH) (cnP : Nat) (T : Handle) (cvT : CValH) (caps : IndCapsH) :
    RM MajorViewH :=
  if isK = true then mtcKH fe eager k d major rl cvj cnP T
  else do
    let tbl? ← findTable fe T
    match etaRescueTableH tbl? rl.ctor cvj cvT caps with
    | some tbl => mtcEtaH fe k d major T cvT tbl
    | none => pure (.stuck major)

/-- `majorToCtorH` with its blocks named. -/
theorem majorToCtorH_eq (d : Nat) (recName : Handle) (isK : Bool) (rules : List RecRuleH)
    (major : Handle) :
    majorToCtorH fe eager k d recName isK rules major =
      (do
        let v ← ctorViewH fe major
        if v.isCtor then pure v else
        match rules with
        | [rl] =>
          match ← Red.findC fe rl.ctor with
          | some (.ctorInfo cvj cnP _cnF T) =>
            match ← Red.findC fe T with
            | some (.indInfo cvT caps) => mtcBodyH fe eager k d major isK rl cvj cnP T cvT caps
            | _ => pure (.stuck major)
          | _ => pure (.stuck major)
        | _ => pure (.stuck major)) := rfl

theorem mtcBodyH_runs (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat}
    {major : Handle} {majorE : Expr} {isK : Bool} {rl : RecRuleH} {rlE : RecRule} {cvj : CValH}
    {cvjE : ConstantVal} {cnP : Nat} {T : Handle} {TN : Name} {cvT : CValH} {cvTE : ConstantVal}
    {caps : IndCapsH} {capsE : IndCaps}
    (hs : KOKL P env fe s₀) (hm : s₀.store.decodeE major = some majorE) (hw : Expr.WScoped d majorE)
    (hst : isCtorApp env majorE = false) (hrl : s₀.store.decRule rl = some rlE)
    (hcvj : s₀.store.decCV cvj = some cvjE) (hT : s₀.store.decodeN T = some TN)
    (hcvT : s₀.store.decCV cvT = some cvTE) (hcaps : s₀.store.decCaps caps = some capsE) :
    RunsA P env fe s₀ (mtcBodyH fe eager k d major isK rl cvj cnP T cvT caps)
      (fun st v => ∃ vE, MVSim env d st v vE ∧
        Cached.mtcBodyP .verified (pureFns .verified eager env) env d majorE isK rlE cvjE cnP TN cvTE capsE
          = .ok vE) := by
  have hstuck : ∀ st, s₀.store.Ext st → MVSim env d st (.stuck major) majorE :=
    fun st hx => ⟨decodeE_ext hx hm, hw, hst⟩
  unfold mtcBodyH Cached.mtcBodyP
  by_cases hK : isK = true
  · rw [ite_eq_left hK, ite_eq_left hK]
    exact mtcKH_runs hk hs hm hw hst hrl hcvj hT
  · rw [ite_eq_right hK, ite_eq_right hK]
    refine runs_read findTable_read fun tb htb => ?_
    subst htb
    obtain ⟨ht₀, ht₀'⟩ := findTableV_dec hs.wf hs.view hT
    obtain ⟨hrel, hiso⟩ := etaRescueTableH_rel hs.wf ht₀ ht₀' (decRule_inv hrl).1 hcvj hcvT hcaps
    split
    · rename_i tbl htbl
      obtain ⟨tblE, htblE⟩ := Option.isSome_iff_exists.mp (hiso tbl htbl)
      rw [htbl, Option.bind_some, htblE] at hrel
      rw [← hrel]
      exact mtcEtaH_runs hk hs hm hw hst hT hcvT htblE
    · rename_i htbl
      rw [htbl, Option.bind_none] at hrel
      rw [← hrel]
      exact runs_pure hs ⟨majorE, hstuck _ (Store.Ext.refl _), rfl⟩

/-! ### `prepareMajorH` -/

theorem mapM_decRule_ext {st st' : Store} (hx : st.Ext st') {rs : List RecRuleH} {rsE : List RecRule}
    (h : rs.mapM st.decRule = some rsE) : rs.mapM st'.decRule = some rsE :=
  EnvGrow.mapM_some_mono (fun _ _ => decRule_ext hx) h

@[expose] def pmJP (mode : CheckMode) (r : CoreFns) (env : Env) (d : Nat) (recN : Name) (isK : Bool)
    (rulesE : List RecRule) (m1 : Expr) : CheckM Expr :=
  if isCtorApp env m1 && !m1.isNatSuccApp then pure m1 else
    (majorIsProof r env d rulesE m1 >>= fun b => if b then pure m1 else
      (r.whnf d m1 >>= fun m0 => majorToCtor mode r env d recN isK rulesE (litToCtorIfNat env m0)))

theorem prepareMajor_nonK (mode : CheckMode) (r : CoreFns) (env : Env) (d : Nat) (recN : Name)
    (rulesE : List RecRule) (majorE : Expr) :
    prepareMajor mode r env d recN false rulesE majorE =
      (majorToCtor mode r env d recN false rulesE majorE >>= pmJP mode r env d recN false rulesE) :=
  rfl

theorem prepareMajor_K (mode : CheckMode) (r : CoreFns) (env : Env) (d : Nat) (recN : Name)
    (rulesE : List RecRule) (majorE : Expr) :
    prepareMajor mode r env d recN true rulesE majorE = majorToCtor mode r env d recN true rulesE majorE := rfl

/-- `prepareMajorH`'s inner join point (past the `Nat.succ` test). -/
@[expose] def pmJH2 (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (recName : Handle)
    (rules : List RecRuleH) (v : MajorViewH) (succ : Bool) : RM MajorViewH :=
  if v.isCtor && !succ then pure v else
    (majorIsProofH fe eager k d rules v.expr >>= fun b => if b then pure v else
      (k.whnf d v.expr >>= fun m0 => litToCtorIfNatH fe eager m0 >>= fun m1 =>
        majorToCtorH fe eager k d recName false rules m1))

/-- `prepareMajorH`'s outer join point (past the first rescue). -/
@[expose] def pmJH (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (recName : Handle)
    (rules : List RecRuleH) (v : MajorViewH) : RM MajorViewH :=
  if v.isCtor then (isNatSuccAppH v.expr >>= pmJH2 fe eager k d recName rules v)
  else (pure false >>= pmJH2 fe eager k d recName rules v)

theorem prepareMajorH_nonK (d : Nat) (recName : Handle) (rules : List RecRuleH) (major : Handle) :
    prepareMajorH fe eager k d recName false rules major =
      (majorToCtorH fe eager k d recName false rules major >>= pmJH fe eager k d recName rules) :=
  rfl

theorem prepareMajorH_K (d : Nat) (recName : Handle) (rules : List RecRuleH) (major : Handle) :
    prepareMajorH fe eager k d recName true rules major =
      majorToCtorH fe eager k d recName true rules major := rfl

end MtcBlocks

end IP

end ConLecheX86.Link
