-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module
public import ConLecheX86.M3a.RedBase
public import ConLecheX86.M3a.Inst1Link
public import ConLecheX86.M3a.InstRevLink
public import ConLecheX86.M3a.IotaLinkBase
public import ConLecheX86.M3k.Grow
public import ConLecheX86.M4a.NamesLink
public import ConLecheX86.M4a.LitTableLink
public import ConLecheX86.M2.LitNode
public import ConLeche.Verify.EnvWF
public import ConLeche.Cached.CoreC
public import ConLeche.Verify.Cached.DiscC4

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model Std.WP

variable {P env : Env} {fe : EnvV}

/-- Unfold `RM`'s monad operations. -/
syntax "rmA_simp" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| rmA_simp $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| simp [$ls,*, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, set, StateT.set,
      MonadStateOf.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet])

theorem RM.bindA_ok {α β : Type} {x : RM α} {f : α → RM β} {s s' : RState} {r : β} :
    (x >>= f) s = .ok (r, s') ↔ ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (r, s') := by
  simp only [bind, StateT.bind]
  cases h : x s with
  | error e => simp [Except.bind]
  | ok p =>
    obtain ⟨a, s₁⟩ := p; simp only [Except.bind]
    exact ⟨fun h => ⟨a, s₁, rfl, h⟩, fun ⟨_, _, h1, h2⟩ => by cases h1; exact h2⟩

theorem RM.pureA_ok {α : Type} {a r : α} {s s' : RState} :
    (pure a : RM α) s = .ok (r, s') ↔ r = a ∧ s' = s := by
  show Except.ok (a, s) = _ ↔ _
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

theorem RunsA.pure' {α : Type} {s₀ : RState} {a : α} {Q : Store → α → Prop}
    (hs : KOKL P env fe s₀) (hq : Q s₀.store a) : RunsA P env fe s₀ (pure a) Q := by
  intro r s' h
  obtain ⟨rfl, rfl⟩ := RM.pureA_ok.mp h
  exact ⟨hs, Store.Ext.refl _, hq⟩

theorem RunsA.throw' {α : Type} {s₀ : RState} {e : Stop} {Q : Store → α → Prop} :
    RunsA P env fe s₀ (throw e) Q := fun _ _ h => nomatch h

theorem RunsA.mono {α : Type} {s₀ : RState} {c : RM α} {Q Q' : Store → α → Prop}
    (h : RunsA P env fe s₀ c Q) (hq : ∀ st r, s₀.store.Ext st → Q st r → Q' st r) :
    RunsA P env fe s₀ c Q' := by
  intro r s' hr
  obtain ⟨h1, h2, h3⟩ := h r s' hr
  exact ⟨h1, h2, hq _ _ h2 h3⟩

theorem RunsA.bind {α β : Type} {s₀ : RState} {c : RM α} {f : α → RM β} {Q : Store → α → Prop}
    {R : Store → β → Prop} (hc : RunsA P env fe s₀ c Q)
    (hf : ∀ a s₁, c s₀ = .ok (a, s₁) → KOKL P env fe s₁ → s₀.store.Ext s₁.store → Q s₁.store a →
      RunsA P env fe s₁ (f a) R) :
    RunsA P env fe s₀ (c >>= f) R := by
  intro r s' h
  obtain ⟨a, s₁, h1, h2⟩ := RM.bindA_ok.mp h
  obtain ⟨k1, x1, q1⟩ := hc a s₁ h1
  obtain ⟨k2, x2, q2⟩ := hf a s₁ h1 k1 x1 q1 r s' h2
  exact ⟨k2, x1.trans x2, q2⟩

theorem RunsA.bind_read {α β : Type} {s₀ : RState} {c : RM α} {f : α → RM β} {R : Store → β → Prop}
    (hc : ∀ a s₁, c s₀ = .ok (a, s₁) → s₁ = s₀)
    (hf : ∀ a, c s₀ = .ok (a, s₀) → RunsA P env fe s₀ (f a) R) :
    RunsA P env fe s₀ (c >>= f) R := by
  intro r s' h
  obtain ⟨a, s₁, h1, h2⟩ := RM.bindA_ok.mp h
  obtain rfl := hc a s₁ h1
  exact hf a h1 r s' h2

def BodyRunsA (P env : Env) (fe : EnvV) (body : Nat → Handle → RM Handle)
    (spec : Nat → Expr → CheckM Expr) : Prop :=
  ∀ s₀ d i e, KOKL P env fe s₀ → s₀.store.decodeE i = some e → Expr.WScoped d e →
    RunsA P env fe s₀ (body d i) (SimE spec d e)

/-- The run form is M3k's triple form. -/
theorem bodySpec_of_runsA {body : Nat → Handle → RM Handle} {op : Nat → Expr → CheckM Expr}
    (h : BodyRunsA P env fe body op) : BodySpec P env fe body op :=
  fun s₀ d i e hs hd hw => triple_iff_run.mpr (h s₀ d i e hs hd hw)

/-! ## Run equations of the reads -/

theorem Red.readS_ok {α : Type} {f : Store → Option α} {s s' : RState} {a : α} :
    Red.readS f s = .ok (a, s') ↔ f s.store = some a ∧ s' = s := by
  unfold Red.readS
  cases hv : f s.store <;> rmA_simp [hv, eq_comm]

theorem Red.runW_ok {α : Type} {f : Store → Option (α × Store)} {s s' : RState} {a : α} :
    Red.runW f s = .ok (a, s') ↔ ∃ st', f s.store = some (a, st') ∧ s' = { s with store := st' } := by
  unfold Red.runW
  cases hf : f s.store with
  | none => rmA_simp [hf]
  | some p =>
    obtain ⟨b, st'⟩ := p; rmA_simp [hf, eq_comm]
    exact ⟨fun ⟨h1, h2⟩ => ⟨st', ⟨h1, rfl⟩, h2⟩, fun ⟨_, ⟨h1, h3⟩, h2⟩ => ⟨h1, h3 ▸ h2⟩⟩

theorem Red.view_ok {h : Handle} {s s' : RState} {v : NodeE} :
    Red.view h s = .ok (v, s') ↔ s.store.viewE? h = some v ∧ s' = s := Red.readS_ok

theorem Red.lsLen_ok {h : Handle} {s s' : RState} {n : Nat} :
    Red.lsLen h s = .ok (n, s') ↔ s.store.lsLen? h = some n ∧ s' = s := Red.readS_ok

theorem Red.strOf_ok {h : Handle} {s s' : RState} {x : String} :
    Red.strOf h s = .ok (x, s') ↔ s.store.viewS? h = some x ∧ s' = s := Red.readS_ok

theorem Red.appFn_ok {h : Handle} {s s' : RState} {r : Handle} :
    Red.appFn h s = .ok (r, s') ↔ Red.appFnS s.store h = some r ∧ s' = s := Red.readS_ok

theorem Red.appArgs_ok {h : Handle} {s s' : RState} {l : List Handle} :
    Red.appArgs h s = .ok (l, s') ↔ Red.appArgsAccS s.store h [] = some l ∧ s' = s := Red.readS_ok

theorem Red.numArgs_ok {h : Handle} {s s' : RState} {n : Nat} :
    Red.numArgs h s = .ok (n, s') ↔ Red.numArgsS s.store h 0 = some n ∧ s' = s := Red.readS_ok

theorem Red.appArgsArr_ok {h : Handle} {s s' : RState} {a : Array Handle} :
    Red.appArgsArr h s = .ok (a, s') ↔
      ∃ l, Red.appArgsAccS s.store h [] = some l ∧ a = l.toArray ∧ s' = s := by
  unfold Red.appArgsArr
  constructor
  · intro hr
    obtain ⟨l, s₁, h1, h2⟩ := RM.bindA_ok.mp hr
    obtain ⟨h1, rfl⟩ := Red.appArgs_ok.mp h1
    obtain ⟨rfl, rfl⟩ := RM.pureA_ok.mp h2
    exact ⟨l, h1, rfl, rfl⟩
  · rintro ⟨l, h1, rfl, rfl⟩
    exact RM.bindA_ok.mpr ⟨l, _, Red.appArgs_ok.mpr ⟨h1, rfl⟩, RM.pureA_ok.mpr ⟨rfl, rfl⟩⟩

theorem Red.findC_ok {n : Handle} {s s' : RState} {o : Option CInfoH} :
    Red.findC fe n s = .ok (o, s') ↔ o = fe.findV s.store n ∧ s' = s := by
  unfold Red.findC; rmA_simp [eq_comm]

theorem Red.findProj_ok {sn : Handle} {i : Nat} {s s' : RState} {o : Option ProjEntryH} :
    Red.findProj fe sn i s = .ok (o, s') ↔ o = fe.findProjV s.store sn i ∧ s' = s := by
  unfold Red.findProj; rmA_simp [eq_comm]

theorem Red.isStuckHead_ok {h : Handle} {s s' : RState} {b : Bool} :
    Red.isStuckHead h s = .ok (b, s') ↔
      ∃ v, s.store.viewE? h = some v ∧ b = Red.isStuckHeadN v ∧ s' = s := by
  unfold Red.isStuckHead
  constructor
  · intro hr
    obtain ⟨v, s₁, h1, h2⟩ := RM.bindA_ok.mp hr
    obtain ⟨h1, rfl⟩ := Red.view_ok.mp h1
    obtain ⟨rfl, rfl⟩ := RM.pureA_ok.mp h2
    exact ⟨v, h1, rfl, rfl⟩
  · rintro ⟨v, h1, rfl, rfl⟩
    exact RM.bindA_ok.mpr ⟨v, _, Red.view_ok.mpr ⟨h1, rfl⟩, RM.pureA_ok.mpr ⟨rfl, rfl⟩⟩

/-! ## The spine readers against con-leche's spine functions -/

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

/-- The node at a handle and its decode: a λ. -/
theorem decodeE_lam_of_view {st : Store} {h t b : Handle} {E : Expr} (hv : st.viewE? h = some (.lam t b))
    (hd : st.decodeE h = some E) :
    ∃ T B, E = .lam T B ∧ st.decodeE t = some T ∧ st.decodeE b = some B := by
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  split at hd
  · split at hd
    · obtain ⟨T, B, hT, hB, rfl⟩ := opt2_eq_some.mp hd
      exact ⟨T, B, rfl, hT, hB⟩
    · cases hd
  · cases hd

/-- The node at a handle and its decode: a `∀`. -/
theorem decodeE_forallE_of_view {st : Store} {h t b : Handle} {E : Expr}
    (hv : st.viewE? h = some (.forallE t b)) (hd : st.decodeE h = some E) :
    ∃ T B, E = .forallE T B ∧ st.decodeE t = some T ∧ st.decodeE b = some B := by
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  split at hd
  · split at hd
    · obtain ⟨T, B, hT, hB, rfl⟩ := opt2_eq_some.mp hd
      exact ⟨T, B, rfl, hT, hB⟩
    · cases hd
  · cases hd

/-- The node at a handle and its decode: a `let`. -/
theorem decodeE_letE_of_view {st : Store} {h t v b : Handle} {E : Expr}
    (hv : st.viewE? h = some (.letE t v b)) (hd : st.decodeE h = some E) :
    ∃ T V B, E = .letE T V B ∧ st.decodeE t = some T ∧ st.decodeE v = some V ∧
      st.decodeE b = some B := by
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  split at hd
  · split at hd
    · split at hd
      · obtain ⟨T, V, B, hT, hV, hB, rfl⟩ := opt3_eq_some.mp hd
        exact ⟨T, V, B, rfl, hT, hV, hB⟩
      · cases hd
    · cases hd
  · cases hd

/-- The node at a handle and its decode: a projection. -/
theorem decodeE_proj_of_view {st : Store} {h sn pe : Handle} {i : Nat} {E : Expr}
    (hv : st.viewE? h = some (.proj sn i pe)) (hd : st.decodeE h = some E) :
    ∃ SN PE, E = .proj SN i PE ∧ st.decodeN sn = some SN ∧ st.decodeE pe = some PE := by
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  split at hd
  · obtain ⟨SN, PE, hSN, hPE, rfl⟩ := opt2_eq_some.mp hd
    exact ⟨SN, PE, rfl, (below_of_isSome (by rw [hSN]; rfl)).2 ▸ hSN, hPE⟩
  · cases hd

/-- The node at a handle and its decode: a constant. -/
theorem decodeE_const_of_view {st : Store} {h n us : Handle} {E : Expr}
    (hv : st.viewE? h = some (.const n us)) (hd : st.decodeE h = some E) :
    ∃ N US, E = .const N US ∧ st.decodeN n = some N ∧ st.decodeLs us = some US := by
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  obtain ⟨N, US, hN, hUS, rfl⟩ := opt2_eq_some.mp hd
  exact ⟨N, US, rfl, (below_of_isSome (by rw [hN]; rfl)).2 ▸ hN,
    (below_of_isSome (by rw [hUS]; rfl)).2 ▸ hUS⟩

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

/-- `numArgsS` counts `Expr.getAppArgs` of the decode (con-leche `iotaNumArgs`). -/
theorem numArgsS_decode {st : Store} :
    ∀ {h : Handle} {n m : Nat} {E : Expr}, st.decodeE h = some E →
      Red.numArgsS st h n = some m → m = E.getAppArgs.length + n := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n m E hd hr
    rw [Red.numArgsS] at hr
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
          have := ih f hf hF hr
          simp only [Expr.getAppArgs, List.length_append, List.length_singleton]
          lia
        · cases hr
      · have hna : ∀ f a, v ≠ .app f a := fun f a h => happ ⟨f, a, h⟩
        have hargs := getAppArgs_of_view_ne_app hv hna hd
        have hl : m = n := by
          cases v <;> first | exact (hna _ _ rfl).elim | (simp only [Option.some.injEq] at hr; exact hr.symm)
        rw [hargs, hl]; simp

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
        | succ j => exact hel j (by simp at h1; lia) (by simp at h2; lia)

/-- The decodes of a list of handles as `ArgsDec` of the arrays. -/
theorem argsDec_of_decEs {st : Store} {hs : List Handle} {Es : List Expr}
    (h : st.decEs hs = some Es) : ArgsDec st hs.toArray Es.toArray := by
  obtain ⟨hl, hel⟩ := decEs_getElem h
  exact ⟨by simp [hl], fun i h1 h2 => by
    simp only [List.getElem_toArray]
    exact hel i (by simpa using h1) (by simpa using h2)⟩

/-- `peelPisS` on handles is `Expr.peelPis` of the decode (found or not). -/
theorem peelPisS_isSome {st : Store} (hwf : st.WF) :
    ∀ (n : Nat) {h : Handle} {E : Expr}, st.decodeE h = some E →
      (Red.peelPisS st n h).isSome = (Expr.peelPis n E).isSome := by
  intro n
  induction n with
  | zero => intro h E _; rfl
  | succ n ih =>
    intro h E hd
    cases hv : st.viewE? h with
    | none =>
      cases E with
      | forallE T B => obtain ⟨_, _, hv', -⟩ := decodeE_forallE_inv hd; rw [hv'] at hv; cases hv
      | _ => simp [Red.peelPisS, hv, Expr.peelPis]
    | some v =>
      cases v with
      | forallE t b =>
        obtain ⟨T, B, rfl, -, hB⟩ := decodeE_forallE_of_view hv hd
        simp only [Red.peelPisS, hv, Expr.peelPis]; exact ih hB
      | _ =>
        cases E with
        | forallE T B => obtain ⟨_, _, hv', -⟩ := decodeE_forallE_inv hd; rw [hv'] at hv; cases hv
        | _ => simp [Red.peelPisS, hv, Expr.peelPis]

/-- **An intern keeps the invariant** and puts the node at the returned handle. -/
theorem Red.mkE_runs {s₀ : RState} {v : NodeE} (hs : KOKL P env fe s₀) (hk : s₀.store.KidsOK (.e v)) :
    RunsA P env fe s₀ (Red.mkE v) (fun st h => st.viewE? h = some v) := by
  intro r s' hr
  unfold Red.mkE at hr
  obtain ⟨st', hi, rfl⟩ := Red.runW_ok.mp hr
  obtain ⟨hwf', hx, hn, -⟩ := intern_spec hs.wf hk hi
  exact ⟨hs.grow hwf' (Kept.intern_grows hs.wf hk hi), hx, viewE_of_node hn⟩

/-- `mkApp`: the handle of `.app F A`. -/
theorem Red.mkApp_runs {s₀ : RState} {f a : Handle} {F A : Expr} (hs : KOKL P env fe s₀)
    (hf : s₀.store.decodeE f = some F) (ha : s₀.store.decodeE a = some A) :
    RunsA P env fe s₀ (Red.mkApp f a) (fun st h => st.decodeE h = some (.app F A)) := by
  intro r s' hr
  unfold Red.mkApp Red.mkE at hr
  obtain ⟨st', hi, rfl⟩ := Red.runW_ok.mp hr
  have hk : s₀.store.KidsOK (.e (.app f a)) := by
    simp only [Store.KidsOK, hf, ha, Option.isSome_some, and_self]
  obtain ⟨hwf', hx, hd⟩ := mkApp_spec hs.wf hf ha hi
  exact ⟨hs.grow hwf' (Kept.intern_grows hs.wf hk hi), hx, hd⟩

/-- `mkE (.bvar i)`: the handle of `.bvar i`. -/
theorem Red.mkBVar_runs {s₀ : RState} {i : Nat} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.mkE (.bvar i)) (fun st h => st.decodeE h = some (.bvar i)) := by
  intro r s' hr
  unfold Red.mkE at hr
  obtain ⟨st', hi, rfl⟩ := Red.runW_ok.mp hr
  obtain ⟨hwf', hx, hd⟩ := mkBVar_spec hs.wf hi
  exact ⟨hs.grow hwf' (Kept.intern_grows hs.wf (by simp [Store.KidsOK]) hi), hx, hd⟩

/-- `mkAppRange`: the handle of con-leche's `mkAppRange` of the decodes. -/
theorem Red.mkAppRange_runs {args : Array Handle} {As : Array Expr} :
    ∀ (n : Nat) {i j : Nat} {s₀ : RState} {f : Handle} {F : Expr}, j - i = n →
      KOKL P env fe s₀ → s₀.store.decodeE f = some F → ArgsDec s₀.store args As →
      RunsA P env fe s₀ (Red.mkAppRange f args i j)
        (fun st h => st.decodeE h = some (Cached.mkAppRange F As i j)) := by
  intro n
  induction n with
  | zero =>
    intro i j s₀ f F hn hs hf ha
    rw [Red.mkAppRange, dif_neg (by lia), Cached.mkAppRange, dif_neg (by lia)]
    exact RunsA.pure' hs hf
  | succ n ih =>
    intro i j s₀ f F hn hs hf ha
    by_cases hc : i < j ∧ i < args.size
    · have hc' : i < j ∧ i < As.size := ⟨hc.1, ha.1 ▸ hc.2⟩
      rw [Red.mkAppRange, dif_pos hc, Cached.mkAppRange, dif_pos hc']
      refine RunsA.bind (Red.mkApp_runs hs hf (ha.2 i hc.2 hc'.2)) ?_
      intro f' s₁ _ hs₁ hx₁ hf'
      exact ih (by lia) hs₁ hf' (ha.ext hx₁)
    · have hc' : ¬ (i < j ∧ i < As.size) := by rw [← ha.1]; exact hc
      rw [Red.mkAppRange, dif_neg hc, Cached.mkAppRange, dif_neg hc']
      exact RunsA.pure' hs hf

/-- `mkAppRange` to the end is `Expr.mkAppN` of the arguments left (con-leche `mkAppRange_rest`). -/
theorem mkAppRange_size {F : Expr} {As : Array Expr} {i : Nat} :
    Cached.mkAppRange F As i As.size = Expr.mkAppN F (As.toList.drop i) :=
  Cached.mkAppRange_rest F As i

/-- The length of a level list read off its node is the length of its decode. -/
theorem lsLen_of_decodeLs {st : Store} {h : Handle} {US : List Level} {n : Nat}
    (hd : st.decodeLs h = some US) (hl : st.lsLen? h = some n) : n = US.length := by
  unfold Store.lsLen? at hl
  unfold Store.decodeLs at hd
  cases hv : st.viewLs? h with
  | none => rw [hv] at hl; cases hl
  | some us =>
    rw [hv] at hl hd
    simp only [Option.map_some, Option.some.injEq] at hl
    subst hl
    simp only at hd
    split at hd
    · have : ∀ (us : List Handle) (US : List Level), st.decodeLList us = some US →
          us.length = US.length := by
        intro us
        induction us with
        | nil => intro US h; simp [Store.decodeLList] at h; subst h; rfl
        | cons u us ih =>
          intro US h
          simp only [Store.decodeLList] at h
          obtain ⟨a, b, -, hb, rfl⟩ := opt2_eq_some.mp h
          simp [ih b hb]
      exact this us US hd
    · cases hd

/-- `inst1`: the handle of `Expr.instantiate1`. -/
theorem Red.inst1_runs {s₀ : RState} {b v : Handle} {B V : Expr} (hs : KOKL P env fe s₀)
    (hb : s₀.store.decodeE b = some B) (hv : s₀.store.decodeE v = some V) :
    RunsA P env fe s₀ (Red.inst1 b v) (fun st h => st.decodeE h = some (B.instantiate1 V)) := by
  intro r s' hr
  unfold Red.inst1 at hr
  obtain ⟨st', hi, rfl⟩ := Red.runW_ok.mp hr
  obtain ⟨hwf', hg, hd⟩ := inst1W_spec hs.wf hb hv hi
  exact ⟨hs.grow hwf' hg, hg.ext, hd⟩

/-- `instRevRange`: the handle of the bulk substitution of `args[s:n]` (innermost last). -/
theorem Red.instRevRange_runs {s₀ : RState} {e : Handle} {E : Expr} {args : Array Handle}
    {As : Array Expr} {s n : Nat} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E)
    (ha : ArgsDec s₀.store args As) :
    RunsA P env fe s₀ (Red.instRevRange e args s n)
      (fun st h => st.decodeE h = some (E.instantiateList ((As.extract s n).toList.reverse))) := by
  intro r s' hr
  unfold Red.instRevRange at hr
  obtain ⟨st', hi, rfl⟩ := Red.runW_ok.mp hr
  obtain ⟨hwf', hg, hd⟩ := instRevRangeW_spec hs.wf he ha hi
  exact ⟨hs.grow hwf' hg, hg.ext, hd⟩

theorem askRangeH_runs {s₀ : RState} {e : Handle} {E : Expr} {args : Array Handle} {As : Array Expr} {s n : Nat} (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE e = some E) (ha : ArgsDec s₀.store args As) :
    RunsA P env fe s₀ (askRangeH e args s n) (fun st h => st.decodeE h = some (E.instantiateList ((As.extract s n).toList.reverse))) :=
  RunsA.asksIf (b := deepT s₀.store e) (Red.instRevRange_runs hs.asked he ha) (Red.instRevRange_runs hs he ha)

theorem askBetaH_runs {s₀ : RState} {e t : Handle} {E : Expr} {args : Array Handle} {As : Array Expr} {s n : Nat} (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE t = some E) (ha : ArgsDec s₀.store args As) :
    RunsA P env fe s₀ (askBetaH e t args s n) (fun st h => st.decodeE h = some (E.instantiateList ((As.extract s n).toList.reverse))) :=
  RunsA.asksIf (b := s₀.store.lbr e != 0 || deepT s₀.store t) (Red.instRevRange_runs hs.asked he ha) (Red.instRevRange_runs hs he ha)

/-- `Red.internName` (the `do` form) is M4a's `internName` (the `match` form). -/
theorem Red.internName_eq (st : Store) (N : Name) : Red.internName st N = internName st N := by
  induction N generalizing st with
  | anonymous => rfl
  | str p x ih =>
    simp only [Red.internName, internName, ih]
    cases internName st p with
    | none => rfl
    | some q =>
      obtain ⟨hp, st₁⟩ := q
      simp only [bind, Option.bind]
      cases st₁.internS x <;> rfl
  | num p k ih =>
    simp only [Red.internName, internName, ih]
    cases internName st p with
    | none => rfl
    | some q => rfl

/-- **Interning a name grows the store** (each step is one `intern`). -/
theorem internName_grows {st st' : Store} {N : Name} {h : Handle} (hwf : st.WF)
    (hi : internName st N = some (h, st')) : Kept.Grows st st' := by
  induction N generalizing h st' with
  | anonymous => exact Kept.intern_grows (v := .n .anonymous) hwf trivial hi
  | str p x ih =>
    simp only [internName] at hi
    split at hi
    · exact absurd hi (by simp)
    · rename_i hp st₁ hp₁
      have g₁ := ih hp₁
      obtain ⟨wf₁, -, d₁⟩ := internName_spec hwf hp₁
      split at hi
      · exact absurd hi (by simp)
      · rename_i hs st₂ hs₂
        have g₂ := Kept.intern_grows (v := .s x) wf₁ trivial hs₂
        obtain ⟨wf₂, x₂, d₂⟩ := internS_spec wf₁ hs₂
        exact g₁.trans (g₂.trans (Kept.intern_grows (v := .n (.str hp hs)) wf₂
          (by simp only [Store.KidsOK, decodeN_ext x₂ d₁, d₂, Option.isSome_some, and_self]) hi))
  | num p k ih =>
    simp only [internName] at hi
    split at hi
    · exact absurd hi (by simp)
    · rename_i hp st₁ hp₁
      have g₁ := ih hp₁
      obtain ⟨wf₁, -, d₁⟩ := internName_spec hwf hp₁
      exact g₁.trans (Kept.intern_grows (v := .n (.num hp k)) wf₁
        (by simp only [Store.KidsOK, d₁, Option.isSome_some]) hi)

/-- `nameH`: the handle of the name. -/
theorem Red.nameH_runs {s₀ : RState} {N : Name} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.nameH N) (fun st h => st.decodeN h = some N) := by
  intro r s' hr
  unfold Red.nameH at hr
  obtain ⟨st', hi, rfl⟩ := Red.runW_ok.mp hr
  rw [Red.internName_eq] at hi
  obtain ⟨hwf', hx, hd⟩ := internName_spec hs.wf hi
  exact ⟨hs.grow hwf' (internName_grows hs.wf hi), hx, hd⟩

/-- `findName`: found exactly where con-leche's `find?` is. -/
theorem Red.findName_runs {s₀ : RState} {N : Name} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.findName fe N) (fun _ o => o.isSome = (env.find? N).isSome) := by
  unfold Red.findName
  refine RunsA.bind (Red.nameH_runs hs) fun n s₁ _ hs₁ _ hn => ?_
  intro r s' hr
  obtain ⟨rfl, rfl⟩ := Red.findC_ok.mp hr
  exact ⟨hs₁, Store.Ext.refl _, findV_isSome_iff hs₁.view hn⟩

/-- The `Nat` literal flag: con-leche's `natLitStored` at the view's environment. -/
theorem Red.natLitH_runs {s₀ : RState} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.natLitH fe) (fun _ b => b = natLitStored env) := by
  unfold Red.natLitH
  refine RunsA.bind (Red.findName_runs hs) fun a s₁ _ hs₁ _ ha => ?_
  refine RunsA.bind (Red.findName_runs hs₁) fun b s₂ _ hs₂ _ hb => ?_
  refine RunsA.bind (Red.findName_runs hs₂) fun c s₃ _ hs₃ _ hc => ?_
  exact RunsA.pure' hs₃ (by simp only [natLitStored, ha, hb, hc])

/-- The flag of a string literal: `strLitKept` at the view's environment. -/
theorem Red.strLitH_runs {s₀ : RState} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.strLitH fe) (fun _ b => b = strLitKept env) := by
  intro r s' hr
  simp only [Red.strLitH, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.pure, Except.bind, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨hs, Store.Ext.refl _, strLitH_eq hs.wf hs.view.wk hs.view⟩

/-- The flag of a byte array literal: con-leche's `byteLitStored` at the view's environment. -/
theorem Red.byteLitH_runs {s₀ : RState} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.byteLitH fe) (fun _ b => b = byteLitStored env) := by
  intro r s' hr
  simp only [Red.byteLitH, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.pure, Except.bind, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨hs, Store.Ext.refl _, byteLitH_eq hs.wf hs.view.wk hs.view⟩

/-- A level-list node of decoded levels. -/
theorem Red.mkLs_runs {s₀ : RState} {us : List Handle} {US : List Level} (hs : KOKL P env fe s₀)
    (hd : s₀.store.decodeLList us = some US) :
    RunsA P env fe s₀ (Red.mkLs us) (fun st h => st.decodeLs h = some US) := by
  intro r s' hr
  unfold Red.mkLs at hr
  obtain ⟨st', hi, rfl⟩ := Red.runW_ok.mp hr
  have hk : s₀.store.KidsOK (.ls us) := by
    have h0 := decodeLList_isSome s₀.store us
    rw [hd] at h0
    exact List.all_eq_true.mp h0.symm
  obtain ⟨hwf', hx, hd'⟩ := internLs_spec hs.wf hd hi
  exact ⟨hs.grow hwf' (Kept.intern_grows hs.wf hk hi), hx, hd'⟩

/-- The level `zero`. -/
theorem Red.mkLZero_runs {s₀ : RState} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.runW (·.mkLZero)) (fun st h => st.decodeL h = some .zero) := by
  intro r s' hr
  obtain ⟨st', hi, rfl⟩ := Red.runW_ok.mp hr
  obtain ⟨hwf', hx, hd'⟩ := mkLZero_spec hs.wf hi
  exact ⟨hs.grow hwf' (Kept.intern_grows (v := .l .zero) hs.wf trivial hi), hx, hd'⟩

/-- A constant node of a decoded name and level list. -/
theorem Red.mkConst_runs {s₀ : RState} {n us : Handle} {N : Name} {US : List Level}
    (hs : KOKL P env fe s₀) (hn : s₀.store.decodeN n = some N) (hus : s₀.store.decodeLs us = some US) :
    RunsA P env fe s₀ (Red.mkE (.const n us)) (fun st h => st.decodeE h = some (.const N US)) := by
  intro r s' hr
  unfold Red.mkE at hr
  obtain ⟨st', hi, rfl⟩ := Red.runW_ok.mp hr
  have hk : s₀.store.KidsOK (.e (.const n us)) := by
    simp only [Store.KidsOK, hn, hus, Option.isSome_some, and_self]
  obtain ⟨hwf', hx, hd'⟩ := mkConst_spec hs.wf hn hus hi
  exact ⟨hs.grow hwf' (Kept.intern_grows hs.wf hk hi), hx, hd'⟩

/-- A `Nat` literal node. -/
theorem Red.mkNatLit_runs {s₀ : RState} {k : Nat} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.mkE (.natLit k)) (fun st h => st.decodeE h = some (.lit (.natVal k))) := by
  intro r s' hr
  unfold Red.mkE at hr
  obtain ⟨st', hi, rfl⟩ := Red.runW_ok.mp hr
  obtain ⟨hwf', hx, hd'⟩ := mkNatLit_spec hs.wf hi
  exact ⟨hs.grow hwf' (Kept.intern_grows hs.wf (by simp [Store.KidsOK]) hi), hx, hd'⟩

/-- `const0 n` = `Expr.const n []`. -/
theorem Red.const0_runs {s₀ : RState} {N : Name} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.const0 N) (fun st h => st.decodeE h = some (.const N [])) := by
  unfold Red.const0 Red.lsNil
  refine RunsA.bind (Red.nameH_runs hs) fun n s₁ _ hs₁ _ hn => ?_
  refine RunsA.bind (Red.mkLs_runs (US := []) hs₁ rfl) fun us s₂ _ hs₂ x₂ hus => ?_
  exact Red.mkConst_runs hs₂ (decodeN_ext x₂ hn) hus

/-- `constZ n` = `Expr.const n [zero]`. -/
theorem Red.constZ_runs {s₀ : RState} {N : Name} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.constZ N) (fun st h => st.decodeE h = some (.const N [.zero])) := by
  unfold Red.constZ
  refine RunsA.bind (Red.mkLZero_runs hs) fun z s₁ _ hs₁ _ hz => ?_
  refine RunsA.bind (Red.nameH_runs hs₁) fun n s₂ _ hs₂ x₂ hn => ?_
  have hz' : s₂.store.decodeLList [z] = some [.zero] := by
    simp only [Store.decodeLList, decodeL_ext x₂ hz, opt2]
  refine RunsA.bind (Red.mkLs_runs hs₂ hz') fun us s₃ _ hs₃ x₃ hus => ?_
  exact Red.mkConst_runs hs₃ (decodeN_ext x₃ hn) hus

/-- A list of numerals under `cons` and `ofNat`, built from the back. -/
theorem Red.numTail_runs {α : Type} (g : α → Nat) {ofNat consCh : Handle} {OF CONS NIL : Expr} :
    ∀ (l : List α) {s₀ : RState} {nilE : Handle},
      KOKL P env fe s₀ →
      s₀.store.decodeE ofNat = some OF →
      s₀.store.decodeE consCh = some CONS →
      s₀.store.decodeE nilE = some NIL →
      RunsA P env fe s₀ (l.foldrM (init := nilE) fun c e => do
          let l ← Red.mkE (.natLit (g c))
          let x ← Red.mkApp ofNat l
          let a ← Red.mkApp consCh x
          Red.mkApp a e)
        (fun st h => st.decodeE h = some (l.foldr (init := NIL)
          fun c e => .app (.app CONS (.app OF (.lit (.natVal (g c))))) e)) := by
  intro l
  induction l with
  | nil =>
    intro s₀ nilE hs _ _ hnil
    rw [List.foldrM_nil]
    exact RunsA.pure' hs hnil
  | cons c l ih =>
    intro s₀ nilE hs hof hcc hnil
    rw [List.foldrM_cons]
    refine RunsA.bind (ih hs hof hcc hnil) fun t s₁ _ hs₁ x₁ ht => ?_
    refine RunsA.bind (Red.mkNatLit_runs hs₁) fun lh s₂ _ hs₂ x₂ hl => ?_
    refine RunsA.bind (Red.mkApp_runs hs₂ (decodeE_ext x₂ (decodeE_ext x₁ hof)) hl)
      fun xh s₃ _ hs₃ x₃ hx => ?_
    refine RunsA.bind (Red.mkApp_runs hs₃ (decodeE_ext x₃ (decodeE_ext x₂ (decodeE_ext x₁ hcc))) hx)
      fun ah s₄ _ hs₄ x₄ ha => ?_
    exact Red.mkApp_runs hs₄ ha (decodeE_ext x₄ (decodeE_ext x₃ (decodeE_ext x₂ ht)))

/-- `strLitToCtor`: the handle of con-leche's `strLitOfList`. -/
theorem Red.strLitToCtor_runs {s₀ : RState} {x : String} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.strLitToCtor x) (fun st h => st.decodeE h = some (strLitOfList x)) := by
  unfold Red.strLitToCtor
  refine RunsA.bind (Red.constZ_runs hs) fun cons s₁ _ hs₁ x₁ hcons => ?_
  refine RunsA.bind (Red.const0_runs hs₁) fun ch s₂ _ hs₂ x₂ hch => ?_
  refine RunsA.bind (Red.const0_runs hs₂) fun ofNat s₃ _ hs₃ x₃ hof => ?_
  refine RunsA.bind (Red.constZ_runs hs₃) fun nil0 s₄ _ hs₄ x₄ hnil0 => ?_
  refine RunsA.bind (Red.mkApp_runs hs₄ hnil0 (decodeE_ext x₄ (decodeE_ext x₃ hch)))
    fun nilE s₅ _ hs₅ x₅ hnilE => ?_
  refine RunsA.bind (Red.mkApp_runs hs₅
      (decodeE_ext x₅ (decodeE_ext x₄ (decodeE_ext x₃ (decodeE_ext x₂ hcons))))
      (decodeE_ext x₅ (decodeE_ext x₄ (decodeE_ext x₃ hch))))
    fun consCh s₆ _ hs₆ x₆ hcc => ?_
  refine RunsA.bind (Red.numTail_runs Char.toNat x.toList hs₆
      (decodeE_ext x₆ (decodeE_ext x₅ (decodeE_ext x₄ hof))) hcc (decodeE_ext x₆ hnilE))
    fun tail s₇ _ hs₇ x₇ htail => ?_
  refine RunsA.bind (Red.const0_runs hs₇) fun ofList s₈ _ hs₈ x₈ hol => ?_
  exact Red.mkApp_runs hs₈ hol (decodeE_ext x₈ htail)

/-- `byteLitDataH`: the handle of con-leche's `byteLitData`. -/
theorem Red.byteLitDataH_runs {s₀ : RState} {b : ByteArray} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.byteLitDataH b) (fun st h => st.decodeE h = some (byteLitData b)) := by
  unfold Red.byteLitDataH
  refine RunsA.bind (Red.constZ_runs hs) fun mk0 s₁ _ hs₁ x₁ hmk => ?_
  refine RunsA.bind (Red.const0_runs hs₁) fun u8 s₂ _ hs₂ x₂ hu => ?_
  refine RunsA.bind (Red.constZ_runs hs₂) fun cons s₃ _ hs₃ x₃ hcons => ?_
  refine RunsA.bind (Red.const0_runs hs₃) fun ofNat s₄ _ hs₄ x₄ hof => ?_
  refine RunsA.bind (Red.constZ_runs hs₄) fun nil0 s₅ _ hs₅ x₅ hnil0 => ?_
  have hu₅ := decodeE_ext x₅ (decodeE_ext x₄ (decodeE_ext x₃ hu))
  refine RunsA.bind (Red.mkApp_runs hs₅
      (decodeE_ext x₅ (decodeE_ext x₄ (decodeE_ext x₃ (decodeE_ext x₂ hmk)))) hu₅)
    fun mkU s₆ _ hs₆ x₆ hmkU => ?_
  refine RunsA.bind (Red.mkApp_runs hs₆ (decodeE_ext x₆ (decodeE_ext x₅ (decodeE_ext x₄ hcons)))
      (decodeE_ext x₆ hu₅)) fun consU s₇ _ hs₇ x₇ hcu => ?_
  refine RunsA.bind (Red.mkApp_runs hs₇ (decodeE_ext x₇ (decodeE_ext x₆ hnil0))
      (decodeE_ext x₇ (decodeE_ext x₆ hu₅))) fun nilU s₈ _ hs₈ x₈ hnu => ?_
  refine RunsA.bind (Red.numTail_runs UInt8.toNat b.data.toList hs₈
      (decodeE_ext x₈ (decodeE_ext x₇ (decodeE_ext x₆ (decodeE_ext x₅ hof)))) (decodeE_ext x₈ hcu) hnu)
    fun tail s₉ _ hs₉ x₉ htail => ?_
  exact Red.mkApp_runs hs₉ (decodeE_ext x₉ (decodeE_ext x₈ (decodeE_ext x₇ hmkU))) htail

theorem Red.bytesOf_ok {h : Handle} {s s' : RState} {x : ByteArray} :
    Red.bytesOf h s = .ok (x, s') ↔ s.store.viewB? h = some x ∧ s' = s := Red.readS_ok

/-- A node of a string of a byte array literal over decoded bytes. -/
theorem Red.mkByteLit_runs {s₀ : RState} {w : Handle} {b : ByteArray} (hs : KOKL P env fe s₀)
    (hb : s₀.store.decodeB w = some b) :
    RunsA P env fe s₀ (Red.mkE (.strLit (w + byteMark)))
      (fun st h => st.decodeE h = some (.lit (.byteArrayVal b))) := by
  intro r s' hr
  unfold Red.mkE at hr
  obtain ⟨st', hi, rfl⟩ := Red.runW_ok.mp hr
  obtain ⟨hwf', hx, hd'⟩ := mkByteLit_spec hs.wf hb hi
  exact ⟨hs.grow hwf' (Kept.intern_grows hs.wf (kidsOK_byteLit hb) hi), hx, hd'⟩

/-- A `∀` node over decoded parts. -/
theorem Red.mkPi_runs {s₀ : RState} {t b : Handle} {T B : Expr} (hs : KOKL P env fe s₀)
    (ht : s₀.store.decodeE t = some T) (hb : s₀.store.decodeE b = some B) :
    RunsA P env fe s₀ (Red.mkE (.forallE t b)) (fun st h => st.decodeE h = some (.forallE T B)) := by
  intro r s' hr
  unfold Red.mkE at hr
  obtain ⟨st', hi, rfl⟩ := Red.runW_ok.mp hr
  have hk : s₀.store.KidsOK (.e (.forallE t b)) := by
    simp only [Store.KidsOK, ht, hb, Option.isSome_some, and_self]
  obtain ⟨hwf', hx, hd'⟩ := mkForallE_spec hs.wf ht hb hi
  exact ⟨hs.grow hwf' (Kept.intern_grows hs.wf hk hi), hx, hd'⟩

/-- `ofListTyH`: the type `List.{0} Char → String`. -/
theorem Red.ofListTyH_runs {s₀ : RState} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ Red.ofListTyH
      (fun st h => st.decodeE h = some (.forallE listCharTy (.const stringName []))) := by
  unfold Red.ofListTyH
  refine RunsA.bind (Red.constZ_runs hs) fun l s₁ _ hs₁ x₁ hl => ?_
  refine RunsA.bind (Red.const0_runs hs₁) fun ch s₂ _ hs₂ x₂ hch => ?_
  refine RunsA.bind (Red.mkApp_runs hs₂ (decodeE_ext x₂ hl) hch) fun lc s₃ _ hs₃ x₃ hlc => ?_
  refine RunsA.bind (Red.const0_runs hs₃) fun s s₄ _ hs₄ x₄ hst => ?_
  exact Red.mkPi_runs hs₄ (decodeE_ext x₄ hlc) hst

/-- `charOfNatTyH`: the type `Nat → Char`. -/
theorem Red.charOfNatTyH_runs {s₀ : RState} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ Red.charOfNatTyH
      (fun st h => st.decodeE h = some (.forallE (.const natName []) (.const charName []))) := by
  unfold Red.charOfNatTyH
  refine RunsA.bind (Red.const0_runs hs) fun n s₁ _ hs₁ x₁ hn => ?_
  refine RunsA.bind (Red.const0_runs hs₁) fun ch s₂ _ hs₂ x₂ hch => ?_
  exact Red.mkPi_runs hs₂ (decodeE_ext x₂ hn) hch

/-- `sortOneH`: the type `Sort 1`. -/
theorem Red.sortOneH_runs {s₀ : RState} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ Red.sortOneH (fun st h => st.decodeE h = some (.sort (.succ .zero))) := by
  unfold Red.sortOneH
  refine RunsA.bind (Red.mkLZero_runs hs) fun z s₁ _ hs₁ x₁ hz => ?_
  refine RunsA.bind (Q := fun st h => st.decodeL h = some (.succ .zero)) ?_ fun o s₂ _ hs₂ x₂ ho => ?_
  · intro r s' hr
    obtain ⟨st', hi, rfl⟩ := Red.runW_ok.mp hr
    obtain ⟨hwf', hx, hd'⟩ := mkLSucc_spec hs₁.wf hz hi
    exact ⟨hs₁.grow hwf' (Kept.intern_grows (v := .l (.succ z)) hs₁.wf
      (by simp only [Store.KidsOK, hz, Option.isSome_some]) hi), hx, hd'⟩
  · intro r s' hr
    unfold Red.mkE at hr
    obtain ⟨st', hi, rfl⟩ := Red.runW_ok.mp hr
    obtain ⟨hwf', hx, hd'⟩ := mkSort_spec hs₂.wf ho hi
    exact ⟨hs₂.grow hwf' (Kept.intern_grows (v := .e (.sort o)) hs₂.wf
      (by simp only [Store.KidsOK, ho, Option.isSome_some]) hi), hx, hd'⟩

/-- A read of the state before a computation. -/
theorem RunsA.get_bind {β : Type} {s₀ : RState} {f : RState → RM β} {R : Store → β → Prop}
    (h : RunsA P env fe s₀ (f s₀) R) : RunsA P env fe s₀ ((get : RM RState) >>= f) R := h

/-- **`ofListOnH`**: con-leche's `ofListOn` at the view's environment. -/
theorem Red.ofListOnH_runs (henv : EnvWF env) {s₀ : RState} (hs : KOKL P env fe s₀) :
    RunsA P env fe s₀ (Red.ofListOnH fe) (fun _ b => b = ofListOn env) := by
  unfold Red.ofListOnH ofListOn
  refine RunsA.get_bind ?_
  rw [strTableOkH_eq hs.wf hs.view henv]
  cases strTableOk env with
  | false => exact RunsA.pure' hs rfl
  | true =>
    simp only [ite_true, Bool.true_and]
    refine RunsA.bind (Red.ofListTyH_runs hs) fun tl s₁ _ hs₁ _ htl => ?_
    refine RunsA.get_bind ?_
    have e1 : storedShapeH s₁.store fe true (fe.wk.get .stringOfListName) tl =
        stringOfListOk (env.find? stringOfListName) := by
      rw [(storedShapeH_find hs₁.wf hs₁.view (hs₁.view.wk .stringOfListName) htl).1]; rfl
    rw [e1]
    cases stringOfListOk (env.find? stringOfListName) with
    | false => exact RunsA.pure' hs₁ rfl
    | true =>
      simp only [ite_true, Bool.true_and]
      refine RunsA.bind (Red.charOfNatTyH_runs hs₁) fun tc s₂ _ hs₂ _ htc => ?_
      refine RunsA.get_bind ?_
      have e2 : storedShapeH s₂.store fe true (fe.wk.get .charOfNatName) tc =
          charOfNatOk (env.find? charOfNatName) := by
        rw [(storedShapeH_find hs₂.wf hs₂.view (hs₂.view.wk .charOfNatName) htc).1]; rfl
      rw [e2]
      cases charOfNatOk (env.find? charOfNatName) with
      | false => exact RunsA.pure' hs₂ rfl
      | true =>
        simp only [ite_true, Bool.true_and]
        refine RunsA.bind (Red.sortOneH_runs hs₂) fun s1 s₃ _ hs₃ _ hs1 => ?_
        refine RunsA.get_bind (RunsA.pure' hs₃ ?_)
        rw [(storedShapeH_find hs₃.wf hs₃.view (hs₃.view.wk .charName) hs1).2]; rfl

/-- What an optional handle says of con-leche's optional term. -/
def OptDec (st : Store) : Option Handle → Option Expr → Prop
  | none, none => True
  | some h, some x => st.decodeE h = some x
  | _, _ => False

/-- **`litProjH`**: con-leche's `litProj?` at a decoded literal node. -/
theorem Red.litProjH_runs (henv : EnvWF env) {s₀ : RState} {sn c : Handle} {i w : Nat} {SN : Name} {C : Expr}
    (hs : KOKL P env fe s₀) (hsn : s₀.store.decodeN sn = some SN) (hv : s₀.store.viewE? c = some (.strLit w))
    (hc : s₀.store.decodeE c = some C) :
    RunsA P env fe s₀ (Red.litProjH fe sn i w) (fun st o => OptDec st o (litProj? env SN i C)) := by
  unfold Red.litProjH
  rcases decodeE_lit_of_view hv hc with ⟨hw, x, rfl, hx⟩ | ⟨hw, b, rfl, hb⟩
  · have hn : (sn == fe.wk.get .stringName) = (SN == stringName) :=
      (beq_decodeN hs.wf hsn (hs.view.wk .stringName)).symm
    by_cases hi : i = 0
    · subst hi
      rw [ite_eq_left rfl, ite_eq_left hw, hn]
      cases hN : SN == stringName with
      | false =>
        refine RunsA.pure' hs ?_
        simp only [litProj?, hN, Bool.false_and]; trivial
      | true =>
        rw [ite_eq_left rfl]
        refine RunsA.bind (Red.strLitH_runs hs) fun f s₁ _ hs₁ x₁ hf => ?_
        subst hf
        cases hk : strLitKept env with
        | false => exact RunsA.throw'
        | true =>
          rw [ite_eq_left rfl]
          refine RunsA.get_bind ?_
          rw [strTableOkH_eq hs₁.wf hs₁.view henv]
          have hst := strLitKept_stored hk
          cases ht : strTableOk env with
          | false =>
            refine RunsA.pure' hs₁ ?_
            simp only [litProj?, hN, hst, ht, Bool.and_false]; trivial
          | true =>
            rw [ite_eq_left rfl]
            refine RunsA.bind (Red.mkByteLit_runs hs₁ (decodeB_of_decodeS (decodeS_ext x₁ hx)))
              fun h s₂ _ hs₂ _ hh => ?_
            refine RunsA.pure' hs₂ ?_
            simp only [litProj?, hN, hst, ht, beq_self_eq_true, Bool.and_self, ite_true]
            exact hh
    · rw [ite_eq_right hi]
      refine RunsA.pure' hs ?_
      have hi' : (i == 0) = false := beq_eq_false_iff_ne.mpr hi
      simp only [litProj?, hi', Bool.and_false, Bool.false_and]; trivial
  · have hn : (sn == fe.wk.get .byteArrayName) = (SN == byteArrayName) :=
      (beq_decodeN hs.wf hsn (hs.view.wk .byteArrayName)).symm
    by_cases hi : i = 0
    · subst hi
      rw [ite_eq_left rfl, ite_eq_right hw, hn]
      cases hN : SN == byteArrayName with
      | false =>
        refine RunsA.pure' hs ?_
        simp only [litProj?, hN, Bool.false_and]; trivial
      | true =>
        rw [ite_eq_left rfl]
        refine RunsA.bind (Red.byteLitH_runs hs) fun f s₁ _ hs₁ x₁ hf => ?_
        subst hf
        cases hst : byteLitStored env with
        | false =>
          refine RunsA.pure' hs₁ ?_
          simp only [litProj?, hN, hst, Bool.and_false, Bool.false_and]; trivial
        | true =>
          rw [ite_eq_left rfl]
          refine RunsA.get_bind ?_
          rw [byteTableOkH_eq hs₁.wf hs₁.view henv]
          cases ht : byteTableOk env with
          | false =>
            refine RunsA.pure' hs₁ ?_
            simp only [litProj?, hN, hst, ht, Bool.and_false]; trivial
          | true =>
            rw [ite_eq_left rfl]
            refine RunsA.bind_read (fun a s h => (Red.bytesOf_ok.mp h).2) ?_
            intro b' hb'
            have h1 := (Red.bytesOf_ok.mp hb').1
            have h2 : s₁.store.viewB? (w - byteMark) = some b := decodeB_ext x₁ hb
            rw [h2] at h1
            obtain rfl := Option.some.inj h1
            refine RunsA.bind (Red.byteLitDataH_runs hs₁) fun h s₂ _ hs₂ _ hh => ?_
            refine RunsA.pure' hs₂ ?_
            simp only [litProj?, hN, hst, ht, beq_self_eq_true, Bool.and_self, ite_true]
            exact hh
    · rw [ite_eq_right hi]
      refine RunsA.pure' hs ?_
      have hi' : (i == 0) = false := beq_eq_false_iff_ne.mpr hi
      simp only [litProj?, hi', Bool.and_false, Bool.false_and]; trivial

/-- con-leche's old string rule answers `none` where the left side is no string literal or the right side is no
application of a constant at no levels. -/
theorem strOfListExpand_none {a b : Expr}
    (h : ∀ s c x, a = .lit (.strVal s) → b = .app (.const c []) x → (c == stringOfListName) = false) :
    strOfListExpand env a b = none := by
  unfold strOfListExpand
  split
  · rename_i s c x
    rw [h s c x rfl rfl, Bool.false_and]; rfl
  · rfl

/-- **`strOfListExpandH`**: con-leche's `strOfListExpand` on decoded terms. -/
theorem Red.strOfListExpandH_runs (henv : EnvWF env) {s₀ : RState} {a b : Handle} {A B : Expr}
    (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b = some B) :
    RunsA P env fe s₀ (Red.strOfListExpandH fe a b) (fun st o => OptDec st o (strOfListExpand env A B)) := by
  have hnone : strOfListExpand env A B = none →
      RunsA P env fe s₀ (pure none : RM (Option Handle)) (fun st o => OptDec st o (strOfListExpand env A B)) :=
    fun h => RunsA.pure' hs (by rw [h]; trivial)
  unfold Red.strOfListExpandH
  refine RunsA.bind_read (fun a s h => (Red.view_ok.mp h).2) ?_
  intro u hu'
  have hu := (Red.view_ok.mp hu').1
  refine RunsA.bind_read (fun a s h => (Red.view_ok.mp h).2) ?_
  intro v hv'
  have hv := (Red.view_ok.mp hv').1
  split
  · rename_i w f x
    obtain ⟨F, X, rfl, hF, -⟩ := decodeE_app_of_view hv hb
    rcases decodeE_lit_of_view hu ha with ⟨hw, s, rfl, hstr⟩ | ⟨hw, bs, rfl, -⟩
    · rw [ite_eq_left hw]
      refine RunsA.bind_read (fun a s h => (Red.view_ok.mp h).2) ?_
      intro g hg'
      have hg := (Red.view_ok.mp hg').1
      split
      · rename_i c us
        obtain ⟨N, US, rfl, hN, hUS⟩ := decodeE_const_of_view hg hF
        have hn : (c == fe.wk.get .stringOfListName) = (N == stringOfListName) :=
          (beq_decodeN hs.wf hN (hs.view.wk .stringOfListName)).symm
        rw [hn]
        cases hc : N == stringOfListName with
        | false =>
          exact hnone (strOfListExpand_none fun s c x _ h => by
            obtain ⟨h, -⟩ := Expr.app.inj h; obtain ⟨rfl, -⟩ := Expr.const.inj h; exact hc)
        | true =>
          rw [ite_eq_left rfl]
          refine RunsA.bind_read (fun a s h => (Red.lsLen_ok.mp h).2) ?_
          intro n hn'
          have hlen := lsLen_of_decodeLs hUS (Red.lsLen_ok.mp hn').1
          cases US with
          | cons U US =>
            rw [ite_eq_right (by rw [hlen]; simp)]
            exact hnone (strOfListExpand_none fun s c x _ h => by
              obtain ⟨h, -⟩ := Expr.app.inj h; obtain ⟨-, h⟩ := Expr.const.inj h; cases h)
          | nil =>
            rw [ite_eq_left (by rw [hlen]; rfl)]
            refine RunsA.bind (Red.ofListOnH_runs henv hs) fun o s₁ _ hs₁ x₁ ho => ?_
            subst ho
            cases hon : ofListOn env with
            | false =>
              refine RunsA.pure' hs₁ ?_
              simp only [strOfListExpand, hc, hon, Bool.and_false]; trivial
            | true =>
              rw [ite_eq_left rfl]
              refine RunsA.bind_read (fun a s h => (Red.strOf_ok.mp h).2) ?_
              intro s' hs'
              have h1 := (Red.strOf_ok.mp hs').1
              have h2 : s₁.store.viewS? w = some s := decodeS_ext x₁ hstr
              rw [h2] at h1
              obtain rfl := Option.some.inj h1
              refine RunsA.bind (Red.strLitToCtor_runs hs₁) fun h s₂ _ hs₂ _ hh => ?_
              refine RunsA.pure' hs₂ ?_
              simp only [strOfListExpand, hc, hon, Bool.and_self, ite_true]
              exact hh
      · rename_i hne
        exact hnone (strOfListExpand_none fun s c x _ h => by
          obtain ⟨rfl, -⟩ := Expr.app.inj h
          obtain ⟨_, _, hv', -⟩ := decodeE_const_inv hF
          rw [hg] at hv'; exact absurd (Option.some.inj hv') (hne _ _))
    · rw [ite_eq_right hw]
      exact hnone (strOfListExpand_none fun s c x h _ => by cases h)
  · rename_i hne
    refine hnone (strOfListExpand_none fun s c x h h' => ?_)
    subst h h'
    obtain ⟨w, hvw, -⟩ := decodeE_strLit_inv ha
    obtain ⟨f, y, hvf, -⟩ := decodeE_app_inv hb
    rw [hu] at hvw; rw [hv] at hvf
    exact absurd (Option.some.inj hvf) (hne _ _ _ (Option.some.inj hvw))

/-- The lookup by a name handle: con-leche's `find?` of the decoded name (through `EnvOKV`). -/
theorem findV_decCI {s : RState} (hs : KOK P env fe s) {n : Handle} {N : Name}
    (hn : s.store.decodeN n = some N) : (fe.findV s.store n).bind s.store.decCI = env.find? N :=
  hs.view.find n N hn

end ConLecheX86.Link
