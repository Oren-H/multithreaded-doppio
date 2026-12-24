-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M3a.CloseLink
public import ConLecheX86.M3c.Link.PlainPair
public import ConLecheX86.M3c.Link.PropRead
public import ConLecheX86.M3c.Link.IotaAt
public import ConLecheX86.M3a.Inst1Link
public import ConLecheX86.M3a.AbstractLink
public import ConLecheX86.M3k.Levels
public import ConLecheX86.M3k.LevelsKeep
public import ConLecheX86.M3k.Grow

@[expose] public section

namespace ConLecheX86.Link.M3c

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH} {s₀ : RState}

/-! ## The step frame: sequencing -/

theorem certs_bind {α β : Type} {s₀ : RState} {c : RM α} {f : α → RM β} {Q : α → Store → Prop}
    {R' : β → Store → Prop} (hc : Step P env fe s₀ c Q)
    (hf : ∀ a s₁, KOKL P env fe s₁ → s₀.store.Ext s₁.store → Q a s₁.store →
      Step P env fe s₁ (f a) R') :
    Step P env fe s₀ (c >>= f) R' :=
  step_of_runs (Runs.bind (runs_of_step hc) (fun a s₁ _ hk hx hq => runs_of_step (hf a s₁ hk hx hq)))

theorem certs_pure {α : Type} {s₀ : RState} {a : α} {R' : α → Store → Prop}
    (hs : KOKL P env fe s₀) (h : R' a s₀.store) : Step P env fe s₀ (pure a) R' :=
  step_of_runs (Runs.pure' hs h)

theorem certs_mono {α : Type} {s₀ : RState} {c : RM α} {Q Q' : α → Store → Prop}
    (h : Step P env fe s₀ c Q) (hq : ∀ r st, s₀.store.Ext st → Q r st → Q' r st) :
    Step P env fe s₀ c Q' :=
  step_of_runs ((runs_of_step h).mono (fun st r hx hr => hq r st hx hr))

theorem certs_ok_bind {α β ε : Type} {x : α} {f : α → Except ε β} :
    (Except.ok x >>= f) = f x := rfl

/-! ## The knot's slots in the step form, the answers named through `R` -/

theorem certs_inferIO (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat} {i : H} {e : Expr}
    (hs : KOKL P env fe s₀) (hd : s₀.store.decodeE i = some e) (hw : Expr.WScoped d e) :
    Step P env fe s₀ (k.inferIO d i) (fun r st =>
      ∃ v, st.decodeE r = some v ∧ Expr.WScoped d v ∧ (R eager env).inferIO d e = .ok v) :=
  hk.inferIO s₀ d i e hs hd hw

theorem certs_infer (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat} {i : H} {e : Expr}
    (hs : KOKL P env fe s₀) (hd : s₀.store.decodeE i = some e) (hw : Expr.WScoped d e) :
    Step P env fe s₀ (k.infer d i) (fun r st =>
      ∃ v, st.decodeE r = some v ∧ Expr.WScoped d v ∧ (R eager env).infer d e = .ok v) :=
  hk.infer s₀ d i e hs hd hw

theorem certs_whnf (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat} {i : H} {e : Expr}
    (hs : KOKL P env fe s₀) (hd : s₀.store.decodeE i = some e) (hw : Expr.WScoped d e) :
    Step P env fe s₀ (k.whnf d i) (fun r st =>
      ∃ v, st.decodeE r = some v ∧ Expr.WScoped d v ∧ (R eager env).whnf d e = .ok v) :=
  hk.whnf s₀ d i e hs hd hw

theorem certs_defeq (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat} {i j : H} {a b : Expr}
    (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE i = some a) (hb : s₀.store.decodeE j = some b)
    (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    Step P env fe s₀ (k.defeq d i j) (fun x _ => (R eager env).defeq d a b = .ok x) :=
  hk.defeq s₀ d i j a b hs ha hb hwa hwb

/-! ## Scope facts (con-leche `Expr.WScoped`) -/

theorem certs_ws_app {d : Nat} {f a : Expr} (hf : Expr.WScoped d f) (ha : Expr.WScoped d a) :
    Expr.WScoped d (.app f a) := by
  rw [Expr.WScoped]; exact ⟨hf, ha⟩

theorem certs_ws_lam {d : Nat} {t b : Expr} (ht : Expr.WScoped d t) (hb : Expr.WScoped d b) :
    Expr.WScoped d (.lam t b) := by
  rw [Expr.WScoped]; exact ⟨ht, hb⟩

theorem certs_ws_fvar {d : Nat} {t : Expr} (ht : Expr.WScoped d t) :
    Expr.WScoped (d + 1) (.fvar d t) := by
  rw [Expr.WScoped]; exact ⟨Nat.lt_succ_self d, ht⟩

theorem certs_ws_forallE {d : Nat} {t b : Expr} (h : Expr.WScoped d (.forallE t b)) :
    Expr.WScoped d t ∧ Expr.WScoped d b := by
  rw [Expr.WScoped] at h; exact h

/-! ## Reads of a node, and what they say of the decode -/

/-- A `viewE` leaves the state: the continuation runs from the same state, with the view at hand. -/
theorem certs_bind_viewE {β : Type} {s₀ : RState} {h : H} {f : NodeE → RM β}
    {R' : β → Store → Prop}
    (hf : ∀ v, s₀.store.viewE? h = some v → Step P env fe s₀ (f v) R') :
    Step P env fe s₀ (viewE h >>= f) R' := by
  apply step_of_runs
  exact Runs.bind_read (fun a s₁ h1 => (viewE_ok.mp h1).2)
    (fun v h1 => runs_of_step (hf v (viewE_ok.mp h1).1))

/-- A `∀` view of a decoded handle: the decode is a `∀` of the children's decodes. -/
theorem certs_forallE_view {st : Store} (hwf : st.WF) {h t b : H} {E : Expr}
    (hv : st.viewE? h = some (.forallE t b)) (hd : st.decodeE h = some E) :
    ∃ T B, E = .forallE T B ∧ st.decodeE t = some T ∧ st.decodeE b = some B := by
  have h1 := decodeE_of_view hwf hv
  simp only at h1
  rw [hd] at h1
  obtain ⟨x, y, hx, hy, he⟩ := opt2_eq_some.mp h1.symm
  exact ⟨x, y, he.symm, hx, hy⟩

/-- A view that is no `∀`: the decode is no `∀`. -/
theorem certs_not_forallE {st : Store} {h : H} {v : NodeE} {E : Expr}
    (hv : st.viewE? h = some v) (hne : ∀ t b, v = .forallE t b → False)
    (hd : st.decodeE h = some E) : ∀ T B, E ≠ .forallE T B := by
  rintro T B rfl
  obtain ⟨t, b, hv', -⟩ := decodeE_forallE_inv hd
  rw [hv] at hv'; cases hv'; exact hne t b rfl

/-- A sort view of a decoded handle: the decode is a sort of the level's decode. -/
theorem certs_sort_view {st : Store} (hwf : st.WF) {h u : H} {E : Expr}
    (hv : st.viewE? h = some (.sort u)) (hd : st.decodeE h = some E) :
    ∃ U, E = .sort U ∧ st.decodeL u = some U := by
  have h1 := decodeE_of_view hwf hv
  simp only at h1
  rw [hd] at h1
  obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h1.symm
  exact ⟨x, he.symm, hx⟩

/-- A view that is no sort: the decode is no sort. -/
theorem certs_not_sort {st : Store} {h : H} {v : NodeE} {E : Expr}
    (hv : st.viewE? h = some v) (hne : ∀ u, v = .sort u → False)
    (hd : st.decodeE h = some E) : ∀ U, E ≠ .sort U := by
  rintro U rfl
  obtain ⟨u, hv', -⟩ := decodeE_sort_inv hd
  rw [hv] at hv'; cases hv'; exact hne u rfl

/-! ## Interns (M1's makers, `certs_kok_intern`) -/

theorem certs_kok_intern {s : RState} {v : Node} {h : Handle} {st' : Store} (hs : KOK P env fe s)
    (hk : s.store.KidsOK v) (hi : s.store.intern v = some (h, st')) :
    KOK P env fe { s with store := st' } :=
  hs.grow (intern_spec hs.wf hk hi).1 (Kept.intern_grows hs.wf hk hi)

/-- The same over `KOKL`: an intern leaves `loc` and `lgen` alone, so `KOKL.grow` carries `LOK` along. -/
theorem certs_kokl_intern {s : RState} {v : Node} {h : Handle} {st' : Store}
    (hs : KOKL P env fe s) (hk : s.store.KidsOK v) (hi : s.store.intern v = some (h, st')) :
    KOKL P env fe { s with store := st' } :=
  hs.grow (intern_spec hs.wf hk hi).1 (Kept.intern_grows hs.wf hk hi)

theorem certs_mkApp {s₀ : RState} {f a : H} {F A : Expr} (hs : KOKL P env fe s₀)
    (hf : s₀.store.decodeE f = some F) (ha : s₀.store.decodeE a = some A) :
    Step P env fe s₀ (mkAppH f a) (fun r st => st.decodeE r = some (.app F A)) := by
  refine step_iff_run.mpr fun r s' hr => ?_
  unfold mkAppH mkE at hr
  obtain ⟨st', hi, rfl⟩ := liftW_ok.mp hr
  obtain ⟨-, hx, hd⟩ := mkApp_spec hs.wf hf ha hi
  exact ⟨certs_kokl_intern hs (by simp [Store.KidsOK, hf, ha]) hi, hx, hd⟩

theorem certs_mkLam {s₀ : RState} {t b : H} {T B : Expr} (hs : KOKL P env fe s₀)
    (ht : s₀.store.decodeE t = some T) (hb : s₀.store.decodeE b = some B) :
    Step P env fe s₀ (mkLamH t b) (fun r st => st.decodeE r = some (.lam T B)) := by
  refine step_iff_run.mpr fun r s' hr => ?_
  unfold mkLamH mkE at hr
  obtain ⟨st', hi, rfl⟩ := liftW_ok.mp hr
  obtain ⟨-, hx, hd⟩ := mkLam_spec hs.wf ht hb hi
  exact ⟨certs_kokl_intern hs (by simp [Store.KidsOK, ht, hb]) hi, hx, hd⟩

theorem certs_levelZero {s₀ : RState} (hs : KOKL P env fe s₀) :
    Step P env fe s₀ levelZeroH (fun r st => st.decodeL r = some .zero) := by
  refine step_iff_run.mpr fun r s' hr => ?_
  unfold levelZeroH mkL at hr
  obtain ⟨st', hi, rfl⟩ := liftW_ok.mp hr
  obtain ⟨-, hx, hd⟩ := mkLZero_spec hs.wf hi
  exact ⟨certs_kokl_intern (v := .l .zero) hs trivial hi, hx, hd⟩

/-! ## The substitution walks -/

theorem certs_runW_ok {α : Type} {f : Store → Option (α × Store)} {s s' : RState} {r : α} :
    Red.runW f s = .ok (r, s') ↔ ∃ st', f s.store = some (r, st') ∧ s' = { s with store := st' } := by
  unfold Red.runW
  cases hf : f s.store with
  | none => rm_simp [hf]
  | some p =>
    obtain ⟨a, st'⟩ := p; rm_simp [hf, eq_comm]
    exact ⟨fun ⟨h1, h2⟩ => ⟨st', ⟨h1, rfl⟩, h2⟩, fun ⟨_, ⟨h1, h3⟩, h2⟩ => ⟨h1, h3 ▸ h2⟩⟩

theorem certs_inst1 {s₀ : RState} {e v : H} {E V : Expr} (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE e = some E) (hv : s₀.store.decodeE v = some V) :
    Step P env fe s₀ (Red.inst1 e v) (fun r st => st.decodeE r = some (E.instantiate1 V)) := by
  refine step_iff_run.mpr fun r s' hr => ?_
  unfold Red.inst1 at hr
  obtain ⟨st', hi, rfl⟩ := certs_runW_ok.mp hr
  obtain ⟨hwf, hg, hd⟩ := inst1W_spec hs.wf he hv hi
  exact ⟨hs.grow hwf hg, hg.ext, hd⟩

/-- One binder closed (`closeH`). -/
theorem certs_close1 {s₀ : RState} {e v : H} {E : Expr} {d : Nat} (hs : KOKL P env fe s₀) (hN : Nest s₀.store [v] d)
    (he : s₀.store.decodeE e = some E) :
    Step P env fe s₀ (closeH d [v] e) (fun r st => st.decodeE r = some (E.abstract1 d)) :=
  step_of_runs fun r s' hr => by
    obtain ⟨h1, h2, h3⟩ := closeH_runs hs hN he r s' hr
    exact ⟨h1, h2, by rw [← abstractRange_one]; exact h3⟩

/-! ## The level comparison through the memo -/

/-- The level comparison in the step form. -/
theorem certs_isEquivLH {s₀ : RState} {u v : H} {lu lv : Level} (hs : KOKL P env fe s₀)
    (hu : s₀.store.decodeL u = some lu) (hv : s₀.store.decodeL v = some lv) :
    Step P env fe s₀ (isEquivLH u v) (fun r _ => r = some (Level.isEquiv lu lv)) := by
  refine step_iff_run.mpr fun r s' hr => ?_
  obtain ⟨h1, h2, h3⟩ := isEquivLH_specL hs hu hv hr
  exact ⟨h1, h2.ext, h3⟩

/-- An exhausted comparison declines (no successful run); a verdict is passed on. -/
theorem certs_liftFueled {α : Type} {s₀ : RState} {o : Option α} (hs : KOKL P env fe s₀) :
    Step P env fe s₀ (liftFueledH o) (fun r _ => o = some r) := by
  cases o with
  | some a => exact certs_pure hs rfl
  | none => exact step_iff_run.mpr fun r s' hr => absurd hr RM.throw_ok

/-! ## Lists decoded pointwise (`Option`'s `mapM`) -/

theorem certs_mapM_cons {α β : Type} {f : α → Option β} {a : α} {as : List α} {bs : List β}
    (h : (a :: as).mapM f = some bs) :
    ∃ b bs', f a = some b ∧ as.mapM f = some bs' ∧ bs = b :: bs' := by
  simp only [List.mapM_cons] at h
  cases ha : f a with
  | none => simp [ha] at h
  | some b =>
    cases has : as.mapM f with
    | none => simp [ha, has] at h
    | some bs' =>
      simp [ha, has] at h
      exact ⟨b, bs', rfl, rfl, h.symm⟩

theorem certs_mapM_cons_some {α β : Type} {f : α → Option β} {a : α} {as : List α} {b : β}
    {bs : List β} (ha : f a = some b) (has : as.mapM f = some bs) :
    (a :: as).mapM f = some (b :: bs) := by
  simp [List.mapM_cons, ha, has]

theorem certs_mapM_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {ts : List β}, l.mapM f = some ts → l.length = ts.length
  | [], ts, h => by simp at h; subst h; rfl
  | a :: l, ts, h => by
    obtain ⟨b, ts', -, hl, rfl⟩ := certs_mapM_cons h
    simp [certs_mapM_length hl]

theorem certs_mapM_take {α β : Type} {f : α → Option β} :
    ∀ (n : Nat) {l : List α} {ts : List β}, l.mapM f = some ts → (l.take n).mapM f = some (ts.take n)
  | 0, l, ts, _ => by simp
  | n + 1, [], ts, h => by simp at h; subst h; simp
  | n + 1, a :: l, ts, h => by
    obtain ⟨b, ts', hb, hl, rfl⟩ := certs_mapM_cons h
    simp only [List.take_succ_cons]
    exact certs_mapM_cons_some hb (certs_mapM_take n hl)

theorem certs_mapM_drop {α β : Type} {f : α → Option β} :
    ∀ (n : Nat) {l : List α} {ts : List β}, l.mapM f = some ts → (l.drop n).mapM f = some (ts.drop n)
  | 0, l, ts, h => by simpa using h
  | n + 1, [], ts, h => by simp at h; subst h; simp
  | n + 1, a :: l, ts, h => by
    obtain ⟨b, ts', hb, hl, rfl⟩ := certs_mapM_cons h
    simp only [List.drop_succ_cons]
    exact certs_mapM_drop n hl

theorem certs_mapM_mem {α β : Type} {f : α → Option β} {x : α} :
    ∀ {l : List α} {ts : List β}, l.mapM f = some ts → x ∈ l → ∃ y, f x = some y
  | [], _, _, hx => by simp at hx
  | a :: l, ts, h, hx => by
    obtain ⟨b, ts', hb, hl, rfl⟩ := certs_mapM_cons h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, hb⟩
    · exact certs_mapM_mem hl hx

theorem certs_mapM_reverse {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {ts : List β}, l.mapM f = some ts → l.reverse.mapM f = some ts.reverse
  | [], ts, h => by simp at h; subst h; rfl
  | a :: l, ts, h => by
    obtain ⟨b, ts', hb, hl, rfl⟩ := certs_mapM_cons h
    rw [List.reverse_cons, List.mapM_append, certs_mapM_reverse hl]
    simp [hb]

/-- A search over a pointwise-decoded list: the decode of the hit is the hit of the decoded search,
when the two predicates agree through the decode. -/
theorem certs_find_bind {α β : Type} {f : α → Option β} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ x y, f x = some y → p x = q y) :
    ∀ {l : List α} {ts : List β}, l.mapM f = some ts → (l.find? p).bind f = ts.find? q
  | [], ts, h => by simp at h; subst h; rfl
  | a :: l, ts, h => by
    obtain ⟨b, ts', hb, hl, rfl⟩ := certs_mapM_cons h
    simp only [List.find?_cons, hpq a b hb]
    cases q b
    · exact certs_find_bind hpq hl
    · simp [hb]

/-! ## Spines on handles (M3a's `Red.appFn`, `Red.appArgs`): the decodes -/

theorem certs_getAppFn_self {st : Store} {h : H} {v : NodeE} {E : Expr} (hv : st.viewE? h = some v)
    (hne : ∀ f a, v = .app f a → False) (hd : st.decodeE h = some E) : E.getAppFn = E := by
  cases E with
  | app F X =>
    obtain ⟨f, a, hv', -⟩ := decodeE_app_inv hd
    rw [hv] at hv'; cases hv'; exact absurd rfl (hne f a)
  | _ => rfl

theorem certs_getAppArgs_nil {st : Store} {h : H} {v : NodeE} {E : Expr} (hv : st.viewE? h = some v)
    (hne : ∀ f a, v = .app f a → False) (hd : st.decodeE h = some E) : E.getAppArgs = [] := by
  cases E with
  | app F X =>
    obtain ⟨f, a, hv', -⟩ := decodeE_app_inv hd
    rw [hv] at hv'; cases hv'; exact absurd rfl (hne f a)
  | _ => rfl

theorem certs_app_view {st : Store} (hwf : st.WF) {h f a : H} {E : Expr}
    (hv : st.viewE? h = some (.app f a)) (hd : st.decodeE h = some E) :
    ∃ F X, E = .app F X ∧ st.decodeE f = some F ∧ st.decodeE a = some X := by
  have h1 := decodeE_of_view hwf hv
  simp only at h1
  rw [hd] at h1
  obtain ⟨x, y, hx, hy, he⟩ := opt2_eq_some.mp h1.symm
  exact ⟨x, y, he.symm, hx, hy⟩

theorem certs_appFnS {st : Store} (hwf : st.WF) (h : H) :
    ∀ {f : H} {E : Expr}, Red.appFnS st h = some f → st.decodeE h = some E →
      st.decodeE f = some E.getAppFn := by
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro f E hf hd
    unfold Red.appFnS at hf
    split at hf
    · rename_i g x hv
      split at hf
      · rename_i hlt
        obtain ⟨G, X, rfl, hg, -⟩ := certs_app_view hwf hv hd
        exact (ih g hlt (E := G) hf hg : _)
      · cases hf
    · rename_i v hne hv
      cases hf
      rw [certs_getAppFn_self hv hne hd]; exact hd
    · cases hf

theorem certs_appArgsAccS {st : Store} (hwf : st.WF) (h : H) :
    ∀ {acc l : List H} {E : Expr} {As : List Expr}, Red.appArgsAccS st h acc = some l →
      st.decodeE h = some E → st.decodeList acc = some As →
      st.decodeList l = some (E.getAppArgs ++ As) := by
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro acc l E As hl hd hacc
    unfold Red.appArgsAccS at hl
    split at hl
    · rename_i g x hv
      split at hl
      · rename_i hlt
        obtain ⟨G, X, rfl, hg, hx⟩ := certs_app_view hwf hv hd
        have := ih g hlt (acc := x :: acc) (As := X :: As) hl hg
          (by unfold Store.decodeList at hacc ⊢; exact certs_mapM_cons_some hx hacc)
        simpa [Expr.getAppArgs, List.append_assoc] using this
      · cases hl
    · rename_i v hne hv
      cases hl
      rw [certs_getAppArgs_nil hv hne hd]; simpa using hacc
    · cases hl

theorem certs_readS_ok {α : Type} {g : Store → Option α} {s s' : RState} {a : α} :
    Red.readS g s = .ok (a, s') ↔ g s.store = some a ∧ s' = s := by
  unfold Red.readS
  cases hv : g s.store <;> rm_simp [hv, eq_comm]

/-- The spine head's view: the continuation runs from the same state, with a handle that decodes to
the head and its view. -/
theorem certs_bind_headView {β : Type} {s₀ : RState} {a : H} {A : Expr} {f : NodeE → RM β}
    {R' : β → Store → Prop} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hf : ∀ h v, s₀.store.viewE? h = some v → s₀.store.decodeE h = some A.getAppFn →
      Step P env fe s₀ (f v) R') :
    Step P env fe s₀ (headViewH a >>= f) R' := by
  have hrun : ∀ v s₁, headViewH a s₀ = .ok (v, s₁) → s₁ = s₀ ∧
      ∃ h, Red.appFnS s₀.store a = some h ∧ s₀.store.viewE? h = some v := by
    intro v s₁ h1
    unfold headViewH Red.appFn at h1
    obtain ⟨g, s₂, h2, h3⟩ := RM.bind_ok.mp h1
    obtain ⟨hg, rfl⟩ := certs_readS_ok.mp h2
    obtain ⟨hv, rfl⟩ := viewE_ok.mp h3
    exact ⟨rfl, g, hg, hv⟩
  apply step_of_runs
  refine Runs.bind_read (fun v s₁ h1 => (hrun v s₁ h1).1) (fun v h1 => ?_)
  obtain ⟨-, g, hg, hv⟩ := hrun v s₀ h1
  exact runs_of_step (hf g v hv (certs_appFnS hs.wf a hg ha))

/-- The spine's arguments: the continuation runs from the same state, with the decoded arguments. -/
theorem certs_bind_appArgs {β : Type} {s₀ : RState} {a : H} {A : Expr} {f : List H → RM β}
    {R' : β → Store → Prop} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hf : ∀ l, s₀.store.decodeList l = some A.getAppArgs → Step P env fe s₀ (f l) R') :
    Step P env fe s₀ (Red.appArgs a >>= f) R' := by
  apply step_of_runs
  refine Runs.bind_read (fun v s₁ h1 => (certs_readS_ok.mp h1).2) (fun l h1 => ?_)
  have hl := certs_appArgsAccS hs.wf a (certs_readS_ok.mp h1).1 ha (As := []) rfl
  rw [List.append_nil] at hl
  exact runs_of_step (hf l hl)

/-- A const view of a decoded handle: the decode is a const of the children's decodes. -/
theorem certs_const_view {st : Store} (hwf : st.WF) {h n us : H} {E : Expr}
    (hv : st.viewE? h = some (.const n us)) (hd : st.decodeE h = some E) :
    ∃ N US, E = .const N US ∧ st.decodeN n = some N ∧ st.decodeLs us = some US := by
  have h1 := decodeE_of_view hwf hv
  simp only at h1
  rw [hd] at h1
  obtain ⟨x, y, hx, hy, he⟩ := opt2_eq_some.mp h1.symm
  exact ⟨x, y, he.symm, hx, hy⟩

/-- A view that is no const: the decode is no const. -/
theorem certs_not_const {st : Store} {h : H} {v : NodeE} {E : Expr}
    (hv : st.viewE? h = some v) (hne : ∀ n us, v = .const n us → False)
    (hd : st.decodeE h = some E) : ∀ N US, E = .const N US → False := by
  rintro N US rfl
  obtain ⟨n, us, hv', -⟩ := decodeE_const_inv hd
  rw [hv] at hv'; cases hv'; exact hne n us rfl

/-! ## The environment view: lookups by name handle -/

theorem certs_bind_findC {β : Type} {s₀ : RState} {c : H} {C : Name} {f : Option CInfoH → RM β}
    {R' : β → Store → Prop} (hs : KOKL P env fe s₀) (hc : s₀.store.decodeN c = some C)
    (hf : ∀ o, o.bind s₀.store.decCI = env.find? C → (∀ c', o = some c' → (s₀.store.decCI c').isSome) →
      Step P env fe s₀ (f o) R') :
    Step P env fe s₀ (findC fe c >>= f) R' := by
  apply step_of_runs
  refine Runs.bind_read (fun v s₁ h1 => (findC_ok.mp h1).2) (fun o h1 => ?_)
  obtain ⟨rfl, -⟩ := findC_ok.mp h1
  exact runs_of_step (hf _ (hs.view.find c C hc) (fun c' hc' => findV_decCI_isSome hs.view hc'))

theorem certs_findTableV {st : Store} {V : EnvV} {env : Env} (hwf : st.WF) (hV : EnvOKV st V env)
    {T : H} {N : Name} (hT : st.decodeN T = some N) :
    match V.findTableV st T with
    | some t => ∃ p, st.decPT t = some p ∧ env.findTable? N = some p
    | none => env.findTable? N = none := by
  have hfind := hV.find T N hT
  have hiff : (V.findV st T).isSome = (env.find? N).isSome := by
    cases hc : V.findV st T with
    | none => rw [hc] at hfind; simp only [Option.bind_none] at hfind; simp [← hfind]
    | some c =>
      rw [hc] at hfind
      obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (findV_decCI_isSome hV hc)
      simp only [Option.bind_some, hci] at hfind; simp [← hfind]
  obtain ⟨ts, hts, htab⟩ : ∃ ts, V.base.tables.toList.mapM st.decPT = some ts ∧
      env.tables = ts.reverse := by
    have hd := hV.decode
    unfold EnvV.decode EnvT.decode at hd
    cases hcs : V.base.consts.toList.mapM st.decCI with
    | none => simp [hcs] at hd
    | some cs =>
      cases hts : V.base.tables.toList.mapM st.decPT with
      | none => simp [hcs, hts] at hd
      | some ts =>
        cases hos : V.ovl.mapM st.decCI with
        | none => simp [hcs, hts, hos] at hd
        | some os =>
          simp [hcs, hts, hos] at hd
          exact ⟨ts, rfl, by rw [← hd]⟩
  have hpq : ∀ (x : ProjTableH) (y : ProjTable), st.decPT x = some y →
      (x.structName == T) = (y.structName == N) := by
    intro x y hxy
    unfold Store.decPT at hxy
    cases h1 : st.decodeN x.structName with
    | none => simp [h1] at hxy
    | some n1 =>
      cases h2 : st.decNs x.levelParams with
      | none => simp [h1, h2] at hxy
      | some n2 =>
        cases h3 : st.decodeN x.ctor with
        | none => simp [h1, h2, h3] at hxy
        | some n3 =>
          cases h4 : x.bodies.toList.mapM st.decodeE with
          | none => simp [h1, h2, h3, h4] at hxy
          | some n4 =>
            simp [h1, h2, h3, h4] at hxy
            rw [← hxy, beq_decodeN hwf h1 hT]
  have hb := certs_find_bind hpq (certs_mapM_reverse hts)
  unfold EnvV.findTableV Env.findTable?
  rw [hiff, htab]
  by_cases hs : (env.find? N).isSome = true
  · simp only [hs, ite_true]
    cases hfnd : V.base.tables.toList.reverse.find? (·.structName == T) with
    | none => rw [hfnd] at hb; simpa using hb.symm
    | some t =>
      rw [hfnd] at hb
      obtain ⟨p, hp⟩ := certs_mapM_mem (certs_mapM_reverse hts) (List.mem_of_find?_eq_some hfnd)
      refine ⟨p, hp, ?_⟩
      rw [← hb]; simp [hp]
  · simp only [hs, Bool.false_eq_true, ite_false]

theorem certs_bind_findTableC {β : Type} {s₀ : RState} {T : H} {N : Name}
    {f : Option ProjTableH → RM β} {R' : β → Store → Prop} (hs : KOKL P env fe s₀)
    (hT : s₀.store.decodeN T = some N)
    (hf : ∀ o, (match o with
        | some t => ∃ p, s₀.store.decPT t = some p ∧ env.findTable? N = some p
        | none => env.findTable? N = none) → Step P env fe s₀ (f o) R') :
    Step P env fe s₀ (findTableC fe T >>= f) R' := by
  apply step_of_runs
  refine Runs.bind_read (fun v s₁ h1 => (findTableC_ok.mp h1).2) (fun o h1 => ?_)
  obtain ⟨rfl, -⟩ := findTableC_ok.mp h1
  exact runs_of_step (hf _ (certs_findTableV hs.wf hs.view hT))

theorem certs_bind_lsLen {β : Type} {s₀ : RState} {us : H} {US : List Level} {f : Nat → RM β}
    {R' : β → Store → Prop} (hus : s₀.store.decodeLs us = some US)
    (hf : Step P env fe s₀ (f US.length) R') :
    Step P env fe s₀ (lsLen us >>= f) R' := by
  apply step_of_runs
  refine Runs.bind_read (fun v s₁ h1 => (lsLen_ok.mp h1).2) (fun n h1 => ?_)
  have h2 := (lsLen_ok.mp h1).1
  rw [lsLen_spec hus] at h2
  cases h2
  exact runs_of_step hf

/-! ## The decodes of the constant records -/

theorem certs_decCI_ctorInfo {st : Store} {v : CValH} {nP nF : Nat} {T : H} {ci : ConstantInfo}
    (h : st.decCI (.ctorInfo v nP nF T) = some ci) :
    ∃ cv TN, ci = .ctorInfo cv nP nF TN ∧ st.decCV v = some cv ∧ st.decodeN T = some TN := by
  unfold Store.decCI at h
  cases h1 : st.decCV v with
  | none => simp [h1] at h
  | some cv =>
    cases h2 : st.decodeN T with
    | none => simp [h1, h2] at h
    | some TN => simp [h1, h2] at h; exact ⟨cv, TN, h.symm, rfl, rfl⟩

theorem certs_decCI_indInfo {st : Store} {v : CValH} {caps : IndCapsH} {ci : ConstantInfo}
    (h : st.decCI (.indInfo v caps) = some ci) :
    ∃ cv cp, ci = .indInfo cv cp ∧ st.decCV v = some cv ∧ st.decCaps caps = some cp := by
  unfold Store.decCI at h
  cases h1 : st.decCV v with
  | none => simp [h1] at h
  | some cv =>
    cases h2 : st.decCaps caps with
    | none => simp [h1, h2] at h
    | some cp => simp [h1, h2] at h; exact ⟨cv, cp, h.symm, rfl, rfl⟩

theorem certs_not_ctorInfo {st : Store} {o : Option CInfoH} {x : Option ConstantInfo}
    (ho : o.bind st.decCI = x) (hne : ∀ v nP nF T, o = some (.ctorInfo v nP nF T) → False) :
    ∀ cv nP nF TN, x = some (.ctorInfo cv nP nF TN) → False := by
  rintro cv nP nF TN rfl
  cases o with
  | none => simp at ho
  | some c =>
    simp only [Option.bind_some] at ho
    cases c with
    | ctorInfo v nP' nF' T => exact hne v nP' nF' T rfl
    | _ => simp [Store.decCI, Option.bind_eq_some_iff] at ho

theorem certs_not_indInfo {st : Store} {o : Option CInfoH} {x : Option ConstantInfo}
    (ho : o.bind st.decCI = x) (hne : ∀ v caps, o = some (.indInfo v caps) → False) :
    ∀ cv caps, x = some (.indInfo cv caps) → False := by
  rintro cv caps rfl
  cases o with
  | none => simp at ho
  | some c =>
    simp only [Option.bind_some] at ho
    cases c with
    | indInfo v caps' => exact hne v caps' rfl
    | _ => simp [Store.decCI, Option.bind_eq_some_iff] at ho

theorem certs_decCV_lps {st : Store} {v : CValH} {cv : ConstantVal} (h : st.decCV v = some cv) :
    st.decNs v.lps = some cv.levelParams := by
  unfold Store.decCV at h
  cases h1 : st.decodeN v.name with
  | none => simp [h1] at h
  | some n =>
    cases h2 : st.decNs v.lps with
    | none => simp [h1, h2] at h
    | some ls =>
      cases h3 : st.decodeE v.type with
      | none => simp [h1, h2, h3] at h
      | some t => simp [h1, h2, h3] at h; rw [← h]

theorem certs_decCaps_eta {st : Store} {c : IndCapsH} {cp : IndCaps} (h : st.decCaps c = some cp) :
    cp.eta = c.eta := by
  unfold Store.decCaps at h
  cases h1 : st.decNs c.all with
  | none => simp [h1] at h
  | some a =>
    cases h2 : st.decNs c.ctors with
    | none => simp [h1, h2] at h
    | some b => simp [h1, h2] at h; rw [← h]

theorem certs_decPT {st : Store} {t : ProjTableH} {p : ProjTable} (h : st.decPT t = some p) :
    st.decodeN t.ctor = some p.ctor ∧ p.numParams = t.numParams ∧ p.numFields = t.numFields := by
  unfold Store.decPT at h
  cases h1 : st.decodeN t.structName with
  | none => simp [h1] at h
  | some n1 =>
    cases h2 : st.decNs t.levelParams with
    | none => simp [h1, h2] at h
    | some n2 =>
      cases h3 : st.decodeN t.ctor with
      | none => simp [h1, h2, h3] at h
      | some n3 =>
        cases h4 : t.bodies.toList.mapM st.decodeE with
        | none => simp [h1, h2, h3, h4] at h
        | some n4 => simp [h1, h2, h3, h4] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

/-- Name-list handles are equal exactly when their decodes are. -/
theorem certs_decNs_inj {st : Store} (hwf : st.WF) :
    ∀ {l₁ l₂ : List H} {ns₁ ns₂ : List Name}, st.decNs l₁ = some ns₁ → st.decNs l₂ = some ns₂ →
      (l₁ = l₂ ↔ ns₁ = ns₂)
  | [], [], ns₁, ns₂, h₁, h₂ => by
    simp [Store.decNs] at h₁ h₂; subst h₁; subst h₂; simp
  | [], a :: l, ns₁, ns₂, h₁, h₂ => by
    simp only [Store.decNs] at h₁ h₂
    simp at h₁; subst h₁
    obtain ⟨b, bs, -, -, rfl⟩ := certs_mapM_cons h₂
    simp
  | a :: l, [], ns₁, ns₂, h₁, h₂ => by
    simp only [Store.decNs] at h₁ h₂
    simp at h₂; subst h₂
    obtain ⟨b, bs, -, -, rfl⟩ := certs_mapM_cons h₁
    simp
  | a :: l₁, b :: l₂, ns₁, ns₂, h₁, h₂ => by
    simp only [Store.decNs] at h₁ h₂
    obtain ⟨x, xs, hx, hxs, rfl⟩ := certs_mapM_cons h₁
    obtain ⟨y, ys, hy, hys, rfl⟩ := certs_mapM_cons h₂
    have ih := certs_decNs_inj hwf (l₁ := l₁) (l₂ := l₂) hxs hys
    constructor
    · intro h; cases h
      rw [hx] at hy; cases hy
      rw [ih.mp rfl]
    · intro h; cases h
      rw [decodeN_inj hwf hx hy, ih.mpr rfl]

/-! ## The projections of the structure (`M3c.projNodesH`, con-leche `etaProjs`) -/

theorem certs_mkProj {s₀ : RState} {sn e : H} {i : Nat} {N : Name} {E : Expr} (hs : KOKL P env fe s₀)
    (hn : s₀.store.decodeN sn = some N) (he : s₀.store.decodeE e = some E) :
    Step P env fe s₀ (mkProjH sn i e) (fun r st => st.decodeE r = some (.proj N i E)) := by
  refine step_iff_run.mpr fun r s' hr => ?_
  unfold mkProjH mkE at hr
  obtain ⟨st', hi, rfl⟩ := liftW_ok.mp hr
  obtain ⟨-, hx, hd⟩ := mkProj_spec hs.wf hn he hi
  exact ⟨certs_kokl_intern hs (by simp [Store.KidsOK, hn, he]) hi, hx, hd⟩

theorem certs_projNodes {T b : H} {TN : Name} {B : Expr} :
    ∀ (l : List Nat) {s₀ : RState}, KOKL P env fe s₀ → s₀.store.decodeN T = some TN →
      s₀.store.decodeE b = some B →
      Step P env fe s₀ (M3c.projNodesH T b l)
        (fun rs st => st.decodeList rs = some (l.map fun j => Expr.proj TN j B))
  | [], s₀, hs, _, _ => by
    simp only [M3c.projNodesH]
    exact certs_pure hs rfl
  | i :: rest, s₀, hs, hT, hb => by
    simp only [M3c.projNodesH]
    refine certs_bind (certs_mkProj hs hT hb) fun r s₁ hs₁ hx₁ hr => ?_
    refine certs_bind (certs_projNodes rest hs₁ (decodeN_ext hx₁ hT) (decodeE_ext hx₁ hb))
      fun rs s₂ hs₂ hx₂ hrs => ?_
    refine certs_pure hs₂ ?_
    unfold Store.decodeList at hrs ⊢
    exact certs_mapM_cons_some (decodeE_ext hx₂ hr) hrs

/-! ## Level lists -/

theorem certs_decodeLList_mapM {st : Store} :
    ∀ {l : List H} {us : List Level}, st.decodeLList l = some us → l.mapM st.decodeL = some us
  | [], us, h => by simp [Store.decodeLList] at h; subst h; rfl
  | u :: l, us, h => by
    simp only [Store.decodeLList] at h
    obtain ⟨x, y, hx, hy, rfl⟩ := opt2_eq_some.mp h
    exact certs_mapM_cons_some hx (certs_decodeLList_mapM hy)

theorem certs_levels_mapM {st : Store} {us : H} {l : List H} {US : List Level}
    (hv : st.viewLs? us = some l) (hd : st.decodeLs us = some US) : l.mapM st.decodeL = some US := by
  obtain ⟨hs, hv', -, hl⟩ := decodeLs_inv hd
  rw [hv] at hv'; cases hv'
  exact certs_decodeLList_mapM hl

/-- The comparison of two level lists in the step form. -/
theorem certs_isEquivLsH {s₀ : RState} {us vs : H} {US VS : List Level} (hs : KOKL P env fe s₀)
    (hus : s₀.store.decodeLs us = some US) (hvs : s₀.store.decodeLs vs = some VS) :
    Step P env fe s₀ (isEquivLsH us vs) (fun r _ => r = some (Level.isEquivList US VS)) := by
  refine step_iff_run.mpr fun r s' hr => ?_
  unfold isEquivLsH levelsH at hr
  obtain ⟨l₁, s₁, h1, h2⟩ := RM.bind_ok.mp hr
  obtain ⟨l₂, s₂, h3, h4⟩ := RM.bind_ok.mp h2
  have g1 : s₀.store.viewLs? us = some l₁ ∧ s₁ = s₀ := by
    revert h1; cases hv : s₀.store.viewLs? us <;> rm_simp [hv, eq_comm]
  obtain ⟨hv1, rfl⟩ := g1
  have g2 : s₁.store.viewLs? vs = some l₂ ∧ s₂ = s₁ := by
    revert h3; cases hv : s₁.store.viewLs? vs <;> rm_simp [hv, eq_comm]
  obtain ⟨hv2, rfl⟩ := g2
  obtain ⟨h5, h6, h7⟩ := isEquivListLH_specL hs (certs_levels_mapM hv1 hus)
    (certs_levels_mapM hv2 hvs) h4
  exact ⟨h5, h6.ext, h7⟩

section PureSeta

variable {r : CoreFns} {d : Nat}

def certs_setaBodyP (r : CoreFns) (env : Env) (depth : Nat) (a b wtb : Expr) (c : Name)
    (us : List Level) (cvc : ConstantVal) (T : Name) (us' : List Level) (cvT : ConstantVal)
    (caps : IndCaps) (tbl : ProjTable) : CheckM Bool := do
  if caps.eta = true ∧ tbl.ctor = c ∧
      wtb.getAppArgs.length = tbl.numParams ∧
      us'.length = cvT.levelParams.length ∧
      cvc.levelParams = cvT.levelParams then
    if Level.isEquivList us us' then
      if ← defEqList r env depth (a.getAppArgs.take tbl.numParams) wtb.getAppArgs then
        defEqList r env depth (a.getAppArgs.drop tbl.numParams) (etaProjs T b tbl.numFields)
      else pure false
    else pure false
  else pure false

theorem certs_seta_body {env : Env} {a b wtb : Expr} {c : Name} {us : List Level} {cvc : ConstantVal}
    {cnP cnF : Nat} {cT : Name} {T : Name} {us' : List Level} {cvT : ConstantVal} {caps : IndCaps}
    {tbl : ProjTable} (h1 : a.getAppFn = .const c us)
    (h2 : env.find? c = some (.ctorInfo cvc cnP cnF cT)) (h3 : a.getAppArgs.length = cnP + cnF)
    (h4 : wtb.getAppFn = .const T us') (h5 : env.find? T = some (.indInfo cvT caps))
    (h6 : env.findTable? T = some tbl) :
    structEtaCertWith r env d a b wtb = certs_setaBodyP r env d a b wtb c us cvc T us' cvT caps tbl := by
  rw [structEtaCertWith]; simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]; rfl

theorem certs_seta_notConst {env : Env} {a b wtb : Expr}
    (h1 : ∀ c us, a.getAppFn = .const c us → False) :
    structEtaCertWith r env d a b wtb = pure false := by
  rw [structEtaCertWith]; split
  · exact absurd ‹_› (h1 _ _)
  · rfl

theorem certs_seta_notCtor {env : Env} {a b wtb : Expr} {c : Name} {us : List Level}
    (h1 : a.getAppFn = .const c us)
    (h2 : ∀ cvc cnP cnF cT, env.find? c = some (.ctorInfo cvc cnP cnF cT) → False) :
    structEtaCertWith r env d a b wtb = pure false := by
  rw [structEtaCertWith]; simp only [h1]

theorem certs_seta_arity {env : Env} {a b wtb : Expr} {c : Name} {us : List Level}
    {cvc : ConstantVal} {cnP cnF : Nat} {cT : Name} (h1 : a.getAppFn = .const c us)
    (h2 : env.find? c = some (.ctorInfo cvc cnP cnF cT)) (h3 : ¬a.getAppArgs.length = cnP + cnF) :
    structEtaCertWith r env d a b wtb = pure false := by
  rw [structEtaCertWith]; simp only [h1, h2, h3, ↓reduceIte]

theorem certs_seta_notConstT {env : Env} {a b wtb : Expr} {c : Name} {us : List Level}
    {cvc : ConstantVal} {cnP cnF : Nat} {cT : Name} (h1 : a.getAppFn = .const c us)
    (h2 : env.find? c = some (.ctorInfo cvc cnP cnF cT)) (h3 : a.getAppArgs.length = cnP + cnF)
    (h4 : ∀ T us', wtb.getAppFn = .const T us' → False) :
    structEtaCertWith r env d a b wtb = pure false := by
  rw [structEtaCertWith]; simp only [h1, h2, h3, ↓reduceIte]

theorem certs_seta_notInd {env : Env} {a b wtb : Expr} {c : Name} {us : List Level}
    {cvc : ConstantVal} {cnP cnF : Nat} {cT : Name} {T : Name} {us' : List Level}
    (h1 : a.getAppFn = .const c us)
    (h2 : env.find? c = some (.ctorInfo cvc cnP cnF cT)) (h3 : a.getAppArgs.length = cnP + cnF)
    (h4 : wtb.getAppFn = .const T us')
    (h5 : ∀ cvT caps, env.find? T = some (.indInfo cvT caps) → False) :
    structEtaCertWith r env d a b wtb = pure false := by
  rw [structEtaCertWith]; simp only [h1, h2, h3, h4, ↓reduceIte]

theorem certs_seta_noTable {env : Env} {a b wtb : Expr} {c : Name} {us : List Level}
    {cvc : ConstantVal} {cnP cnF : Nat} {cT : Name} {T : Name} {us' : List Level} {cvT : ConstantVal}
    {caps : IndCaps} (h1 : a.getAppFn = .const c us)
    (h2 : env.find? c = some (.ctorInfo cvc cnP cnF cT)) (h3 : a.getAppArgs.length = cnP + cnF)
    (h4 : wtb.getAppFn = .const T us') (h5 : env.find? T = some (.indInfo cvT caps))
    (h6 : env.findTable? T = none) :
    structEtaCertWith r env d a b wtb = pure false := by
  rw [structEtaCertWith]; simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]

end PureSeta

theorem certs_decodeList_ext {st st' : Store} (hx : st.Ext st') :
    ∀ {l : List H} {As : List Expr}, st.decodeList l = some As → st'.decodeList l = some As
  | [], As, h => h
  | a :: l, As, h => by
    unfold Store.decodeList at h ⊢
    obtain ⟨b, bs, hb, hl, rfl⟩ := certs_mapM_cons h
    exact certs_mapM_cons_some (decodeE_ext hx hb) (certs_decodeList_ext hx hl)

/-! ## The ten certificates -/

theorem propIrrelH_spec (hk : KnotSpec P env fe eager k) {d : Nat} {a b : H} {A B : Expr}
    (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (propIrrelH k fe d a b) (fun x _ => propIrrel (R eager env) env d A B = .ok x) := by
  unfold propIrrelH
  refine certs_bind (proofPWLH_step hs ha) fun pa s₁ hs₁ hx₁ hqa => ?_
  refine certs_bind (proofPWLH_step hs₁ (decodeE_ext hx₁ hb)) fun pb s₂ hs₂ hx₂ hqb => ?_
  have hna : notPWO pa = notProofFast env.find? env.findTable? A := by rw [hqa, notPWO_proofPW]
  have hnb : notPWO pb = notProofFast env.find? env.findTable? B := by rw [hqb, notPWO_proofPW]
  have hpa : isPWO pa = isProofFast env.find? env.findTable? A := by rw [hqa, isPWO_proofPW]
  have hpb : isPWO pb = isProofFast env.find? env.findTable? B := by rw [hqb, isPWO_proofPW]
  split
  · rename_i hn
    exact certs_pure hs₂ (by simp only [propIrrel, ← hna, ← hnb, hn, ite_true]; rfl)
  · rename_i hn
    have ha₂ := decodeE_ext (hx₁.trans hx₂) ha
    have hb₂ := decodeE_ext hx₂ (decodeE_ext hx₁ hb)
    split
    · rename_i hp
      exact certs_pure hs₂ (by
        simp only [propIrrel, ← hna, ← hnb, hn, ← hpa, ← hpb, hp, Bool.false_eq_true, ite_true,
          ite_false]; rfl)
    · rename_i hp
      refine certs_bind (certs_inferIO hk hs₂ ha₂ hwa)
        fun ta s₅ hs₅ hx₅ ⟨TA, hta, hwta, hTA⟩ => ?_
      refine certs_bind (certs_inferIO hk hs₅ hta hwta) fun tta s₆ hs₆ hx₆ ⟨TTA, htta, hwtta, hTTA⟩ => ?_
      refine certs_bind (certs_whnf hk hs₆ htta hwtta)
        fun wtta s₇ hs₇ hx₇ ⟨WTTA, hwttad, hwwtta, hWTTA⟩ => ?_
      refine certs_bind_viewE fun v hv => ?_
      split
      · rename_i uT
        obtain ⟨UT, rfl, huT⟩ := certs_sort_view hs₇.wf hv hwttad
        refine certs_bind (certs_levelZero hs₇) fun z s₈ hs₈ hx₈ hz => ?_
        refine certs_bind (certs_isEquivLH hs₈ (decodeL_ext hx₈ huT) hz) fun o s₉ hs₉ hx₉ ho => ?_
        refine certs_bind (certs_liftFueled hs₉) fun okA s₁₀ hs₁₀ hx₁₀ hokA => ?_
        have hlA : Level.isEquiv UT .zero = okA := Option.some.inj (ho ▸ hokA)
        have hx₂₁₀ := hx₅.trans (hx₆.trans (hx₇.trans (hx₈.trans (hx₉.trans hx₁₀))))
        refine certs_bind (certs_inferIO hk hs₁₀ (decodeE_ext hx₂₁₀ hb₂) hwb)
          fun tb s₁₁ hs₁₁ hx₁₁ ⟨TB, htb, hwtb, hTB⟩ => ?_
        refine certs_bind (certs_inferIO hk hs₁₁ htb hwtb)
          fun ttb s₁₂ hs₁₂ hx₁₂ ⟨TTB, httb, hwttb, hTTB⟩ => ?_
        refine certs_bind (certs_whnf hk hs₁₂ httb hwttb)
          fun wttb s₁₃ hs₁₃ hx₁₃ ⟨WTTB, hwttbd, hwwttb, hWTTB⟩ => ?_
        refine certs_bind_viewE fun v' hv' => ?_
        split
        · rename_i vT
          obtain ⟨VT, rfl, hvT⟩ := certs_sort_view hs₁₃.wf hv' hwttbd
          refine certs_bind (certs_levelZero hs₁₃) fun z' s₁₄ hs₁₄ hx₁₄ hz' => ?_
          refine certs_bind (certs_isEquivLH hs₁₄ (decodeL_ext hx₁₄ hvT) hz')
            fun o' s₁₅ hs₁₅ hx₁₅ ho' => ?_
          refine certs_bind (certs_liftFueled hs₁₅) fun okB s₁₆ hs₁₆ hx₁₆ hokB => ?_
          have hlB : Level.isEquiv VT .zero = okB := Option.some.inj (ho' ▸ hokB)
          exact certs_pure hs₁₆ (by
            simp only [propIrrel, ← hna, ← hnb, hn, ← hpa, ← hpb, hp, Bool.false_eq_true,
              ite_false, hTA, hTTA, hWTTA, hTB, hTTB, hWTTB, certs_ok_bind, hlA, hlB]
            rfl)
        · rename_i hne
          have hns := certs_not_sort hv' hne hwttbd
          refine certs_pure hs₁₃ ?_
          simp only [propIrrel, ← hna, ← hnb, hn, ← hpa, ← hpb, hp, Bool.false_eq_true,
            ite_false, hTA, hTTA, hWTTA, hTB, hTTB, hWTTB, certs_ok_bind, hlA]
          first | rfl | (split <;> first | exact absurd rfl (hns _) | rfl)
      · rename_i hne
        have hns := certs_not_sort hv hne hwttad
        refine certs_pure hs₇ ?_
        simp only [propIrrel, ← hna, ← hnb, hn, ← hpa, ← hpb, hp, Bool.false_eq_true,
          ite_false, hTA, hTTA, hWTTA, certs_ok_bind]
        first | rfl | (split <;> first | exact absurd rfl (hns _) | rfl)

theorem structEtaCertWithH_spec (hk : KnotSpec P env fe eager k) {d : Nat} {a b w : H} {A B W : Expr}
    (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b = some B)
    (hw' : s₀.store.decodeE w = some W)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) (hww : Expr.WScoped d W) :
    Step P env fe s₀ (structEtaCertWithH eager k fe d a b w)
      (fun x _ => structEtaCertWith (R eager env) env d A B W = .ok x) := by
  unfold structEtaCertWithH
  refine certs_bind_headView hs ha fun hA v hv hdA => ?_
  split
  · rename_i c us
    obtain ⟨C, US, hAf, hc, hus⟩ := certs_const_view hs.wf hv hdA
    refine certs_bind_findC hs hc fun o ho hsome => ?_
    split
    · rename_i cvc cnP cnF cT
      obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hsome _ rfl)
      obtain ⟨CVC, CT, rfl, hcvc, hcT⟩ := certs_decCI_ctorInfo hci
      have hfC : env.find? C = some (.ctorInfo CVC cnP cnF CT) := by
        rw [← ho]; simp [hci]
      refine certs_bind_appArgs hs ha fun aargs haargs => ?_
      have hlenA : aargs.length = A.getAppArgs.length := certs_mapM_length haargs
      split
      · rename_i hlen
        have hlen' : A.getAppArgs.length = cnP + cnF := hlenA ▸ hlen
        refine certs_bind_headView hs hw' fun hW v' hv' hdW => ?_
        split
        · rename_i T us'
          obtain ⟨TN, US', hWf, hT, hus'⟩ := certs_const_view hs.wf hv' hdW
          refine certs_bind_findC hs hT fun o' ho' hsome' => ?_
          split
          · rename_i cvT caps
            obtain ⟨ci', hci'⟩ := Option.isSome_iff_exists.mp (hsome' _ rfl)
            obtain ⟨CVT, CAPS, rfl, hcvT, hcaps⟩ := certs_decCI_indInfo hci'
            have hfT : env.find? TN = some (.indInfo CVT CAPS) := by
              rw [← ho']; simp [hci']
            refine certs_bind_findTableC hs hT fun ot hot => ?_
            cases ot with
            | none =>
              simp only at hot
              exact certs_pure hs (by rw [certs_seta_noTable hAf hfC hlen' hWf hfT hot]; rfl)
            | some tbl =>
              obtain ⟨PT, hPT, hft⟩ := hot
              simp only
              have hbody := certs_seta_body (r := R eager env) (d := d) (b := B) hAf hfC hlen' hWf hfT hft
              obtain ⟨hctor, hnP, hnF⟩ := certs_decPT hPT
              refine certs_bind_appArgs hs hw' fun targs htargs => ?_
              refine certs_bind_lsLen hus' ?_
              have hcond : (caps.eta = true ∧ tbl.ctor = c ∧ targs.length = tbl.numParams ∧
                  US'.length = cvT.lps.length ∧ cvc.lps = cvT.lps) ↔
                  (CAPS.eta = true ∧ PT.ctor = C ∧ W.getAppArgs.length = PT.numParams ∧
                  US'.length = CVT.levelParams.length ∧ CVC.levelParams = CVT.levelParams) := by
                have e1 := certs_decCaps_eta hcaps
                have e2 : tbl.ctor = c ↔ PT.ctor = C :=
                  ⟨fun h => by subst h; rw [hctor] at hc; cases hc; rfl,
                   fun h => by subst h; exact decodeN_inj hs.wf hctor hc⟩
                have e3 : targs.length = W.getAppArgs.length := certs_mapM_length htargs
                have e4 : cvT.lps.length = CVT.levelParams.length :=
                  certs_mapM_length (certs_decCV_lps hcvT)
                have e5 := certs_decNs_inj hs.wf (certs_decCV_lps hcvc) (certs_decCV_lps hcvT)
                rw [e1, e2, e3, e4, e5, hnP]
              split
              · rename_i hc1
                have hc2 := hcond.mp hc1
                refine certs_bind (certs_isEquivLsH hs hus hus') fun ol s₁ hs₁ hx₁ hol => ?_
                refine certs_bind (certs_liftFueled hs₁) fun ok s₂ hs₂ hx₂ hok => ?_
                have hlv : Level.isEquivList US US' = ok := Option.some.inj (hol ▸ hok)
                have hx₀₂ := hx₁.trans hx₂
                cases ok
                · exact certs_pure hs₂ (by
                    rw [hbody]; simp only [certs_setaBodyP]; rw [ite_eq_left_of_eq_true _ _ (eq_true hc2)]
                    simp only [hlv]; rfl)
                · simp only [ite_true]
                  have hwA := Expr.WScoped.getAppArgs hwa
                  have hwW := Expr.WScoped.getAppArgs hww
                  refine certs_bind (defEqListH_spec hk hs₂
                    (certs_decodeList_ext hx₀₂ (certs_mapM_take tbl.numParams haargs))
                    (certs_decodeList_ext hx₀₂ htargs)
                    (fun x hx => hwA x (List.mem_of_mem_take hx)) hwW) fun q s₃ hs₃ hx₃ hq => ?_
                  cases q
                  · exact certs_pure hs₃ (by
                      rw [hbody]; simp only [certs_setaBodyP]; rw [ite_eq_left_of_eq_true _ _ (eq_true hc2)]
                      simp only [hlv, certs_ok_bind, hnP, hq,
                        Bool.false_eq_true, ite_false]; rfl)
                  · simp only [ite_true]
                    have hx₀₃ := hx₀₂.trans hx₃
                    refine certs_bind (certs_projNodes (List.range tbl.numFields) hs₃
                      (decodeN_ext hx₀₃ hT) (decodeE_ext hx₀₃ hb)) fun projs s₄ hs₄ hx₄ hprojs => ?_
                    refine certs_mono (defEqListH_spec hk hs₄
                      (certs_decodeList_ext (hx₀₃.trans hx₄) (certs_mapM_drop tbl.numParams haargs))
                      hprojs (fun x hx => hwA x (List.mem_of_mem_drop hx))
                      (fun x hx => by
                        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
                        rw [Expr.WScoped]; exact hwb)) ?_
                    intro x st _ hx
                    rw [hbody]; simp only [certs_setaBodyP]; rw [ite_eq_left_of_eq_true _ _ (eq_true hc2)]
                    simp only [hlv, certs_ok_bind, ite_true, hnP, hq, etaProjs, hnF]
                    exact hx
              · rename_i hc1
                have hc2 : ¬ _ := fun h => hc1 (hcond.mpr h)
                exact certs_pure hs (by
                  rw [hbody]; simp only [certs_setaBodyP]; rw [ite_eq_right_of_eq_false _ _ (eq_false hc2)]; rfl)
          · rename_i hne
            exact certs_pure hs (by
              rw [certs_seta_notInd hAf hfC hlen' hWf (fun cv cp h => certs_not_indInfo ho' hne cv cp h)]
              rfl)
        · rename_i hne
          exact certs_pure hs (by
            rw [certs_seta_notConstT hAf hfC hlen' (certs_not_const hv' hne hdW)]; rfl)
      · rename_i hlen
        exact certs_pure hs (by
          rw [certs_seta_arity hAf hfC (fun h => hlen (hlenA ▸ h))]; rfl)
    · rename_i hne
      exact certs_pure hs (by
        rw [certs_seta_notCtor hAf (fun cv nP nF T h => certs_not_ctorInfo ho hne cv nP nF T h)]; rfl)
  · rename_i hne
    exact certs_pure hs (by rw [certs_seta_notConst (certs_not_const hv hne hdA)]; rfl)

theorem structEtaFullH_spec (hk : KnotSpec P env fe eager k) {d : Nat} {a b : H} {A B : Expr}
    (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (structEtaFullH eager k fe d a b)
      (fun x _ => structEtaFull (R eager env) env d A B = .ok x) := by
  unfold structEtaFullH
  refine certs_bind (etaCtorShapeH_spec hs ha) fun sh s₁ hs₁ hx₁ hsh => ?_
  cases sh
  · exact certs_pure hs₁ (by simp only [structEtaFull, ← hsh]; rfl)
  · simp only [ite_true]
    refine certs_bind (certs_inferIO hk hs₁ (decodeE_ext hx₁ hb) hwb)
      fun tb s₂ hs₂ hx₂ ⟨TB, htb, hwtb, hTB⟩ => ?_
    refine certs_bind (certs_whnf hk hs₂ htb hwtb) fun wtb s₃ hs₃ hx₃ ⟨WTB, hwtbd, hwwtb, hWTB⟩ => ?_
    refine certs_mono (structEtaCertWithH_spec hk hs₃
      (decodeE_ext (hx₁.trans (hx₂.trans hx₃)) ha) (decodeE_ext (hx₂.trans hx₃) (decodeE_ext hx₁ hb))
      hwtbd hwa hwb hwwtb) ?_
    intro x st _ hx
    simp only [structEtaFull, ← hsh, ite_true, hTB, hWTB, certs_ok_bind]
    exact hx

theorem structEtaExpandH_spec (hk : KnotSpec P env fe eager k) (henv : EnvWF env) (n : Nat) {d : Nat} {a b t : H}
    {A B T : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hb : s₀.store.decodeE b = some B) (ht : s₀.store.decodeE t = some T)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) (hwt : Expr.WScoped d T) :
    Step P env fe s₀ (structEtaExpandH eager k fe n d a b t)
      (fun x _ => structEtaExpand (R eager env) env n d A B T = .ok x) := by
  induction n generalizing s₀ d a b t A B T with
  | zero =>
    simp only [structEtaExpandH]
    refine certs_mono (structEtaFullH_spec hk hs ha hb hwa hwb) ?_
    intro x st _ hx
    simp only [structEtaExpand]
    exact hx
  | succ n ih =>
    simp only [structEtaExpandH]
    refine certs_bind_viewE fun v hv => ?_
    split
    · rename_i dom body
      obtain ⟨DOM, BODY, rfl, hdom, hbody⟩ := certs_forallE_view hs.wf hv ht
      obtain ⟨hwdom, hwbody⟩ := certs_ws_forallE hwt
      refine step_open henv hs hdom hwdom fun fv s₁ hO => ?_
      have hs₁ := hO.ok
      have hfv := hO.var
      refine certs_bind (certs_inst1 hs₁ (hO.keep hs.wf hbody hwbody) hfv)
        fun body' s₂ hs₂ hx₂ hbody' => ?_
      refine certs_bind (certs_mkApp hs₂ (decodeE_ext hx₂ (hO.keep hs.wf ha hwa)) (decodeE_ext hx₂ hfv))
        fun a' s₃ hs₃ hx₃ ha' => ?_
      refine certs_bind (certs_mkApp hs₃ (decodeE_ext (hx₂.trans hx₃) (hO.keep hs.wf hb hwb))
        (decodeE_ext (hx₂.trans hx₃) hfv)) fun b' s₄ hs₄ hx₄ hb' => ?_
      have hwfv := certs_ws_fvar hwdom
      refine certs_mono (ih hs₄ (decodeE_ext hx₄ ha') hb' (decodeE_ext (hx₃.trans hx₄) hbody')
        (certs_ws_app (Expr.WScoped.mono (Nat.le_succ d) hwa) hwfv)
        (certs_ws_app (Expr.WScoped.mono (Nat.le_succ d) hwb) hwfv)
        (Expr.WScoped.instantiate1 hwdom 0 hwbody)) ?_
      intro x st _ hx
      simp only [structEtaExpand]
      exact hx
    · rename_i hne
      have hnf := certs_not_forallE hv hne ht
      refine certs_pure hs ?_
      cases T <;> first | exact absurd rfl (hnf _ _) | rfl

theorem structEtaCertH_spec (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} {a b : H} {A B : Expr}
    (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (structEtaCertH eager k fe d a b)
      (fun x _ => structEtaCert (R eager env) env d A B = .ok x) := by
  unfold structEtaCertH
  refine certs_bind (etaCtorShapeH_spec hs ha) fun sh s₁ hs₁ hx₁ hsh => ?_
  cases sh
  · simp only [Bool.false_eq_true, ite_false]
    refine certs_bind (etaCtorPartialH_spec hs₁ (decodeE_ext hx₁ ha)) fun op s₂ hs₂ hx₂ hop => ?_
    cases op with
    | none => exact certs_pure hs₂ (by simp only [structEtaCert, ← hsh, ← hop]; rfl)
    | some n =>
      simp only
      have hb₂ := decodeE_ext hx₂ (decodeE_ext hx₁ hb)
      refine certs_bind (ioNeutralH_spec hs₂ hb₂) fun nb s₃ hs₃ hx₃ hnb => ?_
      cases nb
      · exact certs_pure hs₃ (by simp only [structEtaCert, ← hsh, ← hop, ← hnb]; rfl)
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        have hx₁₃ := hx₁.trans (hx₂.trans hx₃)
        refine certs_bind (certs_inferIO hk hs₃ (decodeE_ext hx₁₃ ha) hwa)
          fun ta s₄ hs₄ hx₄ ⟨TA, hta, hwta, hTA⟩ => ?_
        refine certs_bind (certs_inferIO hk hs₄ (decodeE_ext hx₄ (decodeE_ext hx₃ hb₂)) hwb)
          fun tb s₅ hs₅ hx₅ ⟨TB, htb, hwtb, hTB⟩ => ?_
        refine certs_bind (certs_defeq hk hs₅ htb (decodeE_ext hx₅ hta) hwtb hwta)
          fun q s₆ hs₆ hx₆ hq => ?_
        cases q
        · exact certs_pure hs₆ (by
            simp only [structEtaCert, ← hsh, ← hop, ← hnb, hTA, hTB, hq, certs_ok_bind]; rfl)
        · simp only [ite_true]
          have hx₄₆ := hx₄.trans (hx₅.trans hx₆)
          refine certs_mono (structEtaExpandH_spec hk henv n hs₆ (decodeE_ext hx₄₆ (decodeE_ext hx₁₃ ha))
            (decodeE_ext (hx₅.trans hx₆) (decodeE_ext hx₄ (decodeE_ext hx₃ hb₂)))
            (decodeE_ext (hx₅.trans hx₆) hta) hwa hwb hwta) ?_
          intro x st _ hx
          simp only [structEtaCert, ← hsh, ← hop, ← hnb, hTA, hTB, hq, certs_ok_bind]
          exact hx
  · simp only [ite_true]
    refine certs_mono (structEtaFullH_spec hk hs₁ (decodeE_ext hx₁ ha) (decodeE_ext hx₁ hb) hwa hwb) ?_
    intro x st _ hx
    simp only [structEtaCert, ← hsh, ite_true]
    exact hx

theorem structUnitCertH_spec (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} {a b : H}
    {A B : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hb : s₀.store.decodeE b = some B) (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (structUnitCertH eager k fe d a b)
      (fun x _ => structUnitCert (R eager env) env d A B = .ok x) := by
  unfold structUnitCertH
  refine certs_bind (certs_inferIO hk hs ha hwa) fun ta s₁ hs₁ hx₁ ⟨TA, hta, hwta, hTA⟩ => ?_
  refine certs_bind (certs_whnf hk hs₁ hta hwta) fun wta s₂ hs₂ hx₂ ⟨WTA, hwtad, hwwta, hWTA⟩ => ?_
  refine certs_bind (isForallEH_spec hs₂ hwtad) fun fa s₃ hs₃ hx₃ hfa => ?_
  have hx₀₃ := hx₁.trans (hx₂.trans hx₃)
  refine certs_bind (ioNeutralH_spec hs₃ (decodeE_ext hx₀₃ ha)) fun na s₄ hs₄ hx₄ hna => ?_
  split
  · rename_i hg
    exact certs_pure hs₄ (by
      simp only [structUnitCert, hTA, hWTA, certs_ok_bind, ← hfa, ← hna, hg, ite_true]; rfl)
  · rename_i hg
    refine certs_bind (unitLikeLoopH_spec hk unitLikeFuel hs₄ (decodeE_ext (hx₃.trans hx₄) hwtad)
      hwwta) fun ul s₅ hs₅ hx₅ hul => ?_
    cases ul
    · exact certs_pure hs₅ (by
        simp only [structUnitCert, hTA, hWTA, certs_ok_bind, ← hfa, ← hna, hg, hul,
          Bool.false_eq_true, ite_false]; rfl)
    · simp only [ite_true]
      have hx₀₅ := hx₀₃.trans (hx₄.trans hx₅)
      refine certs_bind (certs_inferIO hk hs₅ (decodeE_ext hx₀₅ hb) hwb)
        fun tb s₆ hs₆ hx₆ ⟨TB, htb, hwtb, hTB⟩ => ?_
      refine certs_bind (certs_whnf hk hs₆ htb hwtb) fun wtb s₇ hs₇ hx₇ ⟨WTB, hwtbd, hwwtb, hWTB⟩ => ?_
      refine certs_bind (isForallEH_spec hs₇ hwtbd) fun fb s₈ hs₈ hx₈ hfb => ?_
      have hx₀₈ := hx₀₅.trans (hx₆.trans (hx₇.trans hx₈))
      refine certs_bind (ioNeutralH_spec hs₈ (decodeE_ext hx₀₈ hb)) fun nb s₉ hs₉ hx₉ hnb => ?_
      split
      · rename_i hg'
        exact certs_pure hs₉ (by
          simp only [structUnitCert, hTA, hWTA, certs_ok_bind, ← hfa, ← hna, hg, hul, hTB, hWTB,
            ← hfb, ← hnb, hg', Bool.false_eq_true, ite_false, ite_true]; rfl)
      · rename_i hg'
        have hx₃₉ := hx₃.trans (hx₄.trans (hx₅.trans (hx₆.trans (hx₇.trans (hx₈.trans hx₉)))))
        refine certs_mono (certs_defeq hk hs₉ (decodeE_ext hx₃₉ hwtad)
          (decodeE_ext (hx₈.trans hx₉) hwtbd) hwwta hwwtb) ?_
        intro x st _ hx
        simp only [structUnitCert, hTA, hWTA, certs_ok_bind, ← hfa, ← hna, hg, hul, hTB, hWTB,
          ← hfb, ← hnb, hg', Bool.false_eq_true, ite_false, ite_true]
        exact hx

theorem etaCertH_spec (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} {t y b : H} {T Y B : Expr}
    (hs : KOKL P env fe s₀) (ht : s₀.store.decodeE t = some T) (hy : s₀.store.decodeE y = some Y)
    (hb : s₀.store.decodeE b = some B)
    (hwt : Expr.WScoped d T) (hwy : Expr.WScoped d Y) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (etaCertH k d t y b)
      (fun x _ => etaCert .verified (R eager env) env d T Y B = .ok x) := by
  unfold etaCertH
  refine certs_bind (ioNeutralH_spec hs hb) fun nb s₁ hs₁ hx₁ hnb => ?_
  cases nb
  · exact certs_pure hs₁ (by simp only [etaCert, ← hnb]; rfl)
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    refine certs_bind (certs_inferIO hk hs₁ (decodeE_ext hx₁ hb) hwb)
      fun tb s₂ hs₂ hx₂ ⟨TB, htb, hwtb, hTB⟩ => ?_
    refine certs_bind (certs_whnf hk hs₂ htb hwtb) fun wtb s₃ hs₃ hx₃ ⟨WTB, hwtbd, hwwtb, hWTB⟩ => ?_
    refine certs_bind_viewE fun v hv => ?_
    split
    · rename_i ty₂ cod₂
      obtain ⟨TY2, COD2, rfl, hty2, hcod2⟩ := certs_forallE_view hs₃.wf hv hwtbd
      obtain ⟨hwty2, hwcod2⟩ := certs_ws_forallE hwwtb
      have hx₀₃ := hx₁.trans (hx₂.trans hx₃)
      refine certs_bind (certs_defeq hk hs₃ hty2 (decodeE_ext hx₀₃ ht) hwty2 hwt)
        fun q₁ s₄ hs₄ hx₄ hq₁ => ?_
      cases q₁
      · exact certs_pure hs₄ (by
          simp only [etaCert, ← hnb, hTB, hWTB, hq₁, certs_ok_bind, Bool.not_true,
            Bool.false_eq_true, ite_false]; rfl)
      · simp only [ite_true]
        have hx₀₄ := hx₀₃.trans hx₄
        refine step_open henv hs₄ (decodeE_ext hx₀₄ ht) hwt fun fv s₅ hO => ?_
        have hs₅ := hO.ok
        have hfv := hO.var
        refine certs_bind (certs_inst1 hs₅ (hO.keep hs₄.wf (decodeE_ext hx₀₄ hy) hwy) hfv)
          fun b₁ s₆ hs₆ hx₆ hb₁ => ?_
        refine certs_bind (certs_mkApp hs₆ (decodeE_ext hx₆ (hO.keep hs₄.wf (decodeE_ext hx₀₄ hb) hwb))
          (decodeE_ext hx₆ hfv)) fun ba s₇ hs₇ hx₇ hba => ?_
        have hwfv := certs_ws_fvar (d := d) hwt
        have hwb₁ : Expr.WScoped (d + 1) (Y.instantiate1 (.fvar d T)) :=
          Expr.WScoped.instantiate1 hwt 0 hwy
        have hwba := certs_ws_app (Expr.WScoped.mono (Nat.le_succ d) hwb) hwfv
        refine certs_bind (certs_defeq hk hs₇ (decodeE_ext hx₇ hb₁) hba hwb₁ hwba)
          fun q₂ s₈ hs₈ hx₈ hq₂ => ?_
        cases q₂
        · exact certs_pure hs₈ (by
            simp only [etaCert, ← hnb, hTB, hWTB, hq₁, hq₂, certs_ok_bind, Bool.not_true,
              Bool.false_eq_true, ite_false, ite_true]; rfl)
        · simp only [ite_true]
          refine certs_bind (certs_infer hk hs₈ (decodeE_ext (hx₇.trans hx₈) hb₁) hwb₁)
            fun t₁ s₉ hs₉ hx₉ ⟨T1, ht1, hwt1, hT1⟩ => ?_
          have hx₅₉ := hx₆.trans (hx₇.trans (hx₈.trans hx₉))
          refine certs_bind (certs_inst1 hs₉ (decodeE_ext hx₅₉ (hO.keep hs₄.wf (decodeE_ext hx₄ hcod2) hwcod2))
            (decodeE_ext (hx₆.trans (hx₇.trans (hx₈.trans hx₉))) hfv)) fun t₂ s₁₀ hs₁₀ hx₁₀ ht2 => ?_
          have hwt2 : Expr.WScoped (d + 1) (COD2.instantiate1 (.fvar d T)) :=
            Expr.WScoped.instantiate1 hwt 0 hwcod2
          refine certs_bind (certs_defeq hk hs₁₀ (decodeE_ext hx₁₀ ht1) ht2 hwt1 hwt2)
            fun q₃ s₁₁ hs₁₁ hx₁₁ hq₃ => ?_
          cases q₃ <;> exact certs_pure hs₁₁ (by
            simp only [etaCert, ← hnb, hTB, hWTB, hq₁, hq₂, hT1, hq₃, certs_ok_bind, Bool.not_true,
              Bool.false_eq_true, ite_false, ite_true, CheckMode.verifiedChecks]; rfl)
    · rename_i hne
      have hnf := certs_not_forallE hv hne hwtbd
      refine certs_pure hs₃ ?_
      simp only [etaCert, ← hnb, hTB, hWTB, certs_ok_bind, Bool.not_true, Bool.false_eq_true,
        ite_false]
      first | rfl | (split <;> first | exact absurd rfl (hnf _ _) | rfl)

theorem recEtaTeleH_spec (hk : KnotSpec P env fe eager k) (henv : EnvWF env) (n : Nat) {d : Nat}
    {g t : H} {G T : Expr} (hs : KOKL P env fe s₀) (hg : s₀.store.decodeE g = some G)
    (ht : s₀.store.decodeE t = some T) (hwg : Expr.WScoped d G) (hwt : Expr.WScoped d T) :
    Step P env fe s₀ (recEtaTeleH eager k fe n d g t) (fun o st =>
      ∃ o', recEtaTele .verified (R eager env) env n d G T = .ok o' ∧ OptSim d st o o') := by
  induction n generalizing s₀ d g t G T with
  | zero =>
    simp only [recEtaTeleH]
    refine certs_bind (iotaRecAtH_spec hk hs hg hwg) fun oe s₁ hs₁ hx₁ ⟨oe', hoe', hsim⟩ => ?_
    cases oe with
    | none =>
      simp only [OptSim] at hsim
      subst hsim
      exact certs_pure hs₁ ⟨none, by simp only [recEtaTele, hoe', certs_ok_bind]; rfl, rfl⟩
    | some e =>
      obtain ⟨E, he, rfl, hwe⟩ := hsim
      simp only
      refine certs_bind (certs_infer hk hs₁ he hwe) fun te s₂ hs₂ hx₂ ⟨TE, hte, hwte, hTE⟩ => ?_
      refine certs_bind (certs_defeq hk hs₂ hte (decodeE_ext (hx₁.trans hx₂) ht) hwte hwt)
        fun q s₃ hs₃ hx₃ hq => ?_
      cases q
      · exact certs_pure hs₃ ⟨none, by
          simp only [recEtaTele, hoe', hTE, hq, certs_ok_bind, CheckMode.verifiedChecks,
            Bool.false_eq_true, ite_true, ite_false]; rfl, rfl⟩
      · exact certs_pure hs₃ ⟨some E, by
          simp only [recEtaTele, hoe', hTE, hq, certs_ok_bind, CheckMode.verifiedChecks,
            ite_true]; rfl, E, decodeE_ext (hx₂.trans hx₃) he, rfl, hwe⟩
  | succ n ih =>
    simp only [recEtaTeleH]
    refine certs_bind (certs_whnf hk hs ht hwt) fun w s₁ hs₁ hx₁ ⟨W, hw, hww, hW⟩ => ?_
    refine certs_bind_viewE fun v hv => ?_
    split
    · rename_i dom body
      obtain ⟨DOM, BODY, rfl, hdom, hbody⟩ := certs_forallE_view hs₁.wf hv hw
      obtain ⟨hwdom, hwbody⟩ := certs_ws_forallE hww
      refine step_openQ henv hs₁ hdom hwdom (Q' := fun o st =>
        ∃ o', recEtaTele .verified (R eager env) env (n + 1) d G T = .ok o' ∧ OptSim d st o o') (fun fv s₂ hO => ?inside) (fun st o hq hkeep => ?outside)
      case outside =>
        obtain ⟨o', h1, h2⟩ := hq
        refine ⟨o', h1, ?_⟩
        cases o with
        | none => exact h2
        | some r => obtain ⟨E, h3, h4, h5⟩ := h2; exact ⟨E, hkeep r E h3 h5, h4, h5⟩
      have hs₂ := hO.ok
      have hfv := hO.var
      refine certs_bind (certs_inst1 hs₂ (hO.keep hs₁.wf hbody hwbody) hfv)
        fun body' s₃ hs₃ hx₃ hbody' => ?_
      refine certs_bind (certs_mkApp hs₃ (decodeE_ext hx₃ (hO.keep hs₁.wf (decodeE_ext hx₁ hg) hwg))
        (decodeE_ext hx₃ hfv)) fun f' s₄ hs₄ hx₄ hf' => ?_
      have hwfv := certs_ws_fvar hwdom
      refine certs_bind (ih hs₄ hf' (decodeE_ext hx₄ hbody')
        (certs_ws_app (Expr.WScoped.mono (Nat.le_succ d) hwg) hwfv)
        (Expr.WScoped.instantiate1 hwdom 0 hwbody)) fun oe s₅ hs₅ hx₅ ⟨oe', hoe', hsim⟩ => ?_
      cases oe with
      | none =>
        simp only [OptSim] at hsim
        subst hsim
        exact certs_pure hs₅ ⟨none, by simp only [recEtaTele, hW, hoe', certs_ok_bind]; rfl, rfl⟩
      | some e =>
        obtain ⟨E, he, rfl, hwe⟩ := hsim
        simp only
        refine certs_bind (certs_close1 hs₅ (hO.nest.ext (hx₃.trans (hx₄.trans hx₅))) he) fun ea s₆ hs₆ hx₆ hea => ?_
        have hx₂₆ := hx₃.trans (hx₄.trans (hx₅.trans hx₆))
        refine certs_bind (certs_mkLam hs₆ (decodeE_ext hx₂₆ (hO.keep hs₁.wf hdom hwdom)) hea) fun r s₇ hs₇ hx₇ hr => ?_
        exact certs_pure hs₇ ⟨some (.lam DOM (E.abstract1 d)), by
          simp only [recEtaTele, hW, hoe', certs_ok_bind]; rfl, _, hr, rfl,
          certs_ws_lam hwdom (ConLeche.WScoped.abstract1 0 hwe)⟩
    · rename_i hne
      have hnf := certs_not_forallE hv hne hw
      refine certs_pure hs₁ ⟨none, ?_, rfl⟩
      simp only [recEtaTele, hW, certs_ok_bind]
      first | rfl | (split <;> first | exact absurd rfl (hnf _ _) | rfl)

theorem recEtaCertH_spec (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} {a b : H}
    {A B : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hb : s₀.store.decodeE b = some B) (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (recEtaCertH eager k fe d a b)
      (fun x _ => recEtaCert .verified (R eager env) env d A B = .ok x) := by
  unfold recEtaCertH
  refine certs_bind (ioNeutralH_spec hs ha) fun na s₁ hs₁ hx₁ hna => ?_
  cases na
  · exact certs_pure hs₁ (by simp only [recEtaCert, ← hna]; rfl)
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    refine certs_bind (recEtaPartialH_spec hs₁ (decodeE_ext hx₁ hb)) fun op s₂ hs₂ hx₂ hop => ?_
    cases op with
    | none => exact certs_pure hs₂ (by simp only [recEtaCert, ← hna, ← hop]; rfl)
    | some n =>
      simp only
      have hb₂ := decodeE_ext hx₂ (decodeE_ext hx₁ hb)
      refine certs_bind (certs_inferIO hk hs₂ hb₂ hwb) fun tb s₃ hs₃ hx₃ ⟨TB, htb, hwtb, hTB⟩ => ?_
      refine certs_bind (recEtaTeleH_spec hk henv n hs₃ (decodeE_ext hx₃ hb₂) htb hwb hwtb)
        fun ol s₄ hs₄ hx₄ ⟨ol', hol', hsim⟩ => ?_
      cases ol with
      | none =>
        simp only [OptSim] at hsim
        exact certs_pure hs₄ (by
          simp only [recEtaCert, ← hna, ← hop, hTB, hol', hsim, certs_ok_bind]; rfl)
      | some lam =>
        obtain ⟨L, hl, rfl, hwl⟩ := hsim
        simp only
        have hx₁₄ := hx₁.trans (hx₂.trans (hx₃.trans hx₄))
        refine certs_mono (certs_defeq hk hs₄ (decodeE_ext hx₁₄ ha) hl hwa hwl) ?_
        intro x st _ hx
        simp only [recEtaCert, ← hna, ← hop, hTB, hol', certs_ok_bind, Bool.not_true,
          Bool.false_eq_true, ite_false]
        exact hx

/-! ## Two full constructors of plain families -/

/-- **A record of the table found by its name's link** decodes to the constant that the environment has under the name. -/
theorem certs_baseFind {s₀ : RState} {n : H} {N : Name} {c : CInfoH} (hs : KOKL P env fe s₀) (hN : s₀.store.decodeN n = some N)
    (hc : fe.base.findH s₀.store n = some c) : ∃ ci, s₀.store.decCI c = some ci ∧ env.find? N = some ci := by
  have h := hs.base.find n N hN
  rw [hc] at h
  have hd := hs.base.decode
  simp only [EnvT.decode, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at hd
  obtain ⟨cs, hcs, -⟩ := hd
  have hm : c ∈ fe.base.consts.toList := by
    unfold EnvT.findH at hc
    split at hc
    · exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hc)
    · exact nomatch hc
  have hi : ∀ {l : List CInfoH} {ds : List ConstantInfo}, l.mapM s₀.store.decCI = some ds → c ∈ l → ∃ ci, s₀.store.decCI c = some ci := by
    intro l
    induction l with
    | nil => intro _ _ h; exact nomatch h
    | cons x xs ih =>
      intro ds h hx
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff] at h
      obtain ⟨y, hy, zs, hz, -⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨y, hy⟩
      · exact ih hz hx
  obtain ⟨ci, hci⟩ := hi hcs hm
  exact ⟨ci, hci, hs.tabC.keep N ci (by rw [← h]; exact hci)⟩

theorem certs_lps_length {st : Store} {v : CValH} {cv : ConstantVal} (h : st.decCV v = some cv) : v.lps.length = cv.levelParams.length := by
  simp only [Store.decCV, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, -, ks, hks, _, -, rfl⟩ := h
  exact certs_mapM_length hks

/-- The state is read. -/
theorem certs_bind_get {β : Type} {s₀ : RState} {f : RState → RM β} {Q : Store → β → Prop} (h : Runs P env fe s₀ (f s₀) Q) :
    Runs P env fe s₀ (get >>= f) Q :=
  Runs.bind_read (c := (get : RM RState)) (fun a s₁ h => by cases h; rfl) fun st hst => by
    obtain rfl : st = s₀ := by cases hst; rfl
    exact h

/-- **The machine's question of one side**: its yes says `PlainCtor` of the decoded term; the state stays. -/
theorem plainCtorH_spec {s₀ : RState} {e : H} {E : Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) :
    Runs P env fe s₀ (plainCtorH fe e) (fun _ x => x = true → PlainCtor env E) := by
  unfold plainCtorH
  refine rd_bind_headView he fun f X hf hX => ?_
  have sG := rd_shape hX hf
  cases X with
  | const c us =>
    obtain ⟨C, US, hC, hUS, hG⟩ := sG
    refine certs_bind_get ?_
    cases hb : fe.base.findH s₀.store c with
    | none => exact Runs.pure' hs (fun h => nomatch h)
    | some r =>
      obtain ⟨ci, hci, hfind⟩ := certs_baseFind hs hC hb
      have hd := rd_decCI hci
      cases r with
      | ctorInfo v nP nF T =>
        obtain ⟨cv, TN, hcv, hT, rfl⟩ := hd
        refine rd_bind_numArgs he ?_
        refine runs_of_step (certs_bind_lsLen hUS (step_of_runs ?_))
        split
        · next hc =>
          refine certs_bind_get ?_
          cases hb' : fe.base.findH s₀.store T with
          | none => exact Runs.pure' hs (fun h => nomatch h)
          | some r' =>
            obtain ⟨cj, hcj, hfind'⟩ := certs_baseFind hs hT hb'
            have hd' := rd_decCI hcj
            cases r' with
            | indInfo v' caps =>
              obtain ⟨cv', cs, -, hcs, rfl⟩ := hd'
              obtain ⟨he1, he2⟩ := rd_decCaps hcs
              refine Runs.pure' hs (fun h => ?_)
              rw [← he1, ← he2] at h
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
              exact ⟨C, US, cv, nP, nF, TN, cv', cs, hG, hfind, hc.1, hc.2.trans (certs_lps_length hcv), hfind', h.1, h.2⟩
            | _ => exact Runs.pure' hs (fun h => nomatch h)
        · exact Runs.pure' hs (fun h => nomatch h)
      | _ => exact Runs.pure' hs (fun h => nomatch h)
  | _ => exact Runs.pure' hs (fun h => nomatch h)

/-- The machine's question of the two sides. -/
theorem plainPairH_spec {s₀ : RState} {a b : H} {A B : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hb : s₀.store.decodeE b = some B) :
    Step P env fe s₀ (plainPairH fe a b) (fun x _ => x = true → PlainCtor env A ∧ PlainCtor env B) := by
  unfold plainPairH
  refine certs_bind (step_of_runs (plainCtorH_spec hs ha)) fun x s₁ hs₁ hx₁ h1 => ?_
  cases x with
  | false => exact certs_pure hs₁ (fun h => nomatch h)
  | true =>
    simp only [ite_true]
    exact certs_mono (step_of_runs (plainCtorH_spec hs₁ (decodeE_ext hx₁ hb))) (fun r st _ h hr => ⟨h1 rfl, h hr⟩)

theorem stuckIrrelH_spec (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} {a b : H}
    {A B : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hb : s₀.store.decodeE b = some B) (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (stuckIrrelH eager k fe d a b)
      (fun x _ => stuckIrrel .verified (R eager env) env d A B = .ok x) := by
  unfold stuckIrrelH
  refine certs_bind (plainPairH_spec hs ha hb) fun x₀ s₁₀ hs₁₀ hx₁₀ hq₀ => ?_
  cases x₀
  case true => exact certs_pure hs₁₀ (stuckIrrel_plain henv hs.tabC.tele (hq₀ rfl).1 (hq₀ rfl).2 eager d)
  simp only [Bool.false_eq_true, ite_false]
  replace ha := decodeE_ext hx₁₀ ha
  replace hb := decodeE_ext hx₁₀ hb
  refine certs_bind (recEtaCertH_spec hk henv hs₁₀ ha hb hwa hwb) fun x₁ s₁ hs₁ hx₁ hq₁ => ?_
  cases x₁
  · simp only [Bool.false_eq_true, ite_false]
    have ha₁ := decodeE_ext hx₁ ha; have hb₁ := decodeE_ext hx₁ hb
    refine certs_bind (recEtaCertH_spec hk henv hs₁ hb₁ ha₁ hwb hwa) fun x₂ s₂ hs₂ hx₂ hq₂ => ?_
    cases x₂
    · simp only [Bool.false_eq_true, ite_false]
      have ha₂ := decodeE_ext hx₂ ha₁; have hb₂ := decodeE_ext hx₂ hb₁
      refine certs_bind (structEtaCertH_spec hk henv hs₂ ha₂ hb₂ hwa hwb) fun x₃ s₃ hs₃ hx₃ hq₃ => ?_
      cases x₃
      · simp only [Bool.false_eq_true, ite_false]
        have ha₃ := decodeE_ext hx₃ ha₂; have hb₃ := decodeE_ext hx₃ hb₂
        refine certs_bind (structEtaCertH_spec hk henv hs₃ hb₃ ha₃ hwb hwa) fun x₄ s₄ hs₄ hx₄ hq₄ => ?_
        cases x₄
        · simp only [Bool.false_eq_true, ite_false]
          have ha₄ := decodeE_ext hx₄ ha₃; have hb₄ := decodeE_ext hx₄ hb₃
          refine certs_bind (structUnitCertH_spec hk henv hs₄ ha₄ hb₄ hwa hwb)
            fun x₅ s₅ hs₅ hx₅ hq₅ => ?_
          cases x₅
          · simp only [Bool.false_eq_true, ite_false]
            refine certs_mono (proofIrrelH_spec hk hs₅ (decodeE_ext hx₅ ha₄) (decodeE_ext hx₅ hb₄)
              hwa hwb) ?_
            intro x st _ hx
            simp only [stuckIrrel, hq₁, hq₂, hq₃, hq₄, hq₅, certs_ok_bind, Bool.false_eq_true,
              ite_false]
            exact hx
          · exact certs_pure hs₅ (by
              simp only [stuckIrrel, hq₁, hq₂, hq₃, hq₄, hq₅, certs_ok_bind, Bool.false_eq_true,
                ite_false, ite_true]; rfl)
        · exact certs_pure hs₄ (by
            simp only [stuckIrrel, hq₁, hq₂, hq₃, hq₄, certs_ok_bind, Bool.false_eq_true,
              ite_false, ite_true]; rfl)
      · exact certs_pure hs₃ (by
          simp only [stuckIrrel, hq₁, hq₂, hq₃, certs_ok_bind, Bool.false_eq_true, ite_false,
            ite_true]; rfl)
    · exact certs_pure hs₂ (by
        simp only [stuckIrrel, hq₁, hq₂, certs_ok_bind, Bool.false_eq_true, ite_false, ite_true]; rfl)
  · exact certs_pure hs₁ (by simp only [stuckIrrel, hq₁, certs_ok_bind, ite_true]; rfl)

end ConLecheX86.Link.M3c
