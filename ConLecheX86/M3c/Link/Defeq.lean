module

public import ConLecheX86.M3c.Link.Lazy
public import ConLecheX86.M3c.Link.Certs
public import ConLecheX86.M3k.Levels
public import ConLecheX86.M3k.LevelsKeep
public import ConLecheX86.M3a.RedLink

@[expose] public section

namespace ConLecheX86.Link.M3c

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH} {s₀ : RState}

/-! ## Run equations of the reads -/

theorem df_readS_ok {α : Type} {f : Store → Option α} {s s' : RState} {r : α} :
    Red.readS f s = .ok (r, s') ↔ f s.store = some r ∧ s' = s := by
  unfold Red.readS
  cases hv : f s.store <;> rm_simp [hv, eq_comm]

theorem df_viewS_ok {h : H} {s s' : RState} {x : String} :
    viewS h s = .ok (x, s') ↔ s.store.viewS? h = some x ∧ s' = s := by
  unfold viewS
  cases hv : s.store.viewS? h <;> rm_simp [hv, eq_comm]

theorem df_levelsH_ok {h : H} {s s' : RState} {x : List H} :
    levelsH h s = .ok (x, s') ↔ s.store.viewLs? h = some x ∧ s' = s := by
  unfold levelsH
  cases hv : s.store.viewLs? h <;> rm_simp [hv, eq_comm]

theorem df_liftFueledH_ok {α : Type} {o : Option α} {s s' : RState} {x : α} :
    liftFueledH o s = .ok (x, s') ↔ o = some x ∧ s' = s := by
  cases o with
  | none => exact ⟨fun h => absurd h RM.throw_ok, fun ⟨h, _⟩ => by cases h⟩
  | some a =>
    simp only [liftFueledH, RM.pure_ok, Option.some.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩

theorem df_levelsNilQH_run {us : H} {s : RState} :
    levelsNilQH us s = .ok (s.store.viewLs? us == some [], s) := rfl

theorem df_strLitV_run {s : RState} : strLitV fe s = .ok (strLitH s.store fe fe.wk, s) := rfl

theorem df_bind_view {β : Type} {h : H} {v : NodeE} {f : NodeE → RM β} {s s' : RState} {r : β}
    (hv : s.store.viewE? h = some v) (hrun : (viewE h >>= f) s = .ok (r, s')) :
    f v s = .ok (r, s') := by
  obtain ⟨v', s₁, h1, h2⟩ := RM.bind_ok.mp hrun
  obtain ⟨h1, rfl⟩ := viewE_ok.mp h1
  rw [hv] at h1; cases h1; exact h2

theorem df_R_defeq : (R eager env).defeq = isDefEqCore .verified eager env := rfl
theorem df_R_whnf : (R eager env).whnf = whnf .verified eager env := rfl
theorem df_R_whnfCore (c : Bool) :
    (R eager env).whnfCore c = fun d e => whnfCore .verified eager env d e c := rfl

theorem df_if_pos {α : Sort _} {c : Prop} [Decidable c] {x y : α} (h : c) :
    (if c then x else y) = x := by simp [h]

theorem df_if_neg {α : Sort _} {c : Prop} [Decidable c] {x y : α} (h : ¬ c) :
    (if c then x else y) = y := by simp [h]

/-! ## Decodes -/

/-- The shape of a decoded term at its view. -/
def DfShape (st : Store) : NodeE → Expr → Prop
  | .bvar i, E => E = .bvar i
  | .fvar _ ty, E => ∃ T n, st.decodeE ty = some T ∧ E = .fvar n T
  | .sort u, E => ∃ U, st.decodeL u = some U ∧ E = .sort U
  | .const n us, E => ∃ N US, st.decodeN n = some N ∧ st.decodeLs us = some US ∧ E = .const N US
  | .app f x, E => ∃ F X, st.decodeE f = some F ∧ st.decodeE x = some X ∧ E = .app F X
  | .lam t y, E => ∃ T Y, st.decodeE t = some T ∧ st.decodeE y = some Y ∧ E = .lam T Y
  | .forallE t y, E => ∃ T Y, st.decodeE t = some T ∧ st.decodeE y = some Y ∧ E = .forallE T Y
  | .letE t v y, E => ∃ T V Y, st.decodeE t = some T ∧ st.decodeE v = some V ∧
      st.decodeE y = some Y ∧ E = .letE T V Y
  | .natLit n, E => E = .lit (.natVal n)
  | .strLit _, E => ∃ l, (∀ n, l ≠ Literal.natVal n) ∧ E = .lit l
  | .proj sn i x, E => ∃ N X, st.decodeN sn = some N ∧ st.decodeE x = some X ∧ E = .proj N i X

theorem df_shape {st : Store} (hwf : st.WF) {h : H} {v : NodeE} {E : Expr}
    (hv : st.viewE? h = some v) (hd : st.decodeE h = some E) : DfShape st v E := by
  cases v
  case strLit w =>
    obtain ⟨l, hl, hn⟩ := decodeE_strLit_lit hwf hv
    rw [hd] at hl
    exact ⟨l, hn, Option.some.inj hl⟩
  all_goals
    rw [decodeE_of_view hwf hv] at hd
    simp only [DfShape]
    simp only [opt2, opt3] at hd
  all_goals first
    | (cases hd; rfl)
    | (obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hd; exact ⟨x, hx, rfl⟩)
    | (obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hd; exact ⟨x, _, hx, rfl⟩)
    | (split at hd
       · rename_i _ _ hx hy; cases hd; exact ⟨_, _, hx, hy, rfl⟩
       · cases hd)
    | (split at hd
       · rename_i _ _ _ hx hy hz; cases hd; exact ⟨_, _, _, hx, hy, hz, rfl⟩
       · cases hd)

theorem df_ws_app {d : Nat} {F X : Expr} (h : Expr.WScoped d (.app F X)) :
    Expr.WScoped d F ∧ Expr.WScoped d X := by
  simpa only [Expr.WScoped] using h

theorem df_ws_lam {d : Nat} {T Y : Expr} (h : Expr.WScoped d (.lam T Y)) :
    Expr.WScoped d T ∧ Expr.WScoped d Y := by
  simpa only [Expr.WScoped] using h

/-! ## Spines -/

theorem df_appFnS {st : Store} (hwf : st.WF) : ∀ (h : H) {E : Expr} {f : H},
    st.decodeE h = some E → Red.appFnS st h = some f → st.decodeE f = some E.getAppFn := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro E f hd hf
  rw [Red.appFnS] at hf
  cases hv : st.viewE? h with
  | none => simp [hv] at hf
  | some v =>
    have hs := df_shape hwf hv hd
    rw [hv] at hf
    cases v <;> simp only [DfShape] at hs
    case app g x =>
      obtain ⟨F, X, hF, hX, rfl⟩ := hs
      simp only at hf
      split at hf
      · exact ih g ‹_› (E := F) hF hf
      · cases hf
    all_goals
      simp only [Option.some.injEq] at hf
      subst hf
      rcases hs with ⟨_, _, _, _, _, _, _, _⟩ <;> simpa [Expr.getAppFn] using hd

theorem df_appArgsAccS {st : Store} (hwf : st.WF) : ∀ (h : H) {E : Expr} {acc as : List H}
    {ACC : List Expr}, st.decodeE h = some E → st.decodeList acc = some ACC →
    Red.appArgsAccS st h acc = some as → st.decodeList as = some (E.getAppArgs ++ ACC) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro E acc as ACC hd hacc hf
  rw [Red.appArgsAccS] at hf
  cases hv : st.viewE? h with
  | none => simp [hv] at hf
  | some v =>
    have hs := df_shape hwf hv hd
    rw [hv] at hf
    cases v <;> simp only [DfShape] at hs
    case app g x =>
      obtain ⟨F, X, hF, hX, rfl⟩ := hs
      simp only at hf
      split at hf
      · have hacc' : st.decodeList (x :: acc) = some (X :: ACC) := by
          simp only [Store.decodeList, List.mapM_cons, hX] at hacc ⊢; simp [hacc]
        have := ih g ‹_› hF hacc' hf
        simpa [Expr.getAppArgs] using this
      · cases hf
    all_goals
      simp only [Option.some.injEq] at hf
      subst hf
      rcases hs with ⟨_, _, _, _, _, _, _, _⟩ <;> simpa [Expr.getAppArgs] using hacc

theorem df_decodeList_ext {st st' : Store} (hx : st.Ext st') : ∀ {hs : List H} {es : List Expr},
    st.decodeList hs = some es → st'.decodeList hs = some es
  | [], es, h => by simpa [Store.decodeList] using h
  | x :: xs, es, h => by
    simp only [Store.decodeList, List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h ⊢
    obtain ⟨e, he, es', hes, rfl⟩ := h
    have := @df_decodeList_ext st st' hx xs es' (by simpa [Store.decodeList] using hes)
    exact ⟨e, decodeE_ext hx he, es', by simpa [Store.decodeList] using this, rfl⟩

theorem df_decodeList_length {st : Store} : ∀ {hs : List H} {es : List Expr},
    st.decodeList hs = some es → hs.length = es.length
  | [], es, h => by simp [Store.decodeList] at h; subst h; rfl
  | x :: xs, es, h => by
    simp only [Store.decodeList, List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h
    obtain ⟨e, he, es', hes, rfl⟩ := h
    simp [@df_decodeList_length st xs es' (by simpa [Store.decodeList] using hes)]

/-- `Red.appArgs` decodes to `Expr.getAppArgs` and leaves the state. -/
theorem df_appArgs_ok {s s' : RState} {h : H} {E : Expr} {as : List H} (hwf : s.store.WF)
    (hd : s.store.decodeE h = some E) (hr : Red.appArgs h s = .ok (as, s')) :
    s' = s ∧ s.store.decodeList as = some E.getAppArgs := by
  obtain ⟨h1, rfl⟩ := df_readS_ok.mp hr
  refine ⟨rfl, ?_⟩
  simpa using df_appArgsAccS hwf h hd (acc := []) (ACC := []) rfl h1

/-- `Red.appFn` decodes to `Expr.getAppFn` and leaves the state. -/
theorem df_appFn_ok {s s' : RState} {h : H} {E : Expr} {f : H} (hwf : s.store.WF)
    (hd : s.store.decodeE h = some E) (hr : Red.appFn h s = .ok (f, s')) :
    s' = s ∧ s.store.decodeE f = some E.getAppFn := by
  obtain ⟨h1, rfl⟩ := df_readS_ok.mp hr
  exact ⟨rfl, df_appFnS hwf h hd h1⟩

/-! ## The level-list comparison -/

theorem df_decodeLList_eq (st : Store) : ∀ hs : List Handle, st.decodeLList hs = hs.mapM st.decodeL
  | [] => rfl
  | u :: hs => by
    rw [Store.decodeLList, List.mapM_cons, df_decodeLList_eq st hs]
    cases st.decodeL u <;> cases hs.mapM st.decodeL <;> rfl

/-- M3c's `isEquivLsH` on two level-list handles answers some of `Level.isEquivList` of the decodes. -/
theorem df_isEquivLsH_spec {s s' : RState} {us vs : H} {US VS : List Level} {r : Option Bool}
    (h : KOKL P env fe s) (hu : s.store.decodeLs us = some US) (hv : s.store.decodeLs vs = some VS)
    (hr : isEquivLsH us vs s = .ok (r, s')) :
    KOKL P env fe s' ∧ Kept.Grows s.store s'.store ∧ r = some (Level.isEquivList US VS) := by
  obtain ⟨hs₁, hv₁, -, hd₁⟩ := decodeLs_inv hu
  obtain ⟨hs₂, hv₂, -, hd₂⟩ := decodeLs_inv hv
  unfold isEquivLsH at hr
  obtain ⟨x, s₁, h1, hr1⟩ := RM.bind_ok.mp hr
  clear hr
  obtain ⟨h1', rfl⟩ := df_levelsH_ok.mp h1
  clear h1
  rw [hv₁] at h1'; cases h1'
  obtain ⟨y, s₂, h2, hr2⟩ := RM.bind_ok.mp hr1
  clear hr1
  obtain ⟨h2', rfl⟩ := df_levelsH_ok.mp h2
  clear h2
  rw [hv₂] at h2'; cases h2'
  rw [df_decodeLList_eq] at hd₁ hd₂
  exact isEquivListLH_specL h hd₁ hd₂ hr2

/-! ## The exits and arms of the stuck comparison -/

theorem df_stuck_exit (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {s s₁ s' : RState}
    {d : Nat} {a b : H} {A B : Expr} {r : Bool} (hs : KOKL P env fe s₁) (hx : s.store.Ext s₁.store)
    (ha : s.store.decodeE a = some A) (hb : s.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B)
    (hrun : stuckIrrelH eager k fe d a b s₁ = .ok (r, s')) :
    KOKL P env fe s' ∧ s.store.Ext s'.store ∧
      stuckIrrel .verified (R eager env) env d A B = .ok r := by
  obtain ⟨h1, h2, h3⟩ := runs_of_step
    (stuckIrrelH_spec hk henv hs (decodeE_ext hx ha) (decodeE_ext hx hb) hwa hwb) r s' hrun
  exact ⟨h1, hx.trans h2, h3⟩

theorem df_eta_exit (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {s s' : RState}
    {d : Nat} {a b t y o : H} {A B T Y O : Expr} {r : Bool} (hs : KOKL P env fe s)
    (ha : s.store.decodeE a = some A) (hb : s.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B)
    (ht : s.store.decodeE t = some T) (hy : s.store.decodeE y = some Y)
    (ho : s.store.decodeE o = some O)
    (hwt : Expr.WScoped d T) (hwy : Expr.WScoped d Y) (hwo : Expr.WScoped d O)
    (hrun : (etaCertH k d t y o >>= fun x =>
      if x = true then pure true else stuckIrrelH eager k fe d a b) s = .ok (r, s')) :
    KOKL P env fe s' ∧ s.store.Ext s'.store ∧
      (etaCert .verified (R eager env) env d T Y O >>= fun x =>
        if x = true then pure true else stuckIrrel .verified (R eager env) env d A B) = .ok r := by
  obtain ⟨x, s₁, h1, h2⟩ := RM.bind_ok.mp hrun
  obtain ⟨k1, e1, q1⟩ := runs_of_step (etaCertH_spec hk henv hs ht hy ho hwt hwy hwo) x s₁ h1
  rw [q1]
  cases x with
  | true =>
    simp only [↓reduceIte] at h2
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp h2
    exact ⟨k1, e1, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    exact df_stuck_exit hk henv k1 e1 ha hb hwa hwb h2

/-- A variable's term, from its node. -/
theorem df_fvar_term {st : Store} (hwf : st.WF) {h : H} {i : Nat} {t : H} {E : Expr} (hv : st.viewE? h = some (.fvar i t))
    (hd : st.decodeE h = some E) : ∃ T, E = .fvar (Store.numIn st.ctx h i) T := by
  rw [decodeE_of_view hwf hv] at hd
  obtain ⟨T, -, rfl⟩ := Option.map_eq_some_iff.mp hd
  exact ⟨T, rfl⟩

/-- **The test on the nodes is con-leche's on the numbers.** -/
theorem sameVar_eq {st : Store} (hwf : st.WF) {a b : H} {i j : Nat} {t u : H} (hva : st.viewE? a = some (.fvar i t))
    (hvb : st.viewE? b = some (.fvar j u)) : (Store.numIn st.ctx a i == Store.numIn st.ctx b j) = sameVar a b i j := by
  have ha := viewE_pos hwf hva
  have hb := viewE_pos hwf hvb
  rw [Bool.eq_iff_iff, beq_iff_eq]
  unfold sameVar
  constructor
  · intro h
    rcases Store.numIn_inj ha hb h with ⟨h1, rfl⟩ | ⟨h1, -, rfl⟩
    · rw [ite_eq_left h1, beq_iff_eq]
    · rw [ite_eq_right (Nat.not_lt.2 h1), beq_iff_eq]
  · intro h
    split at h
    · rename_i h1
      obtain rfl := beq_iff_eq.1 h
      exact Store.numIn_plain h1
    · obtain rfl := beq_iff_eq.1 h
      rw [hva] at hvb
      cases hvb; rfl

/-- The decode facts of the two sides at their views. -/
theorem df_fvar_arm (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {s s' : RState}
    {d : Nat} {a b : H} {A B : Expr} {r : Bool} (hs : KOKL P env fe s)
    (ha : s.store.decodeE a = some A) (hb : s.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) {i j : Nat} {t u : H}
    (hva : s.store.viewE? a = some (.fvar i t)) (hvb : s.store.viewE? b = some (.fvar j u))
    (hrun : defeqStuckH eager k fe d a b s = .ok (r, s')) :
    KOKL P env fe s' ∧ s.store.Ext s'.store ∧
      defeqStuck .verified (R eager env) env d A B = .ok r := by
  obtain ⟨T, rfl⟩ := df_fvar_term hs.wf hva ha
  obtain ⟨U, rfl⟩ := df_fvar_term hs.wf hvb hb
  unfold defeqStuckH at hrun
  have hrun' := df_bind_view hvb (df_bind_view hva hrun)
  clear hrun
  dsimp only at hrun'
  unfold defeqStuck
  try dsimp only
  rw [sameVar_eq hs.wf hva hvb]
  by_cases hij : sameVar a b i j = true
  · simp only [hij, ↓reduceIte] at hrun' ⊢
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun'
    exact ⟨hs, Store.Ext.refl _, rfl⟩
  · simp only [hij, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
    exact df_stuck_exit hk henv hs (Store.Ext.refl _) ha hb hwa hwb hrun'

theorem df_const_arm (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {s s' : RState}
    {d : Nat} {a b : H} {A B : Expr} {r : Bool} (hs : KOKL P env fe s)
    (ha : s.store.decodeE a = some A) (hb : s.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) {n us n' us' : H}
    (hva : s.store.viewE? a = some (.const n us)) (hvb : s.store.viewE? b = some (.const n' us'))
    (hrun : defeqStuckH eager k fe d a b s = .ok (r, s')) :
    KOKL P env fe s' ∧ s.store.Ext s'.store ∧
      defeqStuck .verified (R eager env) env d A B = .ok r := by
  have hA := df_shape hs.wf hva ha
  have hB := df_shape hs.wf hvb hb
  simp only [DfShape] at hA hB
  obtain ⟨N, US, hN, hUS, rfl⟩ := hA
  obtain ⟨N', US', hN', hUS', rfl⟩ := hB
  unfold defeqStuckH at hrun
  have hrun' := df_bind_view hvb (df_bind_view hva hrun)
  clear hrun
  dsimp only at hrun'
  unfold defeqStuck
  try dsimp only
  have hnn : n = n' ↔ N = N' := by
    constructor
    · intro h; subst h; rw [hN] at hN'; cases hN'; rfl
    · intro h; subst h; exact decodeN_inj hs.wf hN hN'
  by_cases hn : N = N'
  · rw [df_if_pos (hnn.mpr hn)] at hrun'
    rw [df_if_pos hn]
    obtain ⟨l, s₁, h1, hrun1⟩ := RM.bind_ok.mp hrun'
    clear hrun'
    obtain ⟨k1, st1, rfl⟩ := df_isEquivLsH_spec hs hUS hUS' h1
    obtain ⟨x, s₂, h2, hrun2⟩ := RM.bind_ok.mp hrun1
    clear hrun1
    obtain ⟨hl, rfl⟩ := df_liftFueledH_ok.mp h2
    clear h2
    have e1 : s.store.Ext s₂.store := st1.ext
    replace hl := Option.some.inj hl
    simp only [hl]
    cases x with
    | true =>
      simp only [↓reduceIte] at hrun2 ⊢
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun2
      exact ⟨k1, e1, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun2 ⊢
      exact df_stuck_exit hk henv k1 e1 ha hb hwa hwb hrun2
  · rw [df_if_neg (fun h => hn (hnn.mp h))] at hrun'
    rw [df_if_neg hn]
    exact df_stuck_exit hk henv hs (Store.Ext.refl _) ha hb hwa hwb hrun'

theorem df_app_arm (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {s s' : RState}
    {d : Nat} {a b : H} {A B : Expr} {r : Bool} (hs : KOKL P env fe s)
    (ha : s.store.decodeE a = some A) (hb : s.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) {f x g y : H}
    (hva : s.store.viewE? a = some (.app f x)) (hvb : s.store.viewE? b = some (.app g y))
    (hrun : defeqStuckH eager k fe d a b s = .ok (r, s')) :
    KOKL P env fe s' ∧ s.store.Ext s'.store ∧
      defeqStuck .verified (R eager env) env d A B = .ok r := by
  have hA := df_shape hs.wf hva ha
  have hB := df_shape hs.wf hvb hb
  simp only [DfShape] at hA hB
  obtain ⟨F, X, -, -, rfl⟩ := hA
  obtain ⟨G, Y, -, -, rfl⟩ := hB
  unfold defeqStuckH at hrun
  have hrun' := df_bind_view hvb (df_bind_view hva hrun)
  clear hrun
  dsimp only at hrun'
  unfold defeqStuck
  try dsimp only
  generalize hAe : Expr.app F X = A at ha hwa ⊢
  generalize hBe : Expr.app G Y = B at hb hwb ⊢
  obtain ⟨as₁, s₁, h1, hrun1⟩ := RM.bind_ok.mp hrun'
  clear hrun'
  obtain ⟨rfl, hd₁⟩ := df_appArgs_ok hs.wf ha h1
  clear h1
  obtain ⟨as₂, s₂, h2, hrun2⟩ := RM.bind_ok.mp hrun1
  clear hrun1
  obtain ⟨rfl, hd₂⟩ := df_appArgs_ok hs.wf hb h2
  clear h2
  have hlen : as₁.length = as₂.length ↔ A.getAppArgs.length = B.getAppArgs.length := by
    rw [df_decodeList_length hd₁, df_decodeList_length hd₂]
  by_cases hl : A.getAppArgs.length = B.getAppArgs.length
  · rw [df_if_pos (hlen.mpr hl)] at hrun2
    rw [df_if_pos hl]
    obtain ⟨h₁, s₃, h3, hrun3⟩ := RM.bind_ok.mp hrun2
    clear hrun2
    obtain ⟨rfl, hf₁⟩ := df_appFn_ok hs.wf ha h3
    clear h3
    obtain ⟨h₂, s₄, h4, hrun4⟩ := RM.bind_ok.mp hrun3
    clear hrun3
    obtain ⟨rfl, hf₂⟩ := df_appFn_ok hs.wf hb h4
    clear h4
    obtain ⟨v, s₅, h5, hrun5⟩ := RM.bind_ok.mp hrun4
    clear hrun4
    obtain ⟨k5, e5, q5⟩ := hk.defeq_runs hs hf₁ hf₂ (Expr.WScoped.getAppFn hwa)
      (Expr.WScoped.getAppFn hwb) v s₅ h5
    rw [df_R_defeq, show isDefEqCore .verified eager env d A.getAppFn B.getAppFn = .ok v from q5]
    simp only [bind, Except.bind]
    cases v with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun5 ⊢
      exact df_stuck_exit hk henv k5 e5 ha hb hwa hwb hrun5
    | true =>
      simp only [↓reduceIte] at hrun5 ⊢
      obtain ⟨w, s₆, h6, hrun6⟩ := RM.bind_ok.mp hrun5
      clear hrun5
      obtain ⟨k6, e6, q6⟩ := runs_of_step (defEqListH_spec hk k5 (df_decodeList_ext e5 hd₁)
        (df_decodeList_ext e5 hd₂) (Expr.WScoped.getAppArgs hwa) (Expr.WScoped.getAppArgs hwb))
        w s₆ h6
      rw [q6]
      cases w with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun6 ⊢
        exact df_stuck_exit hk henv k6 (e5.trans e6) ha hb hwa hwb hrun6
      | true =>
        simp only [↓reduceIte] at hrun6 ⊢
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun6
        exact ⟨k6, e5.trans e6, rfl⟩
  · rw [df_if_neg (fun h => hl (hlen.mp h))] at hrun2
    rw [df_if_neg hl]
    exact df_stuck_exit hk henv hs (Store.Ext.refl _) ha hb hwa hwb hrun2

/-- The view pairs a special arm of `defeqStuckH` takes (the two variables, the two constants, the
two applications, a λ on either side). -/
def DfSpecial : NodeE → NodeE → Bool
  | .fvar _ _, .fvar _ _ | .const _ _, .const _ _
  | .app _ _, .app _ _ | .lam _ _, _ | _, .lam _ _ => true
  | _, _ => false

theorem df_etaL_arm (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {s s' : RState}
    {d : Nat} {a b : H} {A B : Expr} {r : Bool} (hs : KOKL P env fe s)
    (ha : s.store.decodeE a = some A) (hb : s.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) {t y : H} {vb : NodeE}
    (hva : s.store.viewE? a = some (.lam t y)) (hvb : s.store.viewE? b = some vb)
    (hrun : defeqStuckH eager k fe d a b s = .ok (r, s')) :
    KOKL P env fe s' ∧ s.store.Ext s'.store ∧
      defeqStuck .verified (R eager env) env d A B = .ok r := by
  have hA := df_shape hs.wf hva ha
  simp only [DfShape] at hA
  obtain ⟨T, Y, hT, hY, rfl⟩ := hA
  unfold defeqStuckH at hrun
  have hrun' := df_bind_view hvb (df_bind_view hva hrun)
  clear hrun
  dsimp only at hrun'
  unfold defeqStuck
  try dsimp only
  exact df_eta_exit hk henv hs ha hb hwa hwb hT hY hb (df_ws_lam hwa).1 (df_ws_lam hwa).2 hwb hrun'

theorem df_etaR_arm (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {s s' : RState}
    {d : Nat} {a b : H} {A B : Expr} {r : Bool} (hs : KOKL P env fe s)
    (ha : s.store.decodeE a = some A) (hb : s.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) {t y : H} {va : NodeE}
    (hnl : ∀ t' y', va ≠ .lam t' y')
    (hva : s.store.viewE? a = some va) (hvb : s.store.viewE? b = some (.lam t y))
    (hrun : defeqStuckH eager k fe d a b s = .ok (r, s')) :
    KOKL P env fe s' ∧ s.store.Ext s'.store ∧
      defeqStuck .verified (R eager env) env d A B = .ok r := by
  have hB := df_shape hs.wf hvb hb
  simp only [DfShape] at hB
  obtain ⟨T, Y, hT, hY, rfl⟩ := hB
  have hA := df_shape hs.wf hva ha
  unfold defeqStuckH at hrun
  have hrun' := df_bind_view hvb (df_bind_view hva hrun)
  clear hrun
  cases va
  case lam t' y' => exact absurd rfl (hnl t' y')
  all_goals
    simp only [DfShape] at hA
    rcases hA with ⟨_, _, _, _, _, _, _, _⟩
    dsimp only at hrun'
    unfold defeqStuck
    try dsimp only
    exact df_eta_exit hk henv hs ha hb hwa hwb hT hY ha (df_ws_lam hwb).1 (df_ws_lam hwb).2 hwa hrun'

/-- Every pair of views that no special arm takes ends in the irrelevance fallback. -/
theorem df_stuck_arm (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {s s' : RState}
    {d : Nat} {a b : H} {A B : Expr} {r : Bool} (hs : KOKL P env fe s)
    (ha : s.store.decodeE a = some A) (hb : s.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) {va vb : NodeE}
    (hva : s.store.viewE? a = some va) (hvb : s.store.viewE? b = some vb)
    (hsp : DfSpecial va vb = false)
    (hrun : defeqStuckH eager k fe d a b s = .ok (r, s')) :
    KOKL P env fe s' ∧ s.store.Ext s'.store ∧
      defeqStuck .verified (R eager env) env d A B = .ok r := by
  have hA := df_shape hs.wf hva ha
  have hB := df_shape hs.wf hvb hb
  unfold defeqStuckH at hrun
  have hrun' := df_bind_view hvb (df_bind_view hva hrun)
  clear hrun
  cases va <;> cases vb <;> cases hsp
  all_goals
    simp only [DfShape] at hA hB
    rcases hA with ⟨_, _, _, _, _, _, _, _⟩
    rcases hB with ⟨_, _, _, _, _, _, _, _⟩
    dsimp only at hrun'
    unfold defeqStuck
    try dsimp only
    exact df_stuck_exit hk henv hs (Store.Ext.refl _) ha hb hwa hwb hrun'

theorem defeqStuckH_spec (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} {a b : H}
    {A B : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hb : s₀.store.decodeE b = some B) (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (defeqStuckH eager k fe d a b)
      (fun x _ => defeqStuck .verified (R eager env) env d A B = .ok x) := by
  apply step_of_runs
  intro r s' hrun
  have hrun0 := hrun
  unfold defeqStuckH at hrun
  obtain ⟨va, s₁, h1, hrun1⟩ := RM.bind_ok.mp hrun
  clear hrun
  obtain ⟨hva, rfl⟩ := viewE_ok.mp h1
  clear h1
  obtain ⟨vb, s₂, h2, hrun2⟩ := RM.bind_ok.mp hrun1
  clear hrun1
  obtain ⟨hvb, rfl⟩ := viewE_ok.mp h2
  clear h2
  cases va <;> cases vb
  all_goals first
    | exact df_fvar_arm hk henv hs ha hb hwa hwb hva hvb hrun0
    | exact df_const_arm hk henv hs ha hb hwa hwb hva hvb hrun0
    | exact df_app_arm hk henv hs ha hb hwa hwb hva hvb hrun0
    | exact df_etaL_arm hk henv hs ha hb hwa hwb hva hvb hrun0
    | exact df_etaR_arm hk henv hs ha hb hwa hwb (by intros; simp) hva hvb hrun0
    | exact df_stuck_arm hk henv hs ha hb hwa hwb hva hvb rfl hrun0

/-! ## The lazy procedure and the body -/

theorem df_step_bind {α β : Type} {c : RM α} {f : α → RM β} {s s' : RState} {r : β}
    {Q : Store → α → Prop} (hc : Runs P env fe s c Q) (hrun : (c >>= f) s = .ok (r, s')) :
    ∃ x s₁, KOKL P env fe s₁ ∧ s.store.Ext s₁.store ∧ Q s₁.store x ∧ f x s₁ = .ok (r, s') := by
  obtain ⟨x, s₁, h1, h2⟩ := RM.bind_ok.mp hrun
  obtain ⟨k1, e1, q1⟩ := hc x s₁ h1
  exact ⟨x, s₁, k1, e1, q1, h2⟩

theorem df_ok_bind {ε α β : Type} {v : α} {f : α → Except ε β} :
    (Except.ok v >>= f : Except ε β) = f v := rfl

theorem df_whnfCore_runs (hk : KnotSpec P env fe eager k) (c : Bool) {s : RState} {d : Nat}
    {i : H} {e : Expr} (hs : KOKL P env fe s) (hd : s.store.decodeE i = some e)
    (hw : Expr.WScoped d e) :
    Runs P env fe s (k.whnfCore c d i)
      (SimE (fun d e => whnfCore .verified eager env d e c) d e) :=
  triple_iff_run.mp (hk.whnfCore c s d i e hs hd hw)

/-- The tail of the lazy procedure past the lazy-delta loop's stuck pair. -/
theorem df_lazy_tail (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {s s' : RState}
    {d : Nat} {a b : H} {A B : Expr} {r : Bool} (hs : KOKL P env fe s)
    (ha : s.store.decodeE a = some A) (hb : s.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B)
    (hrun : (do
      if ← defeqProjPairH eager k fe d a b then pure true else
      if !(← headIsProjH a) && !(← headIsProjH b) then
        defeqStuckH eager k fe d a b else do
      let a₂ ← k.whnfCore false d a
      let b₂ ← k.whnfCore false d b
      if a₂ == a && b₂ == b then defeqStuckH eager k fe d a b
      else k.defeq d a₂ b₂ : RM Bool) s = .ok (r, s')) :
    KOKL P env fe s' ∧ s.store.Ext s'.store ∧
      (do
        if ← defeqProjPair .verified (R eager env) env d A B then pure true else
        if !A.headIsProj && !B.headIsProj then defeqStuck .verified (R eager env) env d A B else
        let a₂ ← (R eager env).whnfCore false d A
        let b₂ ← (R eager env).whnfCore false d B
        if a₂ == A && b₂ == B then defeqStuck .verified (R eager env) env d A B
        else (R eager env).defeq d a₂ b₂ : CheckM Bool) = .ok r := by
  obtain ⟨p, s₁, k1, e1, q1, hrun1⟩ :=
    df_step_bind (runs_of_step (defeqProjPairH_spec hk henv hs ha hb hwa hwb)) hrun
  clear hrun
  have ha1 := decodeE_ext e1 ha
  have hb1 := decodeE_ext e1 hb
  rw [q1, df_ok_bind]
  cases p with
  | true =>
    simp only [↓reduceIte] at hrun1 ⊢
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun1
    exact ⟨k1, e1, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun1 ⊢
    obtain ⟨pa, s₂, k2, e2, q2, hrun2⟩ :=
      df_step_bind (runs_of_step (headIsProjH_spec k1 ha1)) hrun1
    clear hrun1
    have ha2 := decodeE_ext e2 ha1
    have hb2 := decodeE_ext e2 hb1
    obtain ⟨pb, s₃, k3, e3, q3, hrun3⟩ :=
      df_step_bind (runs_of_step (headIsProjH_spec k2 hb2)) hrun2
    clear hrun2
    subst q2
    subst q3
    have e13 : s.store.Ext s₃.store := e1.trans (e2.trans e3)
    have ha3 := decodeE_ext e3 ha2
    have hb3 := decodeE_ext e3 hb2
    by_cases hnp : (!A.headIsProj && !B.headIsProj) = true
    · rw [df_if_pos hnp] at hrun3
      rw [df_if_pos hnp]
      obtain ⟨k4, e4, q4⟩ := runs_of_step (defeqStuckH_spec hk henv k3 ha3 hb3 hwa hwb) r s' hrun3
      exact ⟨k4, e13.trans e4, q4⟩
    · rw [df_if_neg hnp] at hrun3
      rw [df_if_neg hnp]
      obtain ⟨a₂, s₄, k4, e4, ⟨A₂, hA₂, hwA₂, qA₂⟩, hrun4⟩ :=
        df_step_bind (df_whnfCore_runs hk false k3 ha3 hwa) hrun3
      clear hrun3
      have ha4 := decodeE_ext e4 ha3
      have hb4 := decodeE_ext e4 hb3
      obtain ⟨b₂, s₅, k5, e5, ⟨B₂, hB₂, hwB₂, qB₂⟩, hrun5⟩ :=
        df_step_bind (df_whnfCore_runs hk false k4 hb4 hwb) hrun4
      clear hrun4
      have ha5 := decodeE_ext e5 ha4
      have hb5 := decodeE_ext e5 hb4
      have hA₂5 := decodeE_ext e5 hA₂
      rw [show (R eager env).whnfCore false d A = .ok A₂ from qA₂, df_ok_bind,
        show (R eager env).whnfCore false d B = .ok B₂ from qB₂, df_ok_bind]
      have hbeq : (a₂ == a && b₂ == b) = (A₂ == A && B₂ == B) := by
        rw [beq_decodeE k5.wf hA₂5 ha5, beq_decodeE k5.wf hB₂ hb5]
      have e15 : s.store.Ext s₅.store := e13.trans (e4.trans e5)
      by_cases hu : (A₂ == A && B₂ == B) = true
      · rw [df_if_pos (hbeq ▸ hu)] at hrun5
        rw [df_if_pos hu]
        obtain ⟨k6, e6, q6⟩ := runs_of_step (defeqStuckH_spec hk henv k5 ha5 hb5 hwa hwb) r s' hrun5
        exact ⟨k6, e15.trans e6, q6⟩
      · rw [df_if_neg (fun h => hu (hbeq ▸ h))] at hrun5
        rw [df_if_neg hu]
        obtain ⟨k6, e6, q6⟩ := hk.defeq_runs k5 hA₂5 hB₂ hwA₂ hwB₂ r s' hrun5
        exact ⟨k6, e15.trans e6, q6⟩

theorem defeqLazyH_spec (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} {a b : H}
    {A B : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hb : s₀.store.decodeE b = some B) (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (defeqLazyH eager k fe d a b)
      (fun x _ => defeqLazy .verified eager (R eager env) env d A B = .ok x) := by
  apply step_of_runs
  intro r s' hrun
  unfold defeqLazyH at hrun
  unfold defeqLazy
  obtain ⟨q, s₁, k1, e1, q1, hrun1⟩ :=
    df_step_bind (runs_of_step (quickDefEqH_spec hk henv hs ha hb hwa hwb)) hrun
  clear hrun
  rw [q1, df_ok_bind]
  cases q with
  | some v =>
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun1
    exact ⟨k1, e1, rfl⟩
  | none =>
    dsimp only at hrun1 ⊢
    have ha1 := decodeE_ext e1 ha
    have hb1 := decodeE_ext e1 hb
    obtain ⟨p, s₂, k2, e2, q2, hrun2⟩ :=
      df_step_bind (runs_of_step (propIrrelH_spec hk k1 ha1 hb1 hwa hwb)) hrun1
    clear hrun1
    rw [q2, df_ok_bind]
    cases p with
    | true =>
      simp only [↓reduceIte] at hrun2 ⊢
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun2
      exact ⟨k2, e1.trans e2, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun2 ⊢
      have ha2 := decodeE_ext e2 ha1
      have hb2 := decodeE_ext e2 hb1
      obtain ⟨a', s₃, k3, e3, ⟨A', hA', hwA', qA'⟩, hrun3⟩ :=
        df_step_bind (df_whnfCore_runs hk true k2 ha2 hwa) hrun2
      clear hrun2
      have hb3 := decodeE_ext e3 hb2
      obtain ⟨b', s₄, k4, e4, ⟨B', hB', hwB', qB'⟩, hrun4⟩ :=
        df_step_bind (df_whnfCore_runs hk true k3 hb3 hwb) hrun3
      clear hrun3
      have hA'4 := decodeE_ext e4 hA'
      rw [show (R eager env).whnfCore true d A = .ok A' from qA', df_ok_bind,
        show (R eager env).whnfCore true d B = .ok B' from qB', df_ok_bind]
      have e14 : s₀.store.Ext s₄.store := e1.trans (e2.trans (e3.trans e4))
      obtain ⟨q', s₅, k5, e5, q5, hrun5⟩ :=
        df_step_bind (runs_of_step (quickDefEqH_spec hk henv k4 hA'4 hB' hwA' hwB')) hrun4
      clear hrun4
      rw [q5, df_ok_bind]
      cases q' with
      | some v =>
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun5
        exact ⟨k5, e14.trans e5, rfl⟩
      | none =>
        dsimp only at hrun5 ⊢
        obtain ⟨lr, s₆, k6, e6, ⟨lv, qlv, hlv⟩, hrun6⟩ :=
          df_step_bind (runs_of_step (lazyDeltaReductionH_spec hk henv defeqLoopFuel k5
            (decodeE_ext e5 hA'4) (decodeE_ext e5 hB') hwA' hwB')) hrun5
        clear hrun5
        rw [qlv, df_ok_bind]
        have e16 : s₀.store.Ext s₆.store := e14.trans (e5.trans e6)
        cases lr with
        | verdict v =>
          simp only [LazySim] at hlv
          subst hlv
          obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun6
          exact ⟨k6, e16, rfl⟩
        | unknown a₁ b₁ =>
          obtain ⟨A₁, B₁, hA₁, hB₁, rfl, hwA₁, hwB₁⟩ := hlv
          dsimp only at hrun6 ⊢
          obtain ⟨k7, e7, q7⟩ := df_lazy_tail hk henv k6 hA₁ hB₁ hwA₁ hwB₁ hrun6
          exact ⟨k7, e16.trans e7, q7⟩

/-- **M3c's defeq body meets its L-RED triple**. -/
theorem defeqBodyB_spec (henv : EnvWF env) :
    ∀ eager k, KnotSpec P env fe eager k →
      BodySpecV P env fe (defeqBodyB fe eager k) (isDefEqCore .verified eager env) := by
  intro eager k hk s₀ d a b A B hs ha hb hwa hwb
  refine triple_iff_run.mpr ?_
  intro r s' hrun
  show KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ isDefEqCore .verified eager env d A B = .ok r
  rw [isDefEqCore_unfold]
  unfold defeqBody
  simp only [defeqBodyB] at hrun
  unfold defeqBodyH at hrun
  have hbeq : (a == b) = (A == B) := (beq_decodeE hs.wf ha hb).symm
  by_cases hab : (A == B) = true
  · rw [df_if_pos (hbeq ▸ hab)] at hrun
    rw [df_if_pos hab]
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun
    exact ⟨hs, Store.Ext.refl _, rfl⟩
  · rw [df_if_neg (fun h => hab (hbeq ▸ h))] at hrun
    rw [df_if_neg hab]
    obtain ⟨t, s₁, k1, e1, ⟨q1, qs1⟩, hrun1⟩ :=
      df_step_bind (runs_of_step (ctorTargetForH_spec (eager := eager) hs ha hb)) hrun
    clear hrun
    have ha1 := decodeE_ext e1 ha
    have hb1 := decodeE_ext e1 hb
    cases t with
    | some c =>
      obtain ⟨C, hC, hCt⟩ : ∃ C, s₁.store.decodeN c = some C ∧
          ctorTargetFor env eager A B = some C := by
        cases hct : ctorTargetFor env eager A B with
        | none => rw [hct] at qs1; simp at qs1
        | some C => exact ⟨C, by simpa [hct] using q1, rfl⟩
      rw [hCt]
      dsimp only at hrun1 ⊢
      obtain ⟨w, s₂, k2, e2, ⟨W, hW, hwW, qW⟩, hrun2⟩ :=
        df_step_bind (runs_of_step (step_of_runs (hk.whnf_runs k1 ha1 hwa))) hrun1
      clear hrun1
      rw [show (R eager env).whnf d A = .ok W from qW, df_ok_bind]
      obtain ⟨o, s₃, k3, e3, q3, hrun3⟩ :=
        df_step_bind (runs_of_step (ctorHeadAgainstH_spec k2 (decodeN_ext e2 hC) hW)) hrun2
      clear hrun2
      subst q3
      have e13 : s₀.store.Ext s₃.store := e1.trans (e2.trans e3)
      rcases hco : ctorHeadAgainst env C W with _ | ⟨_ | _⟩
      · rw [hco] at hrun3
        try rw [hco]
        dsimp only at hrun3 ⊢
        obtain ⟨k4, e4, q4⟩ := runs_of_step (defeqLazyH_spec hk henv k3
          (decodeE_ext (e2.trans e3) ha1) (decodeE_ext (e2.trans e3) hb1) hwa hwb) r s' hrun3
        exact ⟨k4, e13.trans e4, q4⟩
      · rw [hco] at hrun3
        try rw [hco]
        dsimp only at hrun3 ⊢
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun3
        exact ⟨k3, e13, rfl⟩
      · rw [hco] at hrun3
        try rw [hco]
        dsimp only at hrun3 ⊢
        obtain ⟨k4, e4, q4⟩ := runs_of_step (defeqLazyH_spec hk henv k3
          (decodeE_ext e3 hW) (decodeE_ext (e2.trans e3) hb1) hwW hwb) r s' hrun3
        exact ⟨k4, e13.trans e4, q4⟩
    | none =>
      have hCt : ctorTargetFor env eager A B = none := by simpa using q1.symm
      rw [hCt]
      dsimp only at hrun1 ⊢
      obtain ⟨t, s₂, k2, e2, ⟨q2, qs2⟩, hrun2⟩ :=
        df_step_bind (runs_of_step (ctorTargetForH_spec (eager := eager) k1 hb1 ha1)) hrun1
      clear hrun1
      have ha2 := decodeE_ext e2 ha1
      have hb2 := decodeE_ext e2 hb1
      have e12 : s₀.store.Ext s₂.store := e1.trans e2
      cases t with
      | some c =>
        obtain ⟨C, hC, hCt'⟩ : ∃ C, s₂.store.decodeN c = some C ∧
            ctorTargetFor env eager B A = some C := by
          cases hct : ctorTargetFor env eager B A with
          | none => rw [hct] at qs2; simp at qs2
          | some C => exact ⟨C, by simpa [hct] using q2, rfl⟩
        rw [hCt']
        dsimp only at hrun2 ⊢
        obtain ⟨w, s₃, k3, e3, ⟨W, hW, hwW, qW⟩, hrun3⟩ :=
          df_step_bind (runs_of_step (step_of_runs (hk.whnf_runs k2 hb2 hwb))) hrun2
        clear hrun2
        rw [show (R eager env).whnf d B = .ok W from qW, df_ok_bind]
        obtain ⟨o, s₄, k4, e4, q4, hrun4⟩ :=
          df_step_bind (runs_of_step (ctorHeadAgainstH_spec k3 (decodeN_ext e3 hC) hW)) hrun3
        clear hrun3
        subst q4
        have e14 : s₀.store.Ext s₄.store := e12.trans (e3.trans e4)
        rcases hco : ctorHeadAgainst env C W with _ | ⟨_ | _⟩
        · rw [hco] at hrun4
          try rw [hco]
          dsimp only at hrun4 ⊢
          obtain ⟨k5, e5, q5⟩ := runs_of_step (defeqLazyH_spec hk henv k4
            (decodeE_ext (e3.trans e4) ha2) (decodeE_ext (e3.trans e4) hb2) hwa hwb) r s' hrun4
          exact ⟨k5, e14.trans e5, q5⟩
        · rw [hco] at hrun4
          try rw [hco]
          dsimp only at hrun4 ⊢
          obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun4
          exact ⟨k4, e14, rfl⟩
        · rw [hco] at hrun4
          try rw [hco]
          dsimp only at hrun4 ⊢
          obtain ⟨k5, e5, q5⟩ := runs_of_step (defeqLazyH_spec hk henv k4
            (decodeE_ext (e3.trans e4) ha2) (decodeE_ext e4 hW) hwa hwW) r s' hrun4
          exact ⟨k5, e14.trans e5, q5⟩
      | none =>
        have hCt' : ctorTargetFor env eager B A = none := by simpa using q2.symm
        rw [hCt']
        dsimp only at hrun2 ⊢
        obtain ⟨k3, e3, q3⟩ := runs_of_step (defeqLazyH_spec hk henv k2 ha2 hb2 hwa hwb) r s' hrun2
        exact ⟨k3, e12.trans e3, q3⟩

end ConLecheX86.Link.M3c
