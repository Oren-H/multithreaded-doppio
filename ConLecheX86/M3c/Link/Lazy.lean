-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module
public import ConLecheX86.M3c.Link.Whnf
public import ConLecheX86.M3a.WhnfCoreLink
public import ConLecheX86.M3k.Levels
public import ConLecheX86.M3k.Grow
public import ConLecheX86.M3k.LevelsKeep
public import ConLecheX86.M3a.InstRevLink

@[expose] public section

namespace ConLecheX86.Link.M3c

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH} {s₀ : RState}

theorem lazy_run {β : Type} {c : RM β} {Q : β → Store → Prop} (h : Step P env fe s₀ c Q)
    {r : β} {s' : RState} (hr : c s₀ = .ok (r, s')) :
    KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ Q r s'.store :=
  step_iff_run.mp h r s' hr

theorem lazy_defeq_run (hk : KnotSpec P env fe eager k) {d : Nat} {i j : H} {a b : Expr}
    (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE i = some a) (hb : s₀.store.decodeE j = some b)
    (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) {x : Bool} {s' : RState}
    (hr : k.defeq d i j s₀ = .ok (x, s')) :
    KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ isDefEqCore .verified eager env d a b = .ok x :=
  triple_iff_run.mp (hk.defeq s₀ d i j a b hs ha hb hwa hwb) x s' hr

theorem lazy_infer_run (hk : KnotSpec P env fe eager k) {d : Nat} {i : H} {e : Expr}
    (hs : KOKL P env fe s₀) (he : s₀.store.decodeE i = some e) (hw : Expr.WScoped d e)
    {r : H} {s' : RState} (hr : k.infer d i s₀ = .ok (r, s')) :
    KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ ∃ v, s'.store.decodeE r = some v ∧ Expr.WScoped d v ∧
      inferTypeCore .verified eager env d e = .ok v :=
  triple_iff_run.mp (hk.infer s₀ d i e hs he hw) r s' hr

theorem lazy_whnfCore_run (hk : KnotSpec P env fe eager k) (c : Bool) {d : Nat} {i : H} {e : Expr}
    (hs : KOKL P env fe s₀) (he : s₀.store.decodeE i = some e) (hw : Expr.WScoped d e)
    {r : H} {s' : RState} (hr : k.whnfCore c d i s₀ = .ok (r, s')) :
    KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ ∃ v, s'.store.decodeE r = some v ∧ Expr.WScoped d v ∧
      whnfCore .verified eager env d e c = .ok v :=
  triple_iff_run.mp (hk.whnfCore c s₀ d i e hs he hw) r s' hr

/-! ## Lists of handles (the accumulator of the binder telescope, spines) -/

theorem lazy_mapM_get {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {L : List β}, l.mapM f = some L →
      l.length = L.length ∧ ∀ i (h₁ : i < l.length) (h₂ : i < L.length), f l[i] = some L[i]
  | [], L, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun i h₁ => absurd h₁ (by simp)⟩
  | a :: l, L, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hfa, hl] at h
      | some L' =>
        simp only [hfa, hl, Option.bind_some, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hget⟩ := lazy_mapM_get hl
        refine ⟨by simp [hlen], fun i h₁ h₂ => ?_⟩
        cases i with
        | zero => simpa using hfa
        | succ i => simpa using hget i (by simpa using h₁) (by simpa using h₂)

theorem lazy_mapM_append {α β : Type} {f : α → Option β} {l₁ l₂ : List α} {L₁ L₂ : List β}
    (h₁ : l₁.mapM f = some L₁) (h₂ : l₂.mapM f = some L₂) : (l₁ ++ l₂).mapM f = some (L₁ ++ L₂) := by
  simp [List.mapM_append, h₁, h₂]

theorem lazy_mapM_reverse {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {L : List β}, l.mapM f = some L → l.reverse.mapM f = some L.reverse
  | [], L, h => by simpa using h
  | a :: l, L, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hfa, hl] at h
      | some L' =>
        simp only [hfa, hl, Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [List.reverse_cons]
        exact lazy_mapM_append (lazy_mapM_reverse hl) (by simp [hfa])

/-- The accumulator of handles, read innermost first, as M3a's argument relation. -/
theorem lazy_argsDec {st : Store} {fvs : Array H} {FVS : List Expr}
    (hf : st.decodeList fvs.toList.reverse = some FVS) : ArgsDec st fvs FVS.reverse.toArray := by
  have h := lazy_mapM_reverse hf
  rw [List.reverse_reverse] at h
  obtain ⟨hlen, hget⟩ := lazy_mapM_get h
  refine ⟨by simpa using hlen, fun i h₁ h₂ => ?_⟩
  have := hget i (by simpa using h₁) (by simpa using h₂)
  simpa using this

theorem lazy_runW_ok {α : Type} {f : Store → Option (α × Store)} {s s' : RState} {r : α} :
    Red.runW f s = .ok (r, s') ↔ ∃ st', f s.store = some (r, st') ∧ s' = { s with store := st' } := by
  unfold Red.runW
  cases hf : f s.store with
  | none => rm_simp [hf]
  | some p =>
    obtain ⟨a, st'⟩ := p; rm_simp [hf, eq_comm]
    exact ⟨fun ⟨h1, h2⟩ => ⟨st', ⟨h1, rfl⟩, h2⟩, fun ⟨_, ⟨h1, h3⟩, h2⟩ => ⟨h1, h3 ▸ h2⟩⟩

/-- `Red.instRev` (M3a's `instRevW`, `instRevW_spec`) opens a term over the accumulator. -/
theorem lazy_instRev_run {e : H} {E : Expr} {fvs : Array H} {FVS : List Expr}
    (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E)
    (hf : s₀.store.decodeList fvs.toList.reverse = some FVS) {r : H} {s' : RState}
    (hr : Red.instRev e fvs 0 s₀ = .ok (r, s')) :
    KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ s'.store.decodeE r = some (E.instantiateList FVS) := by
  obtain ⟨st', hw, rfl⟩ := lazy_runW_ok.mp hr
  obtain ⟨hwf, hg, hd⟩ := instRevW_spec hs.wf he (lazy_argsDec hf) hw
  refine ⟨KOKL.grow hs hwf hg, hg.ext, ?_⟩
  rw [hd, Expr.instantiateRev_spec]
  simp

theorem lazy_readS_ok {α : Type} {f : Store → Option α} {s s' : RState} {a : α} :
    Red.readS f s = .ok (a, s') ↔ f s.store = some a ∧ s' = s := by
  unfold Red.readS
  cases hv : f s.store <;> rm_simp [hv, eq_comm]

theorem lazy_appFnS {st : Store} (hwf : st.WF) : ∀ {E : Expr} {h f : H}, st.decodeE h = some E →
    Red.appFnS st h = some f → st.decodeE f = some E.getAppFn := by
  intro E
  induction E
  case app F X ihF _ =>
    intro h f hd hf
    obtain ⟨g, x, hv, hg, -, hdg, -⟩ := decodeE_app_inv hd
    rw [Red.appFnS, hv] at hf
    simp only [hg, ite_true] at hf
    exact ihF hdg hf
  all_goals
    intro h f hd hf
    rw [Red.appFnS] at hf
    cases hv : st.viewE? h with
    | none => rw [hv] at hf; cases hf
    | some v =>
      rw [hv] at hf
      cases v
      case app g x =>
        exfalso
        have := decodeE_of_view hwf hv
        rw [hd] at this
        obtain ⟨_, _, _, _, h'⟩ := opt2_eq_some.mp this.symm
        cases h'
      all_goals (simp only [Option.some.injEq] at hf; subst hf; exact hd)

theorem lazy_appArgsAccS {st : Store} (hwf : st.WF) : ∀ {E : Expr} {h : H} {acc as : List H}
    {ACC : List Expr}, st.decodeE h = some E → st.decodeList acc = some ACC →
    Red.appArgsAccS st h acc = some as → st.decodeList as = some (E.getAppArgs ++ ACC) := by
  intro E
  induction E
  case app F X ihF _ =>
    intro h acc as ACC hd hacc hf
    obtain ⟨g, x, hv, hg, -, hdg, hdx⟩ := decodeE_app_inv hd
    rw [Red.appArgsAccS, hv] at hf
    simp only [hg, ite_true] at hf
    have hacc' : st.decodeList (x :: acc) = some (X :: ACC) := by
      simp only [Store.decodeList, List.mapM_cons, hdx] at hacc ⊢; simp [hacc]
    have := ihF hdg hacc' hf
    simpa [Expr.getAppArgs] using this
  all_goals
    intro h acc as ACC hd hacc hf
    rw [Red.appArgsAccS] at hf
    cases hv : st.viewE? h with
    | none => rw [hv] at hf; cases hf
    | some v =>
      rw [hv] at hf
      cases v
      case app g x =>
        exfalso
        have := decodeE_of_view hwf hv
        rw [hd] at this
        obtain ⟨_, _, _, _, h'⟩ := opt2_eq_some.mp this.symm
        cases h'
      all_goals (simp only [Option.some.injEq] at hf; subst hf; simpa [Expr.getAppArgs] using hacc)

theorem lazy_appArgs_ok {s s' : RState} {h : H} {E : Expr} {as : List H} (hwf : s.store.WF)
    (hd : s.store.decodeE h = some E) (hr : Red.appArgs h s = .ok (as, s')) :
    s' = s ∧ s.store.decodeList as = some E.getAppArgs := by
  obtain ⟨h1, rfl⟩ := lazy_readS_ok.mp hr
  refine ⟨rfl, ?_⟩
  simpa using lazy_appArgsAccS hwf (acc := []) (ACC := []) hd (by simp [Store.decodeList]) h1

theorem lazy_appFn_ok {s s' : RState} {h : H} {E : Expr} {f : H} (hwf : s.store.WF)
    (hd : s.store.decodeE h = some E) (hr : Red.appFn h s = .ok (f, s')) :
    s' = s ∧ s.store.decodeE f = some E.getAppFn := by
  obtain ⟨h1, rfl⟩ := lazy_readS_ok.mp hr
  exact ⟨rfl, lazy_appFnS hwf hd h1⟩

theorem lazy_headViewH_ok {s s' : RState} {h : H} {E : Expr} {v : NodeE} (hwf : s.store.WF)
    (hd : s.store.decodeE h = some E) (hr : headViewH h s = .ok (v, s')) :
    s' = s ∧ ∃ f, s.store.viewE? f = some v ∧ s.store.decodeE f = some E.getAppFn := by
  unfold headViewH at hr
  obtain ⟨f, s₁, h1, h2⟩ := RM.bind_ok.mp hr
  obtain ⟨rfl, hf⟩ := lazy_appFn_ok hwf hd h1
  obtain ⟨hv, rfl⟩ := viewE_ok.mp h2
  exact ⟨rfl, f, hv, hf⟩

theorem lazy_levelsH_ok {h : H} {s s' : RState} {x : List H} :
    levelsH h s = .ok (x, s') ↔ s.store.viewLs? h = some x ∧ s' = s := by
  unfold levelsH
  cases hv : s.store.viewLs? h <;> rm_simp [hv, eq_comm]

theorem lazy_decodeLList_eq (st : Store) : ∀ hs : List Handle, st.decodeLList hs = hs.mapM st.decodeL
  | [] => rfl
  | u :: hs => by
    rw [Store.decodeLList, List.mapM_cons, lazy_decodeLList_eq st hs]
    cases st.decodeL u <;> cases hs.mapM st.decodeL <;> rfl

theorem lazy_isEquivLsH {s s' : RState} {us vs : H} {US VS : List Level} {r : Option Bool}
    (h : KOKL P env fe s) (hu : s.store.decodeLs us = some US) (hv : s.store.decodeLs vs = some VS)
    (hr : isEquivLsH us vs s = .ok (r, s')) :
    KOKL P env fe s' ∧ Kept.Grows s.store s'.store ∧ r = some (Level.isEquivList US VS) := by
  obtain ⟨hs₁, hv₁, -, hd₁⟩ := decodeLs_inv hu
  obtain ⟨hs₂, hv₂, -, hd₂⟩ := decodeLs_inv hv
  unfold isEquivLsH at hr
  obtain ⟨x, s₁, h1, hr1⟩ := RM.bind_ok.mp hr
  clear hr
  obtain ⟨h1', rfl⟩ := lazy_levelsH_ok.mp h1
  clear h1
  rw [hv₁] at h1'; cases h1'
  obtain ⟨y, s₂, h2, hr2⟩ := RM.bind_ok.mp hr1
  clear hr1
  obtain ⟨h2', rfl⟩ := lazy_levelsH_ok.mp h2
  clear h2
  rw [hv₂] at h2'; cases h2'
  rw [lazy_decodeLList_eq] at hd₁ hd₂
  exact isEquivListLH_specL h hd₁ hd₂ hr2

/-- A head view that is not a constant decodes to a head that is not one. -/
theorem lazy_notConst {st : Store} {f : H} {v : NodeE} {F : Expr} (hv : st.viewE? f = some v)
    (hd : st.decodeE f = some F) (hnc : ∀ n us, v ≠ .const n us) : ∀ n us, F ≠ .const n us := by
  rintro n us rfl
  obtain ⟨nh, ush, hv', -⟩ := decodeE_const_inv hd
  rw [hv] at hv'
  exact hnc nh ush (Option.some.inj hv')

theorem lazy_spineNo {r : CoreFns} {env : Env} {d : Nat} {A B : Expr}
    (h : (∀ n us, A.getAppFn ≠ .const n us) ∨ (∀ n us, B.getAppFn ≠ .const n us)) :
    defeqSpine r env d A B = .ok false := by
  unfold defeqSpine
  rcases h with h | h
  · split
    · rename_i n us hA; exact absurd hA (h n us)
    · rfl
  · split
    · split
      · rename_i n' us' hB; exact absurd hB (h n' us')
      · rfl
    · rfl

theorem defeqSpineH_spec (hk : KnotSpec P env fe eager k) {d : Nat} {a b : H} {A B : Expr}
    (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (defeqSpineH eager k fe d a b) (fun x _ => defeqSpine (R eager env) env d A B = .ok x) := by
  rw [step_iff_run]
  intro x s' hr
  unfold defeqSpineH at hr
  obtain ⟨va, s₁, h1, hrA⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₁, fa, hva, hfa⟩ := lazy_headViewH_ok hs.wf ha h1
  rw [hs₁] at hrA
  clear hr h1 hs₁
  by_cases hca : ∃ n us, va = .const n us
  · obtain ⟨n, us, rfl⟩ := hca
    have hA' := decodeE_of_view hs.wf hva
    rw [hfa] at hA'
    obtain ⟨N, US, hN, hUS, hAf⟩ := opt2_eq_some.mp hA'.symm
    simp only at hrA
    obtain ⟨vb, s₂, h2, hrB⟩ := RM.bind_ok.mp hrA
    obtain ⟨hs₂, fb, hvb, hfb⟩ := lazy_headViewH_ok hs.wf hb h2
    rw [hs₂] at hrB
    clear hrA h2 hs₂
    by_cases hcb : ∃ n us, vb = .const n us
    · obtain ⟨n', us', rfl⟩ := hcb
      have hB' := decodeE_of_view hs.wf hvb
      rw [hfb] at hB'
      obtain ⟨N', US', hN', hUS', hBf⟩ := opt2_eq_some.mp hB'.symm
      simp only at hrB
      obtain ⟨aargs, s₃, h3, hrC⟩ := RM.bind_ok.mp hrB
      obtain ⟨hs₃, hda⟩ := lazy_appArgs_ok hs.wf ha h3
      rw [hs₃] at hrC
      clear hrB h3 hs₃
      obtain ⟨bargs, s₄, h4, hrD⟩ := RM.bind_ok.mp hrC
      obtain ⟨hs₄, hdb⟩ := lazy_appArgs_ok hs.wf hb h4
      rw [hs₄] at hrD
      clear hrC h4 hs₄
      have hlenA := (lazy_mapM_get (f := s₀.store.decodeE) hda).1
      have hlenB := (lazy_mapM_get (f := s₀.store.decodeE) hdb).1
      have hcond : (n = n' ∧ aargs.length = bargs.length) ↔
          (N = N' ∧ A.getAppArgs.length = B.getAppArgs.length) := by
        rw [hlenA, hlenB]
        constructor
        · rintro ⟨rfl, hl⟩
          rw [hN] at hN'; cases hN'
          exact ⟨rfl, hl⟩
        · rintro ⟨rfl, hl⟩
          exact ⟨decodeN_inj hs.wf hN hN', hl⟩
      unfold defeqSpine
      rw [← hAf, ← hBf]
      simp only
      by_cases hc : N = N' ∧ A.getAppArgs.length = B.getAppArgs.length
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond.mpr hc))] at hrD
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        obtain ⟨o, s₅, h5, hrE⟩ := RM.bind_ok.mp hrD
        clear hrD
        obtain ⟨hs₅, hst₅, ho⟩ := lazy_isEquivLsH hs hUS hUS' h5
        clear h5
        subst ho
        cases hc' : Level.isEquivList US US' with
        | false =>
          rw [hc'] at hrE
          obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrE
          exact ⟨hs₅, hst₅.ext, rfl⟩
        | true =>
            rw [hc'] at hrE
            simp only at hrE
            have hda' : s₅.store.decodeList aargs.reverse = some A.getAppArgs.reverse :=
              decodeList_ext hst₅.ext (lazy_mapM_reverse hda)
            have hdb' : s₅.store.decodeList bargs.reverse = some B.getAppArgs.reverse :=
              decodeList_ext hst₅.ext (lazy_mapM_reverse hdb)
            obtain ⟨hs', hx', hv⟩ := lazy_run (defEqListH_spec hk hs₅ hda' hdb'
              (fun x hx => Expr.WScoped.getAppArgs hwa x (List.mem_reverse.mp hx))
              (fun x hx => Expr.WScoped.getAppArgs hwb x (List.mem_reverse.mp hx))) hrE
            exact ⟨hs', hst₅.ext.trans hx', hv⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc (hcond.mp h)))] at hrD
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrD
        exact ⟨hs, Store.Ext.refl _, rfl⟩
    · have hrB' : (pure false : RM Bool) s₀ = .ok (x, s') := by
        revert hrB; cases vb <;> first | (intro h; exact h) | exact absurd ⟨_, _, rfl⟩ hcb
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrB'
      refine ⟨hs, Store.Ext.refl _, lazy_spineNo (Or.inr ?_)⟩
      exact lazy_notConst hvb hfb (fun n us h => hcb ⟨n, us, h⟩)
  · have hrA' : (pure false : RM Bool) s₀ = .ok (x, s') := by
      revert hrA; cases va <;> first | (intro h; exact h) | exact absurd ⟨_, _, rfl⟩ hca
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrA'
    refine ⟨hs, Store.Ext.refl _, lazy_spineNo (Or.inl ?_)⟩
    exact lazy_notConst hva hfa (fun n us h => hca ⟨n, us, h⟩)

theorem defeqBindersInnerH_spec (hk : KnotSpec P env fe eager k) {lam : Bool} {d : Nat} {b₁ b₂ : H}
    {B₁ B₂ : Expr} (hs : KOKL P env fe s₀) (h₁ : s₀.store.decodeE b₁ = some B₁)
    (h₂ : s₀.store.decodeE b₂ = some B₂) (hw₁ : Expr.WScoped (d + 1) B₁)
    (hw₂ : Expr.WScoped (d + 1) B₂) :
    Step P env fe s₀ (defeqBindersInnerH k lam d b₁ b₂)
      (fun x _ => defeqBindersInner .verified (R eager env) lam d B₁ B₂ = .ok x) := by
  rw [step_iff_run]
  intro x s' hr
  simp only [defeqBindersInnerH] at hr
  obtain ⟨c₁, s₁, hr₁, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₁, hx₁, hv₁⟩ := lazy_defeq_run hk hs h₁ h₂ hw₁ hw₂ hr₁
  have hpure : (R eager env).defeq (d + 1) B₁ B₂ = .ok c₁ := hv₁
  cases c₁ with
  | false =>
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
    refine ⟨hs₁, hx₁, ?_⟩
    simp [defeqBindersInner, hpure, bind, Except.bind, pure, Except.pure]
  | true =>
    cases lam with
    | false =>
      simp only [ite_true, Bool.false_eq_true, ite_false] at hr
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
      refine ⟨hs₁, hx₁, ?_⟩
      simp [defeqBindersInner, hpure, bind, Except.bind, pure, Except.pure]
    | true =>
      simp only [ite_true] at hr
      obtain ⟨t₁, s₂, hr₂, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨hs₂, hx₂, T₁, ht₁, hwt₁, hT₁⟩ :=
        lazy_infer_run hk hs₁ (decodeE_ext hx₁ h₁) hw₁ hr₂
      obtain ⟨t₂, s₃, hr₃, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨hs₃, hx₃, T₂, ht₂, hwt₂, hT₂⟩ :=
        lazy_infer_run hk hs₂ (decodeE_ext (hx₁.trans hx₂) h₂) hw₂ hr₃
      obtain ⟨c₂, s₄, hr₄, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨hs₄, hx₄, hv₂⟩ := lazy_defeq_run hk hs₃ (decodeE_ext hx₃ ht₁) ht₂ hwt₁ hwt₂ hr₄
      have hp1 : (R eager env).infer (d + 1) B₁ = .ok T₁ := hT₁
      have hp2 : (R eager env).infer (d + 1) B₂ = .ok T₂ := hT₂
      have hp3 : (R eager env).defeq (d + 1) T₁ T₂ = .ok c₂ := hv₂
      have hx : s₀.store.Ext s'.store := by
        cases c₂ <;> (simp at hr; obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr) <;>
          exact hx₁.trans (hx₂.trans (hx₃.trans hx₄))
      cases c₂ with
      | false =>
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨hs₄, hx, by simp [defeqBindersInner, hpure, hp1, hp2, hp3, bind, Except.bind, pure,
          Except.pure, CheckMode.verifiedChecks]⟩
      | true =>
        simp only [ite_true] at hr
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨hs₄, hx, by simp [defeqBindersInner, hpure, hp1, hp2, hp3, bind, Except.bind, pure,
          Except.pure, CheckMode.verifiedChecks]⟩

theorem defeqDomainH_spec (hk : KnotSpec P env fe eager k) {d : Nat} {fvs : Array H} {FVS : List Expr}
    {t₁ t₂ dm : H} {T₁ T₂ DM : Expr} (hs : KOKL P env fe s₀)
    (hf : s₀.store.decodeList fvs.toList.reverse = some FVS)
    (h₁ : s₀.store.decodeE t₁ = some T₁) (h₂ : s₀.store.decodeE t₂ = some T₂)
    (h₃ : s₀.store.decodeE dm = some DM)
    (hw₁ : Expr.WScoped d (T₁.instantiateList FVS)) (hw₃ : Expr.WScoped d DM) :
    Step P env fe s₀ (defeqDomainH k d fvs t₁ t₂ dm)
      (fun x _ => defeqDomain (R eager env) d FVS T₁ T₂ DM = .ok x) := by
  rw [step_iff_run]
  intro x s' hr
  simp only [defeqDomainH] at hr
  have hbeq := beq_decodeE hs.wf h₁ h₂
  cases hb : (t₁ == t₂) with
  | true =>
    simp only [hb, ite_true] at hr
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
    rw [hb] at hbeq
    exact ⟨hs, Store.Ext.refl _, by simp [defeqDomain, hbeq, pure, Except.pure]⟩
  | false =>
    simp only [hb, Bool.false_eq_true, ite_false] at hr
    rw [hb] at hbeq
    obtain ⟨dm₁, s₁, hr₁, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₁, hx₁, hd₁⟩ := lazy_instRev_run hs h₁ hf hr₁
    obtain ⟨hs', hx', hv⟩ := lazy_defeq_run hk hs₁ hd₁ (decodeE_ext hx₁ h₃) hw₁ hw₃ hr
    exact ⟨hs', hx₁.trans hx', by simp only [defeqDomain, hbeq, Bool.false_eq_true, ite_false]; exact hv⟩

theorem lazy_kok_intern {s : RState} {v : Node} {h : Handle} {st' : Store} (hs : KOKL P env fe s)
    (hk : s.store.KidsOK v) (hi : s.store.intern v = some (h, st')) :
    KOKL P env fe { s with store := st' } :=
  KOKL.grow hs (intern_spec hs.wf hk hi).1 (Kept.intern_grows hs.wf hk hi)

/-! ## The binder telescope -/

theorem lazy_defeqBindersH_zero (lam : Bool) (d : Nat) (fvs : Array H) (t₁ y₁ t₂ y₂ : H) :
    defeqBindersH k lam 0 d fvs t₁ y₁ t₂ y₂ = (do
      let dom₂ ← Red.instRev t₂ fvs
      let c ← defeqDomainH k d fvs t₁ t₂ dom₂
      if c = true then
        withOpen d dom₂ fun fv => do
          let _ ← binderPairH? lam y₁ y₂
          let b₁ ← Red.instRev y₁ (fvs.push fv)
          let b₂ ← Red.instRev y₂ (fvs.push fv)
          defeqBindersInnerH k lam d b₁ b₂
      else pure false) := rfl

/-- The step of the telescope (its recursion sits under the binds, past the `binderPairH?` read; smart
unfolding does not open it, so the definition is unfolded by `delta`). -/
theorem lazy_defeqBindersH_succ (lam : Bool) (n d : Nat) (fvs : Array H) (t₁ y₁ t₂ y₂ : H) :
    defeqBindersH k lam (n + 1) d fvs t₁ y₁ t₂ y₂ = (do
      let dom₂ ← Red.instRev t₂ fvs
      let c ← defeqDomainH k d fvs t₁ t₂ dom₂
      if c = true then
        withOpen d dom₂ fun fv => do
          let o ← binderPairH? lam y₁ y₂
          match o with
          | some (t₁', y₁', t₂', y₂') => defeqBindersH k lam n (d + 1) (fvs.push fv) t₁' y₁' t₂' y₂'
          | none => do
            let b₁ ← Red.instRev y₁ (fvs.push fv)
            let b₂ ← Red.instRev y₂ (fvs.push fv)
            defeqBindersInnerH k lam d b₁ b₂
      else pure false) := by
  delta defeqBindersH
  refine congrArg (Red.instRev t₂ fvs >>= ·) (funext fun dom₂ => ?_)
  refine congrArg (defeqDomainH k d fvs t₁ t₂ dom₂ >>= ·) (funext fun c => ?_)
  cases c
  · rfl
  · refine congrArg (withOpen d dom₂) (funext fun fv => ?_)
    refine congrArg (binderPairH? lam y₁ y₂ >>= ·) (funext fun o => ?_)
    rcases o with _ | ⟨a, b, c, e⟩
    · rfl
    · rfl

theorem lazy_instList_binderOf (lam : Bool) (t b : Expr) (vs : List Expr) (j : Nat) :
    (Expr.binderOf lam t b).instantiateList vs j =
      Expr.binderOf lam (t.instantiateList vs j) (b.instantiateList vs (j + 1)) := by
  cases lam <;> simp [Expr.binderOf, Expr.instantiateList]

theorem lazy_wscoped_binderOf {d : Nat} {lam : Bool} {t b : Expr} :
    Expr.WScoped d (Expr.binderOf lam t b) ↔ Expr.WScoped d t ∧ Expr.WScoped d b := by
  cases lam <;> simp [Expr.binderOf, Expr.WScoped]

/-- The leaf: both bodies opened over the accumulator, then the innermost comparison. -/
theorem lazy_bindersLeaf (hk : KnotSpec P env fe eager k) {lam : Bool} {d : Nat} {fvs : Array H}
    {FVS : List Expr} {y₁ y₂ : H} {Y₁ Y₂ : Expr} (hs : KOKL P env fe s₀)
    (hf : s₀.store.decodeList fvs.toList.reverse = some FVS)
    (h₁ : s₀.store.decodeE y₁ = some Y₁) (h₂ : s₀.store.decodeE y₂ = some Y₂)
    (hw₁ : Expr.WScoped (d + 1) (Y₁.instantiateList FVS))
    (hw₂ : Expr.WScoped (d + 1) (Y₂.instantiateList FVS)) :
    Step P env fe s₀ (do
        let b₁ ← Red.instRev y₁ fvs
        let b₂ ← Red.instRev y₂ fvs
        defeqBindersInnerH k lam d b₁ b₂)
      (fun x _ => defeqBindersInner .verified (R eager env) lam d (Y₁.instantiateList FVS)
        (Y₂.instantiateList FVS) = .ok x) := by
  rw [step_iff_run]
  intro x s' hr
  obtain ⟨b₁, s₁, hr₁, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₁, hx₁, hb₁⟩ := lazy_instRev_run hs h₁ hf hr₁
  obtain ⟨b₂, s₂, hr₂, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₂, hx₂, hb₂⟩ := lazy_instRev_run hs₁ (decodeE_ext hx₁ h₂) (decodeList_ext hx₁ hf) hr₂
  obtain ⟨hs', hx', hv⟩ :=
    lazy_run (defeqBindersInnerH_spec hk hs₂ (decodeE_ext hx₂ hb₁) hb₂ hw₁ hw₂) hr
  exact ⟨hs', hx₁.trans (hx₂.trans hx'), hv⟩

/-- The telescope at any accumulator (con-leche `BindersSpec`): the level's raw parts and the variables of the accumulator are scoped at the depth. -/
theorem lazy_binders (hk : KnotSpec P env fe eager k) (henv : EnvWF env) (lam : Bool) (fuel : Nat) :
    ∀ {d : Nat} {fvs : Array H} {FVS : List Expr} {t₁ y₁ t₂ y₂ : H} {T₁ Y₁ T₂ Y₂ : Expr}
      {s₀ : RState}, KOKL P env fe s₀ → s₀.store.decodeList fvs.toList.reverse = some FVS → (∀ x ∈ FVS, Expr.WScoped d x) →
      s₀.store.decodeE t₁ = some T₁ → s₀.store.decodeE y₁ = some Y₁ →
      s₀.store.decodeE t₂ = some T₂ → s₀.store.decodeE y₂ = some Y₂ →
      Expr.WScoped d T₁ → Expr.WScoped d Y₁ → Expr.WScoped d T₂ → Expr.WScoped d Y₂ →
      Step P env fe s₀ (defeqBindersH k lam fuel d fvs t₁ y₁ t₂ y₂)
        (fun x _ => defeqBinders .verified (R eager env) lam fuel d FVS T₁ Y₁ T₂ Y₂ = .ok x) := by
  have go : ∀ {d : Nat} {fvs : Array H} {FVS : List Expr} {t₁ y₁ t₂ y₂ : H} {T₁ Y₁ T₂ Y₂ : Expr} {s₀ : RState}
      {body : H → RM Bool}, KOKL P env fe s₀ → s₀.store.decodeList fvs.toList.reverse = some FVS → (∀ x ∈ FVS, Expr.WScoped d x) →
      s₀.store.decodeE t₁ = some T₁ → s₀.store.decodeE y₁ = some Y₁ → s₀.store.decodeE t₂ = some T₂ → s₀.store.decodeE y₂ = some Y₂ →
      Expr.WScoped d T₁ → Expr.WScoped d Y₁ → Expr.WScoped d T₂ → Expr.WScoped d Y₂ →
      ∀ {n : Nat},
      (∀ (fv : H) (s₁ : RState), KOKL P env fe s₁ →
        s₁.store.decodeList (fvs.push fv).toList.reverse = some (Expr.fvar d (T₂.instantiateList FVS) :: FVS) →
        s₁.store.decodeE y₁ = some Y₁ → s₁.store.decodeE y₂ = some Y₂ →
        defeqDomain (R eager env) d FVS T₁ T₂ (T₂.instantiateList FVS) = .ok true →
        Step P env fe s₁ (body fv) (fun x _ => defeqBinders .verified (R eager env) lam n d FVS T₁ Y₁ T₂ Y₂ = .ok x)) →
      Step P env fe s₀ (do
        let dom₂ ← Red.instRev t₂ fvs
        let c ← defeqDomainH k d fvs t₁ t₂ dom₂
        if c = true then withOpen d dom₂ body else pure false)
        (fun x _ => defeqBinders .verified (R eager env) lam n d FVS T₁ Y₁ T₂ Y₂ = .ok x) := by
    intro d fvs FVS t₁ y₁ t₂ y₂ T₁ Y₁ T₂ Y₂ s₀ body hs hf hF h₁ h₂ h₃ h₄ hw₁ hw₂ hw₃ hw₄ n hb
    have hi₁ : Expr.WScoped d (T₁.instantiateList FVS) := Expr.WScoped.instantiateList hF 0 hw₁
    have hi₃ : Expr.WScoped d (T₂.instantiateList FVS) := Expr.WScoped.instantiateList hF 0 hw₃
    rw [step_iff_run]
    intro x s' hr
    obtain ⟨dm, s₁, hr₁, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₁, hx₁, hdm⟩ := lazy_instRev_run hs h₃ hf hr₁
    obtain ⟨c, s₂, hr₂, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₂, hx₂, hc⟩ := lazy_run (defeqDomainH_spec hk hs₁ (decodeList_ext hx₁ hf)
      (decodeE_ext hx₁ h₁) (decodeE_ext hx₁ h₃) hdm hi₁ hi₃) hr₂
    have hx₀₂ := hx₁.trans hx₂
    cases c with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hr
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
      exact ⟨hs₂, hx₀₂, by rw [defeqBinders.eq_def]; dsimp only; rw [hc]; rfl⟩
    | true =>
      simp only [ite_true] at hr
      have hO := step_open (first := true) henv (φ := fun x => defeqBinders .verified (R eager env) lam n d FVS T₁ Y₁ T₂ Y₂ = .ok x) hs₂ (decodeE_ext hx₂ hdm) hi₃
        (body := body) fun fv s₃ hO => by
          have hf₃ := hO.keepList hs₂.wf (decodeList_ext hx₀₂ hf) hF
          refine hb fv s₃ hO.ok ?_ (hO.keep hs₂.wf (decodeE_ext hx₀₂ h₂) hw₂) (hO.keep hs₂.wf (decodeE_ext hx₀₂ h₄) hw₄) hc
          simp only [Store.decodeList] at hf₃ ⊢
          simp [hO.var, hf₃]
      obtain ⟨hs', hx', hv⟩ := lazy_run hO hr
      exact ⟨hs', hx₀₂.trans hx', hv⟩
  induction fuel with
  | zero =>
    intro d fvs FVS t₁ y₁ t₂ y₂ T₁ Y₁ T₂ Y₂ s₀ hs hf hF h₁ h₂ h₃ h₄ hw₁ hw₂ hw₃ hw₄
    have hi₂ : Expr.WScoped d (Y₁.instantiateList FVS 1) := Expr.WScoped.instantiateList hF 1 hw₂
    have hi₃ : Expr.WScoped d (T₂.instantiateList FVS) := Expr.WScoped.instantiateList hF 0 hw₃
    have hi₄ : Expr.WScoped d (Y₂.instantiateList FVS 1) := Expr.WScoped.instantiateList hF 1 hw₄
    rw [lazy_defeqBindersH_zero]
    refine go hs hf hF h₁ h₂ h₃ h₄ hw₁ hw₂ hw₃ hw₄ fun fv s₃ hs₃ hf₃ h₂' h₄' hc => ?_
    rw [step_iff_run]
    intro x s' hr
    obtain ⟨o, s₄, hr₄, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₄, hx₄, -⟩ := lazy_run (binderPairH?_spec (lam := lam) hs₃ h₂' h₄') hr₄
    obtain ⟨hs', hx', hv⟩ := lazy_run (lazy_bindersLeaf hk hs₄ (decodeList_ext hx₄ hf₃)
      (decodeE_ext hx₄ h₂') (decodeE_ext hx₄ h₄')
      (wscoped_open_binder hi₃ hi₂ rfl) (wscoped_open_binder hi₃ hi₄ rfl)) hr
    exact ⟨hs', hx₄.trans hx', by rw [defeqBinders.eq_def]; dsimp only; rw [hc]; exact hv⟩
  | succ n ih =>
    intro d fvs FVS t₁ y₁ t₂ y₂ T₁ Y₁ T₂ Y₂ s₀ hs hf hF h₁ h₂ h₃ h₄ hw₁ hw₂ hw₃ hw₄
    have hi₂ : Expr.WScoped d (Y₁.instantiateList FVS 1) := Expr.WScoped.instantiateList hF 1 hw₂
    have hi₃ : Expr.WScoped d (T₂.instantiateList FVS) := Expr.WScoped.instantiateList hF 0 hw₃
    have hi₄ : Expr.WScoped d (Y₂.instantiateList FVS 1) := Expr.WScoped.instantiateList hF 1 hw₄
    rw [lazy_defeqBindersH_succ]
    refine go hs hf hF h₁ h₂ h₃ h₄ hw₁ hw₂ hw₃ hw₄ fun fv s₃ hs₃ hf₃ h₂' h₄' hc => ?_
    rw [step_iff_run]
    intro x s' hr
    obtain ⟨o, s₄, hr₄, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₄, hx₄, hbp⟩ := lazy_run (binderPairH?_spec (lam := lam) hs₃ h₂' h₄') hr₄
    cases o with
    | none =>
      cases hbE : Expr.binderPair? lam Y₁ Y₂ with
      | some q => rw [hbE] at hbp; exact hbp.elim
      | none =>
        simp only at hr
        obtain ⟨hs', hx', hv⟩ := lazy_run (lazy_bindersLeaf hk hs₄ (decodeList_ext hx₄ hf₃)
          (decodeE_ext hx₄ h₂') (decodeE_ext hx₄ h₄')
          (wscoped_open_binder hi₃ hi₂ rfl) (wscoped_open_binder hi₃ hi₄ rfl)) hr
        exact ⟨hs', hx₄.trans hx', by rw [defeqBinders.eq_def]; dsimp only; rw [hc]; simp only [hbE]; exact hv⟩
    | some q =>
      obtain ⟨t₁', y₁', t₂', y₂'⟩ := q
      cases hbE : Expr.binderPair? lam Y₁ Y₂ with
      | none => rw [hbE] at hbp; exact hbp.elim
      | some Q =>
        obtain ⟨T₁', Y₁', T₂', Y₂'⟩ := Q
        rw [hbE] at hbp
        obtain ⟨d₁, d₂, d₃, d₄⟩ := hbp
        obtain ⟨rfl, rfl⟩ := Expr.binderPair?_some hbE
        rw [lazy_wscoped_binderOf] at hw₂ hw₄
        simp only at hr
        obtain ⟨hs', hx', hv⟩ := lazy_run (ih hs₄ (decodeList_ext hx₄ hf₃) (fun x hx => by
            rcases List.mem_cons.1 hx with rfl | hx
            · rw [Expr.WScoped]; exact ⟨Nat.lt_succ_self d, hi₃⟩
            · exact (hF x hx).mono (Nat.le_succ d)) d₁ d₂ d₃ d₄
          (hw₂.1.mono (Nat.le_succ d)) (hw₂.2.mono (Nat.le_succ d)) (hw₄.1.mono (Nat.le_succ d)) (hw₄.2.mono (Nat.le_succ d))) hr
        exact ⟨hs', hx₄.trans hx', by rw [defeqBinders.eq_def]; dsimp only; rw [hc]; simp only [hbE]; exact hv⟩

theorem defeqBindersH_spec (hk : KnotSpec P env fe eager k) (henv : EnvWF env) (fuel : Nat) {lam : Bool} {d : Nat}
    {t₁ y₁ t₂ y₂ : H} {T₁ Y₁ T₂ Y₂ : Expr} (hs : KOKL P env fe s₀)
    (h₁ : s₀.store.decodeE t₁ = some T₁) (h₂ : s₀.store.decodeE y₁ = some Y₁)
    (h₃ : s₀.store.decodeE t₂ = some T₂) (h₄ : s₀.store.decodeE y₂ = some Y₂)
    (hw₁ : Expr.WScoped d T₁) (hw₂ : Expr.WScoped d Y₁) (hw₃ : Expr.WScoped d T₂)
    (hw₄ : Expr.WScoped d Y₂) :
    Step P env fe s₀ (defeqBindersH k lam fuel d #[] t₁ y₁ t₂ y₂)
      (fun x _ => defeqBinders .verified (R eager env) lam fuel d [] T₁ Y₁ T₂ Y₂ = .ok x) :=
  lazy_binders hk henv lam fuel hs (by simp [Store.decodeList]) (fun x hx => nomatch hx) h₁ h₂ h₃ h₄ hw₁ hw₂ hw₃ hw₄

/-! ## The quick test -/

theorem lazy_natVal_beq (n₁ n₂ : Nat) : (Literal.natVal n₁ == Literal.natVal n₂) = (n₁ == n₂) :=
  Bool.eq_iff_iff.mpr (by simp)

/-- Two literal nodes over bytes hold the same literal exactly where their words are equal. -/
theorem lazy_lit_beq {st : Store} (hwf : st.WF) {a b : H} {w₁ w₂ : Nat} {l₁ l₂ : Literal}
    (hva : st.viewE? a = some (.strLit w₁)) (hvb : st.viewE? b = some (.strLit w₂))
    (h₁ : st.decodeE a = some (.lit l₁)) (h₂ : st.decodeE b = some (.lit l₂)) :
    (l₁ == l₂) = (w₁ == w₂) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl
    obtain rfl := decodeE_inj hwf h₁ h₂
    rw [hva] at hvb; exact NodeE.strLit.inj (Option.some.inj hvb)
  · rintro rfl
    obtain rfl := viewE_inj hwf hva hvb
    rw [h₁] at h₂; exact Expr.lit.inj (Option.some.inj h₂)

/-- A literal over bytes is no numeral. -/
theorem lazy_nat_lit {n : Nat} {l : Literal} (h : ∀ n, l ≠ .natVal n) :
    (Literal.natVal n == l) = false ∧ (l == Literal.natVal n) = false :=
  ⟨beq_eq_false_iff_ne.mpr fun e => h n e.symm, beq_eq_false_iff_ne.mpr (h n)⟩

theorem quickDefEqH_spec (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} {a b : H} {A B : Expr}
    (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (quickDefEqH k d a b)
      (fun x _ => quickDefEq .verified (R eager env) d A B = .ok x) := by
  rw [step_iff_run]
  intro x s' hr
  have hAB := beq_decodeE hs.wf ha hb
  unfold quickDefEqH at hr
  by_cases hab : (a == b) = true
  · simp only [hab, ite_true] at hr
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
    refine ⟨hs, Store.Ext.refl _, ?_⟩
    simp only [quickDefEq, hAB, hab, ite_true]; rfl
  · simp only [hab, Bool.false_eq_true, ite_false] at hr
    have hab' : (A == B) = false := by rw [hAB]; simpa using hab
    obtain ⟨va, s₁, hr₁, hrA⟩ := RM.bind_ok.mp hr
    obtain ⟨hva, hs₁⟩ := viewE_ok.mp hr₁
    rw [hs₁] at hrA
    obtain ⟨vb, s₂, hr₂, hrB⟩ := RM.bind_ok.mp hrA
    obtain ⟨hvb, hs₂⟩ := viewE_ok.mp hr₂
    rw [hs₂] at hrB
    clear hr hrA hr₁ hr₂ hs₁ hs₂
    have hr := hrB
    clear hrB
    have hA := decodeE_of_view hs.wf hva
    have hB := decodeE_of_view hs.wf hvb
    rw [ha] at hA; rw [hb] at hB
    have hLA : ∀ w, va = .strLit w → ∃ l, A = .lit l ∧ ∀ n, l ≠ .natVal n := by
      rintro w rfl
      obtain ⟨l, hl, hn⟩ := decodeE_strLit_lit hs.wf hva
      rw [ha] at hl; exact ⟨l, Option.some.inj hl, hn⟩
    have hLB : ∀ w, vb = .strLit w → ∃ l, B = .lit l ∧ ∀ n, l ≠ .natVal n := by
      rintro w rfl
      obtain ⟨l, hl, hn⟩ := decodeE_strLit_lit hs.wf hvb
      rw [hb] at hl; exact ⟨l, Option.some.inj hl, hn⟩
    simp only [quickDefEq, hab', Bool.false_eq_true, ite_false]
    rcases va with _ | _ | u | _ | _ | ⟨t₁, y₁⟩ | ⟨t₁, y₁⟩ | _ | n₁ | s₁ | _ <;>
    rcases vb with _ | _ | v | _ | _ | ⟨t₂, y₂⟩ | ⟨t₂, y₂⟩ | _ | n₂ | s₂ | _ <;>
    simp only at hA hB hr
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
         refine ⟨hs, Store.Ext.refl _, ?_⟩
         (first
           | obtain ⟨_, _, _, _, rfl⟩ := opt2_eq_some.mp hA.symm
           | obtain ⟨_, _, _, _, _, _, rfl⟩ := opt3_eq_some.mp hA.symm
           | obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hA.symm
           | obtain rfl := Option.some.inj hA
           | obtain ⟨_, rfl, hna⟩ := hLA _ rfl)
         (first
           | obtain ⟨_, _, _, _, rfl⟩ := opt2_eq_some.mp hB.symm
           | obtain ⟨_, _, _, _, _, _, rfl⟩ := opt3_eq_some.mp hB.symm
           | obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hB.symm
           | obtain rfl := Option.some.inj hB
           | obtain ⟨_, rfl, hnb⟩ := hLB _ rfl)
         first
           | rfl
           | (simp only [(lazy_nat_lit hna).2]; rfl)
           | (simp only [(lazy_nat_lit hnb).1]; rfl))
      | skip
    all_goals first
      | (obtain ⟨lu, hlu, rfl⟩ := Option.map_eq_some_iff.mp hA.symm
         obtain ⟨lv, hlv, rfl⟩ := Option.map_eq_some_iff.mp hB.symm
         obtain ⟨r, s₃, hr₃, hr⟩ := RM.bind_ok.mp hr
         obtain ⟨hs₃, hst, rfl⟩ := isEquivLH_specL hs hlu hlv hr₃
         obtain ⟨o, s₄, h₄, hr⟩ := RM.bind_ok.mp hr
         obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp h₄
         obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
         exact ⟨hs₃, hst.ext, rfl⟩)
      | skip
    all_goals first
      | (obtain rfl := Option.some.inj hA
         obtain rfl := Option.some.inj hB
         obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
         exact ⟨hs, Store.Ext.refl _, by (try simp only); rw [lazy_natVal_beq]; rfl⟩)
      | (obtain ⟨l₁, rfl, -⟩ := hLA _ rfl
         obtain ⟨l₂, rfl, -⟩ := hLB _ rfl
         obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
         exact ⟨hs, Store.Ext.refl _, by (try simp only); rw [lazy_lit_beq hs.wf hva hvb ha hb]; rfl⟩)
      | skip
    all_goals
      obtain ⟨T₁, Y₁, h₁, h₂, rfl⟩ := opt2_eq_some.mp hA.symm
      obtain ⟨T₂, Y₂, h₃, h₄, rfl⟩ := opt2_eq_some.mp hB.symm
      obtain ⟨o, s₃, hr₃, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
      have hwa' : Expr.WScoped d T₁ ∧ Expr.WScoped d Y₁ := by simpa [Expr.WScoped] using hwa
      have hwb' : Expr.WScoped d T₂ ∧ Expr.WScoped d Y₂ := by simpa [Expr.WScoped] using hwb
      obtain ⟨hs₃, hx₃, hv⟩ := lazy_run (defeqBindersH_spec hk henv bindersFuel hs h₁ h₂ h₃ h₄
        hwa'.1 hwa'.2 hwb'.1 hwb'.2) hr₃
      exact ⟨hs₃, hx₃, by (try simp only); rw [hv]; rfl⟩

theorem defeqOffsetH_spec (hk : KnotSpec P env fe eager k) {d : Nat} {a b : H} {A B : Expr}
    (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (defeqOffsetH k fe d a b)
      (fun x _ => defeqOffset (R eager env) d A B = .ok x) := by
  rw [step_iff_run]
  intro x s' hr
  simp only [defeqOffsetH] at hr
  obtain ⟨z₁, s₁, hr₁, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₁, hx₁, rfl⟩ := lazy_run (isNatZeroH_spec hs ha) hr₁
  have hb₁ := decodeE_ext hx₁ hb
  obtain ⟨z₂, s₂, hr₂, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₂, hx₂, rfl⟩ := lazy_run (isNatZeroH_spec hs₁ hb₁) hr₂
  have ha₂ := decodeE_ext (hx₁.trans hx₂) ha
  have hb₂ := decodeE_ext hx₂ hb₁
  by_cases hz : (A.isNatZero && B.isNatZero) = true
  · simp only [hz, ite_true] at hr
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
    exact ⟨hs₂, hx₁.trans hx₂, by simp [defeqOffset, hz, pure, Except.pure]⟩
  simp only [hz, Bool.false_eq_true, ite_false] at hr
  obtain ⟨l₁, s₃, hr₃, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₃, hx₃, rfl⟩ := lazy_run (isLitH_spec hs₂ ha₂) hr₃
  obtain ⟨l₂, s₄, hr₄, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₄, hx₄, rfl⟩ := lazy_run (isLitH_spec hs₃ (decodeE_ext hx₃ hb₂)) hr₄
  have hx₂₄ := hx₃.trans hx₄
  by_cases hl : (A.isLit && B.isLit) = true
  · simp only [hl, ite_true] at hr
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
    exact ⟨hs₄, (hx₁.trans hx₂).trans hx₂₄, by simp [defeqOffset, hz, hl, pure, Except.pure]⟩
  simp only [hl, Bool.false_eq_true, ite_false] at hr
  obtain ⟨o₁, s₅, hr₅, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₅, hx₅, ho₁⟩ := lazy_run (natPredH?_spec hs₄ (decodeE_ext hx₂₄ ha₂) hwa) hr₅
  obtain ⟨o₂, s₆, hr₆, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₆, hx₆, ho₂⟩ :=
    lazy_run (natPredH?_spec hs₅ (decodeE_ext (hx₂₄.trans hx₅) hb₂) hwb) hr₆
  have hx₀₆ : s₀.store.Ext s₆.store := (hx₁.trans hx₂).trans (hx₂₄.trans (hx₅.trans hx₆))
  cases o₁ with
  | none =>
    simp only [OptSim] at ho₁
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
    exact ⟨hs₆, hx₀₆, by simp [defeqOffset, hz, hl, ho₁, pure, Except.pure]⟩
  | some x₁ =>
    obtain ⟨X₁, hX₁, hp₁, hwX₁⟩ := ho₁
    cases o₂ with
    | none =>
      simp only [OptSim] at ho₂
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
      exact ⟨hs₆, hx₀₆, by simp [defeqOffset, hz, hl, hp₁, ho₂, pure, Except.pure]⟩
    | some x₂ =>
      obtain ⟨X₂, hX₂, hp₂, hwX₂⟩ := ho₂
      simp only at hr
      obtain ⟨c, s₇, hr₇, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨hs₇, hx₇, hv⟩ := lazy_defeq_run hk hs₆ (decodeE_ext hx₆ hX₁) hX₂ hwX₁ hwX₂ hr₇
      have hpure : (R eager env).defeq d X₁ X₂ = .ok c := hv
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
      exact ⟨hs₇, hx₀₆.trans hx₇, by
        simp [defeqOffset, hz, hl, hp₁, hp₂, hpure, bind, Except.bind, pure, Except.pure]⟩

theorem tryUnfoldProjAppH_spec (hk : KnotSpec P env fe eager k) {d : Nat} {e : H} {E : Expr}
    (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) (hw : Expr.WScoped d E) :
    Step P env fe s₀ (tryUnfoldProjAppH k d e) (fun o st =>
      ∃ o', tryUnfoldProjApp (R eager env) d E = .ok o' ∧ OptSim d st o o') := by
  rw [step_iff_run]
  intro o s' hr
  simp only [tryUnfoldProjAppH] at hr
  obtain ⟨c₁, s₁, hr₁, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₁, hx₁, rfl⟩ := lazy_run (headIsProjH_spec hs he) hr₁
  cases hp : E.headIsProj with
  | false =>
    simp only [hp, Bool.false_eq_true, ite_false] at hr
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
    exact ⟨hs₁, hx₁, none, by simp [tryUnfoldProjApp, hp, pure, Except.pure], rfl⟩
  | true =>
    simp only [hp, ite_true] at hr
    obtain ⟨e', s₂, hr₂, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₂, hx₂, V, hv, hwv, hV⟩ :=
      lazy_whnfCore_run hk false hs₁ (decodeE_ext hx₁ he) hw hr₂
    have hpure : (R eager env).whnfCore false d E = .ok V := hV
    have hbeq := beq_decodeE hs₂.wf hv (decodeE_ext (hx₁.trans hx₂) he)
    cases hb : (e' == e) with
    | true =>
      simp only [hb, ite_true] at hr
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
      refine ⟨hs₂, hx₁.trans hx₂, none, ?_, rfl⟩
      rw [hb] at hbeq
      simp [tryUnfoldProjApp, hp, hpure, hbeq, bind, Except.bind, pure, Except.pure]
    | false =>
      simp only [hb, Bool.false_eq_true, ite_false] at hr
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
      refine ⟨hs₂, hx₁.trans hx₂, some V, ?_, V, hv, rfl, hwv⟩
      rw [hb] at hbeq
      simp [tryUnfoldProjApp, hp, hpure, hbeq, bind, Except.bind, pure, Except.pure]

theorem deltaQuickH_spec (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} {a b : H} {A B : Expr}
    (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (deltaQuickH k d a b) (fun x st =>
      ∃ v, deltaQuick .verified (R eager env) d A B = .ok v ∧ DeltaSim d st x v) := by
  rw [step_iff_run]
  intro x s' hr
  simp only [deltaQuickH] at hr
  obtain ⟨c₁, s₁, hr₁, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₁, hx₁, hq₁⟩ := lazy_run (quickDefEqH_spec hk henv hs ha hb hwa hwb) hr₁
  rcases c₁ with _ | _ | _ <;> simp only at hr <;> obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
  · exact ⟨hs₁, hx₁, .cont A B, by simp [deltaQuick, hq₁, bind, Except.bind, pure, Except.pure],
      A, B, decodeE_ext hx₁ ha, decodeE_ext hx₁ hb, rfl, hwa, hwb⟩
  · exact ⟨hs₁, hx₁, .diff, by simp [deltaQuick, hq₁, bind, Except.bind, pure, Except.pure], rfl⟩
  · exact ⟨hs₁, hx₁, .eq, by simp [deltaQuick, hq₁, bind, Except.bind, pure, Except.pure], rfl⟩

/-- After an unfold of the left side: the cheap whnfCore, then the quick test. -/
theorem lazy_wqL (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} {a₂ b : H} {A₂ B : Expr}
    (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a₂ = some A₂) (hb : s₀.store.decodeE b = some B)
    (hwa : Expr.WScoped d A₂) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (do let a₃ ← k.whnfCore true d a₂; deltaQuickH k d a₃ b) (fun x st =>
      ∃ v, (do let a₃ ← (R eager env).whnfCore true d A₂; deltaQuick .verified (R eager env) d a₃ B)
        = .ok v ∧ DeltaSim d st x v) := by
  rw [step_iff_run]
  intro x s' hr
  obtain ⟨a₃, s₁, hr₁, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₁, hx₁, V, hv, hwv, hV⟩ := lazy_whnfCore_run hk true hs ha hwa hr₁
  have hpure : (R eager env).whnfCore true d A₂ = .ok V := hV
  obtain ⟨hs', hx', w, hw, hsim⟩ := lazy_run (deltaQuickH_spec hk henv hs₁ hv (decodeE_ext hx₁ hb) hwv hwb) hr
  exact ⟨hs', hx₁.trans hx', w, by rw [hpure]; exact hw, hsim⟩

/-- After an unfold of the right side. -/
theorem lazy_wqR (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} {a b₂ : H} {A B₂ : Expr}
    (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b₂ = some B₂)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B₂) :
    Step P env fe s₀ (do let b₃ ← k.whnfCore true d b₂; deltaQuickH k d a b₃) (fun x st =>
      ∃ v, (do let b₃ ← (R eager env).whnfCore true d B₂; deltaQuick .verified (R eager env) d A b₃)
        = .ok v ∧ DeltaSim d st x v) := by
  rw [step_iff_run]
  intro x s' hr
  obtain ⟨b₃, s₁, hr₁, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₁, hx₁, V, hv, hwv, hV⟩ := lazy_whnfCore_run hk true hs hb hwb hr₁
  have hpure : (R eager env).whnfCore true d B₂ = .ok V := hV
  obtain ⟨hs', hx', w, hw, hsim⟩ := lazy_run (deltaQuickH_spec hk henv hs₁ (decodeE_ext hx₁ ha) hv hwa hwv) hr
  exact ⟨hs', hx₁.trans hx', w, by rw [hpure]; exact hw, hsim⟩

/-- After unfolding both sides. -/
theorem lazy_wqLR (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} {a₂ b₂ : H} {A₂ B₂ : Expr}
    (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a₂ = some A₂) (hb : s₀.store.decodeE b₂ = some B₂)
    (hwa : Expr.WScoped d A₂) (hwb : Expr.WScoped d B₂) :
    Step P env fe s₀ (do
        let a₃ ← k.whnfCore true d a₂
        let b₃ ← k.whnfCore true d b₂
        deltaQuickH k d a₃ b₃) (fun x st =>
      ∃ v, (do
        let a₃ ← (R eager env).whnfCore true d A₂
        let b₃ ← (R eager env).whnfCore true d B₂
        deltaQuick .verified (R eager env) d a₃ b₃) = .ok v ∧ DeltaSim d st x v) := by
  rw [step_iff_run]
  intro x s' hr
  obtain ⟨a₃, s₁, hr₁, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₁, hx₁, V, hv, hwv, hV⟩ := lazy_whnfCore_run hk true hs ha hwa hr₁
  have hp₁ : (R eager env).whnfCore true d A₂ = .ok V := hV
  obtain ⟨b₃, s₂, hr₂, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₂, hx₂, W, hw, hww, hW⟩ := lazy_whnfCore_run hk true hs₁ (decodeE_ext hx₁ hb) hwb hr₂
  have hp₂ : (R eager env).whnfCore true d B₂ = .ok W := hW
  obtain ⟨hs', hx', u, hu, hsim⟩ := lazy_run (deltaQuickH_spec hk henv hs₂ (decodeE_ext hx₂ hv) hw hwv hww) hr
  exact ⟨hs', hx₁.trans (hx₂.trans hx'), u, by rw [hp₁]; simp only [bind, Except.bind]; rw [hp₂]; exact hu, hsim⟩

theorem lazyDeltaStepH_spec (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} {a b : H}
    {A B : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hb : s₀.store.decodeE b = some B) (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (lazyDeltaStepH eager k fe d a b) (fun x st =>
      ∃ v, lazyDeltaStep .verified (R eager env) env d A B = .ok v ∧ DeltaSim d st x v) := by
  rw [step_iff_run]
  intro x s' hr
  simp only [lazyDeltaStepH] at hr
  obtain ⟨u₁, s₁, hr₁, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₁, hx₁, rfl⟩ := lazy_run (unfoldableHeadH_spec hs ha) hr₁
  obtain ⟨u₂, s₂, hr₂, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₂, hx₂, rfl⟩ := lazy_run (unfoldableHeadH_spec hs₁ (decodeE_ext hx₁ hb)) hr₂
  have ha₂ := decodeE_ext (hx₁.trans hx₂) ha
  have hb₂ := decodeE_ext (hx₁.trans hx₂) hb
  have hx₀₂ := hx₁.trans hx₂
  cases hUA : unfoldableHead env A <;> cases hUB : unfoldableHead env B <;>
    simp only [hUA, hUB] at hr
  ·
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
    exact ⟨hs₂, hx₀₂, .unknown, by simp [lazyDeltaStep, hUA, hUB, pure, Except.pure], rfl⟩
  ·
    obtain ⟨oe, se, hre, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hse, hxe, hoe⟩ := Red.strOfListExpandH_runs henv hs₂ ha₂ hb₂ oe se hre
    have hae := decodeE_ext hxe ha₂
    have hbe := decodeE_ext hxe hb₂
    cases hE : strOfListExpand env A B with
    | some A₂ =>
      cases oe with
      | none => rw [hE] at hoe; exact hoe.elim
      | some a₂ =>
        rw [hE] at hoe
        simp only at hr
        obtain ⟨hs', hx', v, hv, hsim⟩ :=
          lazy_run (deltaQuickH_spec hk henv hse hoe hbe (strOfListExpand_WScoped hE) hwb) hr
        exact ⟨hs', hx₀₂.trans (hxe.trans hx'), v, by
          simp only [lazyDeltaStep, hUA, hUB, hE]; exact hv, hsim⟩
    | none =>
    cases oe with
    | some a₂ => rw [hE] at hoe; exact hoe.elim
    | none =>
    simp only at hr
    replace hs₂ := hse
    replace hx₀₂ := hx₀₂.trans hxe
    clear hre hoe
    replace ha₂ := hae
    replace hb₂ := hbe
    obtain ⟨o, s₃, hr₃, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₃, hx₃, o', ho', hoo⟩ := lazy_run (tryUnfoldProjAppH_spec hk hs₂ ha₂ hwa) hr₃
    have ha₃ := decodeE_ext hx₃ ha₂
    have hb₃ := decodeE_ext hx₃ hb₂
    cases o with
    | some a₂ =>
      obtain ⟨A₂, hA₂, rfl, hwA₂⟩ := hoo
      simp only at hr
      obtain ⟨hs', hx', v, hv, hsim⟩ := lazy_run (deltaQuickH_spec hk henv hs₃ hA₂ hb₃ hwA₂ hwb) hr
      exact ⟨hs', hx₀₂.trans (hx₃.trans hx'), v, by
        simp only [lazyDeltaStep, hUA, hUB, hE, ho', bind, Except.bind]; exact hv, hsim⟩
    | none =>
      simp only [OptSim] at hoo
      subst hoo
      simp only at hr
      obtain ⟨o₂, s₄, hr₄, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨hs₄, hx₄, hu⟩ := lazy_run (unfoldDefinitionH_spec henv hs₃ hb₃ hwb) hr₄
      cases o₂ with
      | none =>
        simp only [OptSim] at hu
        simp only at hr
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨hs₄, hx₀₂.trans (hx₃.trans hx₄), .unknown, by
          simp [lazyDeltaStep, hUA, hUB, hE, ho', hu, bind, Except.bind, pure, Except.pure], rfl⟩
      | some b₂ =>
        obtain ⟨B₂, hB₂, hu', hwB₂⟩ := hu
        simp only at hr
        obtain ⟨hs', hx', v, hv, hsim⟩ :=
          lazy_run (lazy_wqR hk henv hs₄ (decodeE_ext hx₄ ha₃) hB₂ hwa hwB₂) hr
        exact ⟨hs', hx₀₂.trans (hx₃.trans (hx₄.trans hx')), v, by
          simp only [lazyDeltaStep, hUA, hUB, hE, ho', hu', bind, Except.bind]; exact hv, hsim⟩
  ·
    obtain ⟨oe, se, hre, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hse, hxe, hoe⟩ := Red.strOfListExpandH_runs henv hs₂ hb₂ ha₂ oe se hre
    have hae := decodeE_ext hxe ha₂
    have hbe := decodeE_ext hxe hb₂
    cases hE : strOfListExpand env B A with
    | some B₂ =>
      cases oe with
      | none => rw [hE] at hoe; exact hoe.elim
      | some b₂ =>
        rw [hE] at hoe
        simp only at hr
        obtain ⟨hs', hx', v, hv, hsim⟩ :=
          lazy_run (deltaQuickH_spec hk henv hse hae hoe hwa (strOfListExpand_WScoped hE)) hr
        exact ⟨hs', hx₀₂.trans (hxe.trans hx'), v, by
          simp only [lazyDeltaStep, hUA, hUB, hE]; exact hv, hsim⟩
    | none =>
    cases oe with
    | some b₂ => rw [hE] at hoe; exact hoe.elim
    | none =>
    simp only at hr
    replace hs₂ := hse
    replace hx₀₂ := hx₀₂.trans hxe
    clear hre hoe
    replace ha₂ := hae
    replace hb₂ := hbe
    obtain ⟨o, s₃, hr₃, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₃, hx₃, o', ho', hoo⟩ := lazy_run (tryUnfoldProjAppH_spec hk hs₂ hb₂ hwb) hr₃
    have ha₃ := decodeE_ext hx₃ ha₂
    have hb₃ := decodeE_ext hx₃ hb₂
    cases o with
    | some b₂ =>
      obtain ⟨B₂, hB₂, rfl, hwB₂⟩ := hoo
      simp only at hr
      obtain ⟨hs', hx', v, hv, hsim⟩ := lazy_run (deltaQuickH_spec hk henv hs₃ ha₃ hB₂ hwa hwB₂) hr
      exact ⟨hs', hx₀₂.trans (hx₃.trans hx'), v, by
        simp only [lazyDeltaStep, hUA, hUB, hE, ho', bind, Except.bind]; exact hv, hsim⟩
    | none =>
      simp only [OptSim] at hoo
      subst hoo
      simp only at hr
      obtain ⟨o₂, s₄, hr₄, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨hs₄, hx₄, hu⟩ := lazy_run (unfoldDefinitionH_spec henv hs₃ ha₃ hwa) hr₄
      cases o₂ with
      | none =>
        simp only [OptSim] at hu
        simp only at hr
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨hs₄, hx₀₂.trans (hx₃.trans hx₄), .unknown, by
          simp [lazyDeltaStep, hUA, hUB, hE, ho', hu, bind, Except.bind, pure, Except.pure], rfl⟩
      | some a₂ =>
        obtain ⟨A₂, hA₂, hu', hwA₂⟩ := hu
        simp only at hr
        obtain ⟨hs', hx', v, hv, hsim⟩ :=
          lazy_run (lazy_wqL hk henv hs₄ hA₂ (decodeE_ext hx₄ hb₃) hwA₂ hwb) hr
        exact ⟨hs', hx₀₂.trans (hx₃.trans (hx₄.trans hx')), v, by
          simp only [lazyDeltaStep, hUA, hUB, hE, ho', hu', bind, Except.bind]; exact hv, hsim⟩
  ·
    obtain ⟨g₁, s₃, hr₃, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₃, hx₃, rfl⟩ := lazy_run (headHintH_spec hs₂ ha₂) hr₃
    obtain ⟨g₂, s₄, hr₄, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₄, hx₄, rfl⟩ := lazy_run (headHintH_spec hs₃ (decodeE_ext hx₃ hb₂)) hr₄
    have hx₀₄ := hx₀₂.trans (hx₃.trans hx₄)
    have ha₄ := decodeE_ext hx₀₄ ha
    have hb₄ := decodeE_ext hx₀₄ hb
    by_cases hlt₁ : (headHint env B).lt (headHint env A) = true
    ·
      simp only [hlt₁, ite_true] at hr
      obtain ⟨o, s₅, hr₅, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨hs₅, hx₅, hu⟩ := lazy_run (unfoldDefinitionH_spec henv hs₄ ha₄ hwa) hr₅
      cases o with
      | none =>
        simp only [OptSim] at hu
        simp only at hr
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨hs₅, hx₀₄.trans hx₅, .unknown, by
          simp [lazyDeltaStep, hUA, hUB, hlt₁, hu, pure, Except.pure], rfl⟩
      | some a₂ =>
        obtain ⟨A₂, hA₂, hu', hwA₂⟩ := hu
        simp only at hr
        obtain ⟨hs', hx', v, hv, hsim⟩ :=
          lazy_run (lazy_wqL hk henv hs₅ hA₂ (decodeE_ext hx₅ hb₄) hwA₂ hwb) hr
        exact ⟨hs', hx₀₄.trans (hx₅.trans hx'), v, by
          simp only [lazyDeltaStep, hUA, hUB, hlt₁, hu', ite_true]; exact hv, hsim⟩
    simp only [hlt₁, Bool.false_eq_true, ite_false] at hr
    by_cases hlt₂ : (headHint env A).lt (headHint env B) = true
    ·
      simp only [hlt₂, ite_true] at hr
      obtain ⟨o, s₅, hr₅, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨hs₅, hx₅, hu⟩ := lazy_run (unfoldDefinitionH_spec henv hs₄ hb₄ hwb) hr₅
      cases o with
      | none =>
        simp only [OptSim] at hu
        simp only at hr
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨hs₅, hx₀₄.trans hx₅, .unknown, by
          simp [lazyDeltaStep, hUA, hUB, hlt₁, hlt₂, hu, pure, Except.pure], rfl⟩
      | some b₂ =>
        obtain ⟨B₂, hB₂, hu', hwB₂⟩ := hu
        simp only at hr
        obtain ⟨hs', hx', v, hv, hsim⟩ :=
          lazy_run (lazy_wqR hk henv hs₅ (decodeE_ext hx₅ ha₄) hB₂ hwa hwB₂) hr
        exact ⟨hs', hx₀₄.trans (hx₅.trans hx'), v, by
          simp only [lazyDeltaStep, hUA, hUB, hlt₁, hlt₂, hu', ite_true, Bool.false_eq_true,
            ite_false]; exact hv, hsim⟩
    simp only [hlt₂, Bool.false_eq_true, ite_false] at hr
    obtain ⟨sm, s₅, hr₅, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₅, hx₅, rfl⟩ := lazy_run (sameConstHeadsH_spec hs₄ ha₄ hb₄) hr₅
    have ha₅ := decodeE_ext hx₅ ha₄
    have hb₅ := decodeE_ext hx₅ hb₄
    obtain ⟨c, s₆, hr₆, hr⟩ := RM.bind_ok.mp hr
    have hc : KOKL P env fe s₆ ∧ s₅.store.Ext s₆.store ∧
        (if ((headHint env A).sameRegular (headHint env B) && sameConstHeads A B) = true then
          defeqSpine (R eager env) env d A B else pure false) = .ok c := by
      by_cases hcond : ((headHint env A).sameRegular (headHint env B) && sameConstHeads A B) = true
      · simp only [hcond, ite_true] at hr₆ ⊢
        exact lazy_run (defeqSpineH_spec hk hs₅ ha₅ hb₅ hwa hwb) hr₆
      · simp only [hcond, Bool.false_eq_true, ite_false] at hr₆ ⊢
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr₆
        exact ⟨hs₅, Store.Ext.refl _, rfl⟩
    obtain ⟨hs₆, hx₆, hcv⟩ := hc
    have hx₀₆ := hx₀₄.trans (hx₅.trans hx₆)
    cases c with
    | true =>
      simp only [ite_true] at hr
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
      exact ⟨hs₆, hx₀₆, .eq, by
        simp only [lazyDeltaStep, hUA, hUB, hlt₁, hlt₂, Bool.false_eq_true, ite_false]
        rw [hcv]; rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hr
      obtain ⟨o₁, s₇, hr₇, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨hs₇, hx₇, hu₁⟩ := lazy_run (unfoldDefinitionH_spec henv hs₆ (decodeE_ext hx₆ ha₅) hwa) hr₇
      obtain ⟨o₂, s₈, hr₈, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨hs₈, hx₈, hu₂⟩ :=
        lazy_run (unfoldDefinitionH_spec henv hs₇ (decodeE_ext (hx₆.trans hx₇) hb₅) hwb) hr₈
      have hx₀₈ := hx₀₆.trans (hx₇.trans hx₈)
      have hpre : lazyDeltaStep .verified (R eager env) env d A B =
          (match unfoldDefinition env A, unfoldDefinition env B with
            | some a₂, some b₂ => do
              let a₃ ← (R eager env).whnfCore true d a₂
              let b₃ ← (R eager env).whnfCore true d b₂
              deltaQuick .verified (R eager env) d a₃ b₃
            | _, _ => pure DeltaStep.unknown) := by
        simp only [lazyDeltaStep, hUA, hUB, hlt₁, hlt₂, Bool.false_eq_true, ite_false]
        rw [hcv]; rfl
      cases o₁ with
      | none =>
        simp only [OptSim] at hu₁
        simp only at hr
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨hs₈, hx₀₈, .unknown, by rw [hpre, hu₁]; rfl, rfl⟩
      | some a₂ =>
        obtain ⟨A₂, hA₂, hu₁', hwA₂⟩ := hu₁
        cases o₂ with
        | none =>
          simp only [OptSim] at hu₂
          simp only at hr
          obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
          exact ⟨hs₈, hx₀₈, .unknown, by rw [hpre, hu₁', hu₂]; rfl, rfl⟩
        | some b₂ =>
          obtain ⟨B₂, hB₂, hu₂', hwB₂⟩ := hu₂
          simp only at hr
          obtain ⟨hs', hx', v, hv, hsim⟩ :=
            lazy_run (lazy_wqLR hk henv hs₈ (decodeE_ext hx₈ hA₂) hB₂ hwA₂ hwB₂) hr
          exact ⟨hs', hx₀₈.trans hx', v, by rw [hpre, hu₁', hu₂']; exact hv, hsim⟩

theorem lazy_hasFvarH_ok {h : H} {s s' : RState} {r : Bool} :
    hasFvarH h s = .ok (r, s') ↔ r = s.store.hasFV h ∧ s' = s := by
  unfold M3c.hasFvarH; rm_simp [eq_comm]

/-- The guarded Nat fold of one side (CoreC's `if fold then reduceNat … else none`). -/
theorem lazy_foldNat (hk : KnotSpec P env fe eager k) (fold : Bool) {d : Nat} {e : H} {E : Expr}
    (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) (hw : Expr.WScoped d E) :
    Step P env fe s₀ (if fold = true then reduceNatH k fe d e else pure none) (fun o st =>
      ∃ o', (if fold = true then reduceNat (R eager env) env d E else pure none) = .ok o' ∧
        OptSim d st o o') := by
  cases fold with
  | true => simpa using reduceNatH_spec hk hs he hw
  | false =>
    rw [step_iff_run]
    intro o s' hr
    simp only [Bool.false_eq_true, ite_false] at hr ⊢
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
    exact ⟨hs, Store.Ext.refl _, none, rfl, rfl⟩

theorem lazyDeltaReductionH_spec (hk : KnotSpec P env fe eager k) (henv : EnvWF env) (n : Nat)
    {d : Nat} {a b : H} {A B : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hb : s₀.store.decodeE b = some B) (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (lazyDeltaReductionH eager k fe d n a b) (fun x st =>
      ∃ v, lazyDeltaReduction .verified eager (R eager env) env d n A B = .ok v ∧ LazySim d st x v) := by
  induction n generalizing s₀ a b A B with
  | zero =>
    rw [step_iff_run]
    intro x s' hr
    simp only [lazyDeltaReductionH] at hr
    exact absurd hr RM.throw_ok
  | succ n ih =>
    rw [step_iff_run]
    intro x s' hr
    simp only [lazyDeltaReductionH] at hr
    obtain ⟨o, s₁, hr₁, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₁, hx₁, hoff⟩ := lazy_run (defeqOffsetH_spec hk hs ha hb hwa hwb) hr₁
    have ha₁ := decodeE_ext hx₁ ha
    have hb₁ := decodeE_ext hx₁ hb
    cases o with
    | some v =>
      simp only at hr
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
      exact ⟨hs₁, hx₁, .verdict v, by simp only [lazyDeltaReduction, hoff]; rfl, rfl⟩
    | none =>
      simp only at hr
      obtain ⟨fa, s₂, hr₂, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨rfl, rfl⟩ := lazy_hasFvarH_ok.mp hr₂
      obtain ⟨fb, s₃, hr₃, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨rfl, rfl⟩ := lazy_hasFvarH_ok.mp hr₃
      rw [hasFV_spec hs₁.wf ha₁, hasFV_spec hs₁.wf hb₁] at hr
      obtain ⟨oa, s₄, hr₄, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨hs₄, hx₄, oa', hfa, hoa⟩ :=
        lazy_run (lazy_foldNat hk (eager || (!A.hasFvar && !B.hasFvar)) hs₁ ha₁ hwa) hr₄
      have ha₄ := decodeE_ext hx₄ ha₁
      have hb₄ := decodeE_ext hx₄ hb₁
      cases oa with
      | some a₂ =>
        obtain ⟨A₂, hA₂, rfl, hwA₂⟩ := hoa
        simp only at hr
        obtain ⟨c, s₅, hr₅, hr⟩ := RM.bind_ok.mp hr
        obtain ⟨hs₅, hx₅, hc⟩ := lazy_defeq_run hk hs₄ hA₂ hb₄ hwA₂ hwb hr₅
        have hpc : (R eager env).defeq d A₂ B = .ok c := hc
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨hs₅, hx₁.trans (hx₄.trans hx₅), .verdict c, by
          simp only [lazyDeltaReduction, hoff, hfa]
          simp only [bind, Except.bind, hpc, pure, Except.pure], rfl⟩
      | none =>
        simp only [OptSim] at hoa
        subst hoa
        simp only at hr
        obtain ⟨ob, s₅, hr₅, hr⟩ := RM.bind_ok.mp hr
        obtain ⟨hs₅, hx₅, ob', hfb, hob⟩ :=
          lazy_run (lazy_foldNat hk (eager || (!A.hasFvar && !B.hasFvar)) hs₄ hb₄ hwb) hr₅
        have ha₅ := decodeE_ext hx₅ ha₄
        have hb₅ := decodeE_ext hx₅ hb₄
        have hx₀₅ := hx₁.trans (hx₄.trans hx₅)
        cases ob with
        | some b₂ =>
          obtain ⟨B₂, hB₂, rfl, hwB₂⟩ := hob
          simp only at hr
          obtain ⟨c, s₆, hr₆, hr⟩ := RM.bind_ok.mp hr
          obtain ⟨hs₆, hx₆, hc⟩ := lazy_defeq_run hk hs₅ ha₅ hB₂ hwa hwB₂ hr₆
          have hpc : (R eager env).defeq d A B₂ = .ok c := hc
          obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
          exact ⟨hs₆, hx₀₅.trans hx₆, .verdict c, by
            simp only [lazyDeltaReduction, hoff, hfa, hfb]
            simp only [bind, Except.bind, hpc, pure, Except.pure], rfl⟩
        | none =>
          simp only [OptSim] at hob
          subst hob
          simp only at hr
          obtain ⟨st, s₆, hr₆, hr⟩ := RM.bind_ok.mp hr
          obtain ⟨hs₆, hx₆, w, hw, hsim⟩ :=
            lazy_run (lazyDeltaStepH_spec hk henv hs₅ ha₅ hb₅ hwa hwb) hr₆
          have hx₀₆ := hx₀₅.trans hx₆
          cases st with
          | cont a' b' =>
            obtain ⟨A', B', hA', hB', rfl, hwA', hwB'⟩ := hsim
            simp only at hr
            obtain ⟨hs', hx', u, hu, hsu⟩ := lazy_run (ih hs₆ hA' hB' hwA' hwB') hr
            exact ⟨hs', hx₀₆.trans hx', u, by
              simp only [lazyDeltaReduction, hoff, hfa, hfb]; rw [hw]; exact hu, hsu⟩
          | eq =>
            cases hsim
            simp only at hr
            obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
            exact ⟨hs₆, hx₀₆, .verdict true, by
              simp only [lazyDeltaReduction, hoff, hfa, hfb]; rw [hw]; rfl, rfl⟩
          | diff =>
            cases hsim
            simp only at hr
            obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
            exact ⟨hs₆, hx₀₆, .verdict false, by
              simp only [lazyDeltaReduction, hoff, hfa, hfb]; rw [hw]; rfl, rfl⟩
          | unknown =>
            cases hsim
            simp only at hr
            obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
            exact ⟨hs₆, hx₀₆, .unknown A B, by
              simp only [lazyDeltaReduction, hoff, hfa, hfb]; rw [hw]; rfl,
              A, B, decodeE_ext hx₆ ha₅, decodeE_ext hx₆ hb₅, rfl, hwa, hwb⟩

/-- M3a's `reduceProjCoreH` (the projection rule of whnfCore) is con-leche's `reduceProjCore` at the verified mode on
the decodes: from `reduceProjCoreH_runs`. The environment's well-formedness is taken from the context. -/
theorem reduceProjCoreH_spec {d : Nat} {sn : H} {SN : Name} {ip : Nat} {e : H} {E : Expr}
    (hs : KOKL P env fe s₀) (hsn : s₀.store.decodeN sn = some SN) (he : s₀.store.decodeE e = some E)
    (hw : Expr.WScoped d E) (henv : EnvWF env := by assumption) :
    Step P env fe s₀ (reduceProjCoreH fe sn ip e) (fun o st =>
      OptSim d st o (reduceProjCore .verified env SN ip E)) := by
  refine step_iff_run.mpr fun r s' hr => ?_
  obtain ⟨h1, h2, O, hO, hrel⟩ := reduceProjCoreH_runs henv hs hsn he hw r s' hr
  refine ⟨h1, h2, ?_⟩
  obtain rfl := Except.ok.inj hO
  match r, reduceProjCore .verified env SN ip E, hrel with
  | none, none, _ => rfl
  | some _, some v, ⟨hd, hwv⟩ => exact ⟨v, hd, rfl, hwv⟩

/-- The tail of the projection loop: both projections, else the scrutinees themselves. -/
theorem lazy_projTail (hk : KnotSpec P env fe eager k) {d : Nat} {sn : H} {SN : Name} {ip : Nat}
    {a b : H} {A B : Expr} (hs : KOKL P env fe s₀) (hsn : s₀.store.decodeN sn = some SN)
    (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B)
    (henv : EnvWF env := by assumption) :
    Step P env fe s₀ (do
        match ← reduceProjCoreH fe sn ip a with
        | some x =>
          match ← reduceProjCoreH fe sn ip b with
          | some y => k.defeq d x y
          | none => k.defeq d a b
        | none => k.defeq d a b)
      (fun x _ => (do
        match reduceProjCore .verified env SN ip A with
        | some x =>
          match reduceProjCore .verified env SN ip B with
          | some y => (R eager env).defeq d x y
          | none => (R eager env).defeq d A B
        | none => (R eager env).defeq d A B) = .ok x) := by
  rw [step_iff_run]
  intro x s' hr
  obtain ⟨o₁, s₁, hr₁, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₁, hx₁, ho₁⟩ := lazy_run (reduceProjCoreH_spec hs hsn ha hwa) hr₁
  have ha₁ := decodeE_ext hx₁ ha
  have hb₁ := decodeE_ext hx₁ hb
  cases o₁ with
  | none =>
    simp only [OptSim] at ho₁
    simp only at hr
    obtain ⟨hs', hx', hv⟩ := lazy_defeq_run hk hs₁ ha₁ hb₁ hwa hwb hr
    exact ⟨hs', hx₁.trans hx', by rw [ho₁]; exact hv⟩
  | some x₁ =>
    obtain ⟨X₁, hX₁, hp₁, hwX₁⟩ := ho₁
    simp only at hr
    obtain ⟨o₂, s₂, hr₂, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₂, hx₂, ho₂⟩ :=
      lazy_run (reduceProjCoreH_spec hs₁ (decodeN_ext hx₁ hsn) hb₁ hwb) hr₂
    cases o₂ with
    | none =>
      simp only [OptSim] at ho₂
      simp only at hr
      obtain ⟨hs', hx', hv⟩ :=
        lazy_defeq_run hk hs₂ (decodeE_ext hx₂ ha₁) (decodeE_ext hx₂ hb₁) hwa hwb hr
      exact ⟨hs', hx₁.trans (hx₂.trans hx'), by rw [hp₁]; simp only; rw [ho₂]; exact hv⟩
    | some x₂ =>
      obtain ⟨X₂, hX₂, hp₂, hwX₂⟩ := ho₂
      simp only at hr
      obtain ⟨hs', hx', hv⟩ := lazy_defeq_run hk hs₂ (decodeE_ext hx₂ hX₁) hX₂ hwX₁ hwX₂ hr
      exact ⟨hs', hx₁.trans (hx₂.trans hx'), by rw [hp₁]; simp only; rw [hp₂]; exact hv⟩

theorem lazyDeltaProjReductionH_spec (hk : KnotSpec P env fe eager k) (henv : EnvWF env) (n : Nat)
    {d : Nat} {sn : H} {SN : Name} {ip : Nat} {a b : H} {A B : Expr} (hs : KOKL P env fe s₀)
    (hsn : s₀.store.decodeN sn = some SN)
    (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (lazyDeltaProjReductionH eager k fe d sn ip n a b)
      (fun x _ => lazyDeltaProjReduction .verified (R eager env) env d SN ip n A B = .ok x) := by
  induction n generalizing s₀ a b A B with
  | zero =>
    rw [step_iff_run]
    intro x s' hr
    simp only [lazyDeltaProjReductionH] at hr
    exact absurd hr RM.throw_ok
  | succ n ih =>
    rw [step_iff_run]
    intro x s' hr
    simp only [lazyDeltaProjReductionH] at hr
    obtain ⟨st, s₁, hr₁, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₁, hx₁, w, hw, hsim⟩ := lazy_run (lazyDeltaStepH_spec hk henv hs ha hb hwa hwb) hr₁
    have ha₁ := decodeE_ext hx₁ ha
    have hb₁ := decodeE_ext hx₁ hb
    have hsn₁ := decodeN_ext hx₁ hsn
    cases st with
    | cont a' b' =>
      obtain ⟨A', B', hA', hB', rfl, hwA', hwB'⟩ := hsim
      simp only at hr
      obtain ⟨hs', hx', hv⟩ := lazy_run (ih hs₁ hsn₁ hA' hB' hwA' hwB') hr
      exact ⟨hs', hx₁.trans hx', by simp only [lazyDeltaProjReduction]; rw [hw]; exact hv⟩
    | eq =>
      cases hsim
      simp only at hr
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
      exact ⟨hs₁, hx₁, by simp only [lazyDeltaProjReduction]; rw [hw]; rfl⟩
    | diff =>
      cases hsim
      simp only at hr
      obtain ⟨hs', hx', hv⟩ := lazy_run (lazy_projTail hk hs₁ hsn₁ ha₁ hb₁ hwa hwb) hr
      exact ⟨hs', hx₁.trans hx', by simp only [lazyDeltaProjReduction]; rw [hw]; exact hv⟩
    | unknown =>
      cases hsim
      simp only at hr
      obtain ⟨hs', hx', hv⟩ := lazy_run (lazy_projTail hk hs₁ hsn₁ ha₁ hb₁ hwa hwb) hr
      exact ⟨hs', hx₁.trans hx', by simp only [lazyDeltaProjReduction]; rw [hw]; exact hv⟩

theorem defeqProjPairH_spec (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} {a b : H}
    {A B : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hb : s₀.store.decodeE b = some B) (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (defeqProjPairH eager k fe d a b)
      (fun x _ => defeqProjPair .verified (R eager env) env d A B = .ok x) := by
  rw [step_iff_run]
  intro x s' hr
  simp only [defeqProjPairH] at hr
  obtain ⟨va, s₁, hr₁, hrA⟩ := RM.bind_ok.mp hr
  obtain ⟨hva, rfl⟩ := viewE_ok.mp hr₁
  obtain ⟨vb, s₂, hr₂, hrB⟩ := RM.bind_ok.mp hrA
  obtain ⟨hvb, rfl⟩ := viewE_ok.mp hr₂
  clear hr hrA
  revert hrB
  split
  ·
    rename_i sh₁ i₁ eh₁ sh₂ i₂ eh₂
    intro hr
    have hda := decodeE_of_view hs.wf hva
    have hdb := decodeE_of_view hs.wf hvb
    rw [ha, eq_comm, opt2_eq_some] at hda
    rw [hb, eq_comm, opt2_eq_some] at hdb
    obtain ⟨S₁, E₁, hS₁, hE₁, rfl⟩ := hda
    obtain ⟨S₂, E₂, hS₂, hE₂, rfl⟩ := hdb
    have hwE₁ : Expr.WScoped d E₁ := by simpa [Expr.WScoped] using hwa
    have hwE₂ : Expr.WScoped d E₂ := by simpa [Expr.WScoped] using hwb
    have hbeq := beq_decodeN hs.wf hS₁ hS₂
    by_cases hc : (sh₁ == sh₂ && i₁ == i₂) = true
    · simp only [hc, ite_true] at hr
      obtain ⟨hs', hx', hv⟩ :=
        lazy_run (lazyDeltaProjReductionH_spec hk henv defeqLoopFuel hs hS₁ hE₁ hE₂ hwE₁ hwE₂) hr
      refine ⟨hs', hx', ?_⟩
      simp only [defeqProjPair, hbeq, hc, ite_true]
      exact hv
    · simp only [hc, Bool.false_eq_true, ite_false] at hr
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
      refine ⟨hs, Store.Ext.refl _, ?_⟩
      simp only [defeqProjPair, hbeq, hc, Bool.false_eq_true, ite_false]
      rfl
  ·
    rename_i hnot
    intro hr
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
    refine ⟨hs, Store.Ext.refl _, ?_⟩
    unfold defeqProjPair
    split
    · rename_i S₁ i₁ E₁ S₂ i₂ E₂
      obtain ⟨nh₁, eh₁, hv₁, -, -, -, -⟩ := decodeE_proj_inv ha
      obtain ⟨nh₂, eh₂, hv₂, -, -, -, -⟩ := decodeE_proj_inv hb
      rw [hva] at hv₁
      rw [hvb] at hv₂
      cases hv₁
      cases hv₂
      exact (hnot _ _ _ _ _ _ rfl rfl).elim
    · rfl

end ConLecheX86.Link.M3c
