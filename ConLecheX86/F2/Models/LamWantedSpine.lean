module

public import ConLecheX86.F2.Models.LamWantedKept
public import ConLecheX86.F2.Models.LetNestLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV} {k : KnotH} {eager : Bool}

/-- The probe only reads. -/
def ProbeOK (probe : H → RM (Option H)) : Prop := ∀ a s o s', probe a s = .ok (o, s') → s' = s

/-- The put keeps the invariant and the terms, at a term and a handle of its own type. -/
def PutOK (P env : Env) (fe : EnvV) (eager : Bool) (put : H → H → RM Unit) : Prop :=
  ∀ (s₀ : RState) (a t : H) (A T : Expr) (d : Nat), KOKL P env fe s₀ → s₀.store.decodeE a = some A → s₀.store.decodeE t = some T →
    Expr.WScoped d A → inferTypeCore .verified eager env d A = .ok T → Runs P env fe s₀ (put a t) (fun _ _ => True)

/-- The lambda's law, as the spine reads it. -/
def LamLaw (P env : Env) (fe : EnvV) (eager : Bool) (bodyW : Nat → H → H → RM (H × Bool)) : Prop :=
  ∀ (s₀ : RState) (d : Nat) (W a : H) (A : Expr), KOKL P env fe s₀ → s₀.store.decodeE a = some A → Expr.WScoped d A →
    (∃ WE, s₀.store.decodeE W = some WE ∧ Expr.WScoped d WE) → (∃ t b, A = .lam t b) →
    Runs P env fe s₀ (bodyW d W a) (fun st res => ∃ T, Expr.WScoped d T ∧ inferTypeCore .verified eager env d A = .ok T ∧ LamAns eager env d W T st res)

theorem defeqArg_lam (r : CoreFns) (d : Nat) (t b x y : Expr) : defeqArg r d (.lam t b) x y = r.defeq d x y := rfl

theorem lamArg_ok {on : Bool} {probe : H → RM (Option H)} (hp : ProbeOK probe) {dom a : H} {s₀ s' : RState} {b : Bool}
    (h : (if on = true then lamArgH probe dom a else pure false) s₀ = .ok (b, s')) :
    s' = s₀ ∧ (b = true → ∃ t c, s₀.store.viewE? a = some (.lam t c)) := by
  split at h
  · unfold lamArgH at h
    obtain ⟨v, s₁, hv, h⟩ := RM.bind_ok.mp h
    obtain ⟨hv, rfl⟩ := viewE_ok.mp hv
    cases v with
    | lam t c =>
      obtain ⟨o, s₂, ho, h2⟩ := RM.bind_ok.mp h
      have := hp _ _ _ _ ho
      subst this
      cases o with
      | some _ => obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp h2; exact ⟨rfl, fun hb => by cases hb⟩
      | none =>
        obtain ⟨w, s₃, hw, h3⟩ := RM.bind_ok.mp h2
        obtain ⟨-, rfl⟩ := viewE_ok.mp hw
        cases w <;> (obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp h3; exact ⟨rfl, fun _ => ⟨t, c, hv⟩⟩)
    | _ => obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp h; exact ⟨rfl, fun hb => by cases hb⟩
  · obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp h
    exact ⟨rfl, fun hb => by cases hb⟩

/-- **A spine whose type is no arrow, from the spine at its weak head normal form**: the two walks are one from there on. -/
theorem inferSpine_whnf_eq {r : CoreFns} {d : Nat} {ty dom body x v : Expr} {ws xs : List Expr} (hne : ∀ p q, ty ≠ .forallE p q)
    (hw : r.whnf d (ty.instantiateList ws) = .ok (.forallE dom body)) (h : inferSpine r d (.forallE dom body) [] (x :: xs) = .ok v) :
    inferSpine r d ty ws (x :: xs) = .ok v := by
  rw [inferSpine_pi] at h
  rw [inferSpine_ne_pi _ _ hne]
  unfold inferSpinePi at h
  unfold inferSpineWhnf
  rw [Expr.instantiateList_nil] at h
  simpa [hw, bind, Except.bind] using h

/-- The question of a header's range. -/
theorem noVarH_ok {w : H} {s₀ s' : RState} {b : Bool} (h : noVarH w s₀ = .ok (b, s')) : s' = s₀ := by
  simp only [noVarH, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind,
    Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

/-- **The walk without the short ways against `inferSpine`.** -/
theorem inferSpineEH_sim (_henv : EnvWF env) (hI : IfaceOK P env fe) (hk : RecSpec P env fe k (pureFns .verified eager env)) {d : Nat} :
    ∀ (args : List H) (argsE : List Expr) (ty : H) (tyE : Expr) (acc : Array H) (accE : List Expr)
      (s₀ : RState), KOKL P env fe s₀ →
      s₀.store.decodeE ty = some tyE → acc.toList.map s₀.store.decodeE = accE.map some →
      args.map s₀.store.decodeE = argsE.map some →
      Expr.WScoped d (tyE.instantiateList accE.reverse) → (∀ a ∈ accE, Expr.WScoped d a) →
      (∀ a ∈ argsE, Expr.WScoped d a) →
      Runs P env fe s₀ (inferSpineEH k fe d ty acc args)
        (fun st res => ∃ v, st.decodeE res = some v ∧ Expr.WScoped d v ∧
          inferSpine (pureFns .verified eager env) d tyE accE.reverse argsE = .ok v) := by
  intro args
  induction args with
  | nil =>
    intro argsE ty tyE acc accE s₀ hs hty hacc hargs hwty _ _
    cases argsE with
    | cons _ _ => simp at hargs
    | nil =>
      rw [inferSpineEH.eq_1]
      refine (hI.instListRevH hs hty hacc).mono ?_
      intro st res _ hres
      exact ⟨_, hres, hwty, by rw [inferSpine_nil]; rfl⟩
  | cons a rest ih =>
    intro argsE ty tyE acc accE s₀ hs hty hacc hargs hwty hwacc hwargs
    cases argsE with
    | nil => simp at hargs
    | cons aE restE =>
      simp only [List.map_cons, List.cons.injEq] at hargs
      obtain ⟨haE, hrest⟩ := hargs
      have hwa : Expr.WScoped d aE := hwargs aE (by simp)
      have hwrest : ∀ x ∈ restE, Expr.WScoped d x := fun x hx => hwargs x (by simp [hx])
      have arrow : ∀ (dom body : H) (domE bodyE : Expr) (acc : Array H) (accE : List Expr) (s₁ : RState), KOKL P env fe s₁ → s₀.store.Ext s₁.store →
          s₁.store.decodeE dom = some domE → s₁.store.decodeE body = some bodyE → acc.toList.map s₁.store.decodeE = accE.map some →
          Expr.WScoped d (domE.instantiateList accE.reverse) → Expr.WScoped d (bodyE.instantiateList accE.reverse 1) → (∀ a ∈ accE, Expr.WScoped d a) →
          Runs P env fe s₁ (do
            let ta ← k.infer d a
            let dom' ← instListRevH dom acc
            unless ← defeqArgH k fe d a ta dom' do
              failE (.invalid "application type mismatch")
            inferSpineEH k fe d body (acc.push a) rest)
            (fun st res => ∃ v, st.decodeE res = some v ∧ Expr.WScoped d v ∧
              inferSpine (pureFns .verified eager env) d (.forallE domE bodyE) accE.reverse (aE :: restE) = .ok v) := by
        intro dom body domE bodyE acc accE s₁ hs₁ hx01 hdom hbody hacc hwd hwb hwacc
        refine Runs.bind (hk.infer s₁ d a aE hs₁ (decodeE_ext hx01 haE) hwa) ?_
        rintro ta s₂ _ hs₂ hx₂ ⟨TA, hTA, hwTA, hinf⟩
        refine Runs.bind (hI.instListRevH hs₂ (decodeE_ext hx₂ hdom) (map_decodeE_ext hx₂ hacc)) ?_
        intro dom' s₃ _ hs₃ hx₃ hdom'
        have hx13 := hx₂.trans hx₃
        refine Runs.bind (defeqArgH_runs hI hk hs₃ (decodeE_ext (hx01.trans hx13) haE) (decodeE_ext hx₃ hTA) hdom' hwTA hwd) ?_
        intro b s₄ _ hs₄ hx₄ hdef
        refine Runs.if_stop (fun _ _ => failE_bind_not_ok) ?_
        intro hb
        subst hb
        have hx14 := hx13.trans hx₄
        have hx04 := hx01.trans hx14
        refine (ih restE body bodyE (acc.push a) (accE ++ [aE]) s₄ hs₄ (decodeE_ext hx14 hbody) ?_
          (map_decodeE_ext hx04 hrest) ?_ ?_ hwrest).mono ?_
        · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
          rw [map_decodeE_ext hx14 hacc, decodeE_ext hx04 haE]
        · rw [List.reverse_append, List.reverse_singleton, List.singleton_append, Expr.instantiateList_cons]
          exact Expr.WScoped.instantiate1_gen hwa 0 hwb
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hwacc x hx
          · rw [List.mem_singleton.mp hx]; exact hwa
        · rintro st res _ ⟨w, hw, hww, hpure⟩
          refine ⟨w, hw, hww, ?_⟩
          rw [inferSpine_pi_step' hinf hdef]
          rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hpure
          exact hpure
      rw [inferSpineEH.eq_2]
      refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
      intro v hv0
      have hv := (viewE_ok.mp hv0).1
      clear hv0
      split
      · rename_i dom body
        have hd := decodeE_of_view hs.wf hv
        simp only at hd
        rw [hty] at hd
        obtain ⟨domE, bodyE, hdom, hbody, rfl⟩ := opt2_eq_some.mp hd.symm
        rw [instList_forallE, wscoped_forallE_iff] at hwty
        exact arrow dom body domE bodyE acc accE s₀ hs (Store.Ext.refl _) hdom hbody hacc hwty.1 hwty.2 hwacc
      · rename_i hne
        have hneE : ∀ p q, tyE ≠ .forallE p q := by
          rintro p q rfl
          obtain ⟨_, _, hv', _⟩ := decodeE_forallE_inv hty
          rw [hv] at hv'
          cases hv'
          exact hne _ _ rfl
        refine Runs.bind (hI.instListRevH hs hty hacc) ?_
        intro ty' s₁ _ hs₁ hx₁ hty'
        refine Runs.bind (hk.whnf s₁ d ty' _ hs₁ hty' hwty) ?_
        rintro w s₂ _ hs₂ hx₂ ⟨W, hW, hwW, hwh⟩
        refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
        intro vw hvw0
        have hvw := (viewE_ok.mp hvw0).1
        clear hvw0
        split
        · rename_i dom body
          have hd := decodeE_of_view hs₂.wf hvw
          simp only at hd
          rw [hW] at hd
          obtain ⟨domE, bodyE, hdom, hbody, rfl⟩ := opt2_eq_some.mp hd.symm
          rw [wscoped_forallE_iff] at hwW
          refine (arrow dom body domE bodyE #[] [] s₂ hs₂ (hx₁.trans hx₂) hdom hbody (by simp) (by simpa [Expr.instantiateList_nil] using hwW.1)
            (by simpa [Expr.instantiateList_nil] using hwW.2) (by simp)).mono ?_
          rintro st res _ ⟨w', hw', hww', hpure⟩
          exact ⟨w', hw', hww', inferSpine_whnf_eq hneE hwh hpure⟩
        · exact Runs.failE'

/-- **The spine walk with the lambda's case against `inferSpine`**: the post of `inferSpineWH on probe put bodyW_sim` word for word, for a probe that only reads,
a put that keeps the invariant at a term's own type, and a body that meets the lambda's law. -/
theorem inferSpineWH_sim (_henv : EnvWF env) (hI : IfaceOK P env fe) (hk : RecSpec P env fe k (pureFns .verified eager env))
    {on : Bool} {probe : H → RM (Option H)} {put : H → H → RM Unit} {bodyW : Nat → H → H → RM (H × Bool)}
    (hprobe : ProbeOK probe) (hput : PutOK P env fe eager put) (hlaw : LamLaw P env fe eager bodyW) {d : Nat} :
    ∀ (args : List H) (argsE : List Expr) (ty : H) (tyE : Expr) (acc : Array H) (accE : List Expr)
      (s₀ : RState), KOKL P env fe s₀ →
      s₀.store.decodeE ty = some tyE → acc.toList.map s₀.store.decodeE = accE.map some →
      args.map s₀.store.decodeE = argsE.map some →
      Expr.WScoped d (tyE.instantiateList accE.reverse) → (∀ a ∈ accE, Expr.WScoped d a) →
      (∀ a ∈ accE, a.looseBVarsBounded 0 = true) → (∀ a ∈ argsE, Expr.WScoped d a) →
      Runs P env fe s₀ (inferSpineWH on probe put bodyW k fe d ty acc args)
        (fun st res => ∃ v, st.decodeE res = some v ∧ Expr.WScoped d v ∧
          inferSpine (pureFns .verified eager env) d tyE accE.reverse argsE = .ok v) := by
  have hrefl := fun d a x => defeqArg_self .verified eager env d a x
  have hr : ∀ {d : Nat} {e t : Expr}, (pureFns .verified eager env).infer d e = .ok t → e.looseBVarsBounded 0 = true :=
    ConLecheX86.Hand.Models.InferClosed.pureFns_infer_closed env eager
  intro args
  induction args with
  | nil =>
    intro argsE ty tyE acc accE s₀ hs hty hacc hargs hwty _ _ _
    cases argsE with
    | cons _ _ => simp at hargs
    | nil =>
      rw [inferSpineWH.eq_1]
      refine (hI.instListRevH hs hty hacc).mono ?_
      intro st res _ hres
      exact ⟨_, hres, hwty, by rw [inferSpine_nil]; rfl⟩
  | cons a rest ih =>
    intro argsE ty tyE acc accE s₀ hs hty hacc hargs hwty hwacc hclacc hwargs
    cases argsE with
    | nil => simp at hargs
    | cons aE restE =>
      simp only [List.map_cons, List.cons.injEq] at hargs
      obtain ⟨haE, hrest⟩ := hargs
      have hwa : Expr.WScoped d aE := hwargs aE (by simp)
      have hwrest : ∀ x ∈ restE, Expr.WScoped d x := fun x hx => hwargs x (by simp [hx])
      rw [inferSpineWH.eq_2]
      refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
      intro v hv0
      have hv := (viewE_ok.mp hv0).1
      clear hv0
      split
      ·
        rename_i dom body
        have hd := decodeE_of_view hs.wf hv
        simp only at hd
        rw [hty] at hd
        obtain ⟨domE, bodyE, hdom, hbody, rfl⟩ := opt2_eq_some.mp hd.symm
        rw [instList_forallE, wscoped_forallE_iff] at hwty
        have hnext : ∀ (s₃ : RState) (TA : Expr), KOKL P env fe s₃ → s₀.store.Ext s₃.store →
            (pureFns .verified eager env).infer d aE = .ok TA →
            defeqArg (pureFns .verified eager env) d aE TA (domE.instantiateList accE.reverse) = .ok true →
            Runs P env fe s₃ (inferSpineWH on probe put bodyW k fe d body (acc.push a) rest)
              (fun st res => ∃ v, st.decodeE res = some v ∧ Expr.WScoped d v ∧
                inferSpine (pureFns .verified eager env) d (.forallE domE bodyE) accE.reverse (aE :: restE) = .ok v) := by
          intro s₃ TA hs₃ hx03 hinf hdef
          refine (ih restE body bodyE (acc.push a) (accE ++ [aE]) s₃ hs₃ (decodeE_ext hx03 hbody) ?_
            (map_decodeE_ext hx03 hrest) ?_ ?_ ?_ hwrest).mono ?_
          · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
            rw [map_decodeE_ext hx03 hacc, decodeE_ext hx03 haE]
          · rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
              Expr.instantiateList_cons]
            exact Expr.WScoped.instantiate1_gen hwa 0 hwty.2
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hwacc x hx
            · rw [List.mem_singleton.mp hx]; exact hwa
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hclacc x hx
            · rw [List.mem_singleton.mp hx]; exact hr hinf
          · rintro st res _ ⟨w, hw, hww, hpure⟩
            refine ⟨w, hw, hww, ?_⟩
            rw [inferSpine_pi_step' hinf hdef]
            rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hpure
            exact hpure
        refine Runs.bind_read (fun b s' h => (lamArg_ok hprobe h).1) (fun w hw => ?_)
        have hw := (lamArg_ok hprobe hw).2
        cases w
        case true =>
          obtain ⟨lt, lb, hla⟩ := hw rfl
          obtain ⟨Lt, Lb, rfl, -, -⟩ := decodeE_view_lam hs.wf haE hla
          simp only [↓reduceIte]
          refine Runs.bind (hI.instListRevH hs hdom hacc) ?_
          intro dom' s₁ _ hs₁ hx₁ hdom'
          refine Runs.bind (hlaw s₁ d dom' a _ hs₁ (decodeE_ext hx₁ haE) hwa ⟨_, hdom', hwty.1⟩ ⟨_, _, rfl⟩) ?_
          rintro ⟨rh, flag⟩ s₂ _ hs₂ hx₂ ⟨TA, hwTA, hinf, hans⟩
          have hx02 := hx₁.trans hx₂
          have hdom2 := decodeE_ext hx₂ hdom'
          have hput2 : flag = false → Runs P env fe s₂ (put a rh) (fun _ _ => True) := by
            intro hf
            rcases hans with ⟨-, h⟩ | ⟨h, -⟩
            · exact hput s₂ a rh _ TA d hs₂ (decodeE_ext hx02 haE) h hwa hinf
            · rw [hf] at h; cases h
          refine Runs.ite (fun heq => ?_) (fun hne => ?_)
          ·
            have hdef : defeqArg (pureFns .verified eager env) d (.lam Lt Lb) TA (domE.instantiateList accE.reverse) = .ok true := by
              rcases hans with ⟨-, h⟩ | ⟨-, -, WE, hWE, -, h⟩
              · simp only at heq h
                rw [heq, hdom2] at h
                injection h with h
                rw [h]; exact hrefl _ _ _
              · rw [hdom2] at hWE
                injection hWE with hWE
                rw [defeqArg_lam, hWE]; exact h
            refine Runs.ite (fun _ => hnext s₂ TA hs₂ hx02 hinf hdef) (fun hf => ?_)
            refine Runs.bind (hput2 (by simpa using hf)) ?_
            intro _ s₃ _ hs₃ hx₃ _
            exact hnext s₃ TA hs₃ (hx02.trans hx₃) hinf hdef
          ·
            have hTA : flag = false ∧ s₂.store.decodeE rh = some TA := by
              rcases hans with ⟨h1, h⟩ | ⟨-, h, -⟩
              · exact ⟨h1, h⟩
              · exact absurd h hne
            refine Runs.bind (hput2 hTA.1) ?_
            intro _ s₃ _ hs₃ hx₃ _
            have hx03 := hx02.trans hx₃
            refine Runs.bind (defeqArgH_runs hI hk hs₃ (decodeE_ext hx03 haE) (decodeE_ext hx₃ hTA.2) (decodeE_ext hx₃ hdom2) hwTA hwty.1) ?_
            intro b s₄ _ hs₄ hx₄ hdef
            refine Runs.if_stop (fun _ _ => failE_bind_not_ok) ?_
            intro hb
            subst hb
            exact hnext s₄ TA hs₄ (hx03.trans hx₄) hinf hdef
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Runs.bind (hk.infer s₀ d a aE hs haE hwa) ?_
        rintro ta s₁ _ hs₁ hx₁ ⟨TA, hTA, hwTA, hinf⟩
        have hdom₁ := decodeE_ext hx₁ hdom
        have hacc₁ := map_decodeE_ext hx₁ hacc
        refine Runs.bind_read (fun b s' h => (domMatchH_runs hs₁ hdom₁ hacc₁ hclacc b s' h).1) ?_
        intro b hb0
        have hmatch := (domMatchH_runs hs₁ hdom₁ hacc₁ hclacc b s₁ hb0).2
        cases b
        ·
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine Runs.bind (hI.instListRevH hs₁ hdom₁ hacc₁) ?_
          intro dom' s₂ _ hs₂ hx₂ hdom'
          refine Runs.bind (defeqArgH_runs hI hk hs₂ (decodeE_ext (hx₁.trans hx₂) haE)
            (decodeE_ext hx₂ hTA) hdom' hwTA hwty.1) ?_
          intro b s₃ _ hs₃ hx₃ hdef
          refine Runs.if_stop (fun _ _ => failE_bind_not_ok) ?_
          intro hb
          subst hb
          exact hnext s₃ TA hs₃ ((hx₁.trans hx₂).trans hx₃) hinf hdef
        ·
          simp only [↓reduceIte]
          have hTAeq : TA = domE.instantiateList accE.reverse := by
            have h := hmatch rfl
            rw [hTA] at h
            exact Option.some.inj h
          exact hnext s₁ TA hs₁ hx₁ hinf (by rw [hTAeq]; exact hrefl _ _ _)
      ·
        rename_i hne
        have hneE : ∀ p q, tyE ≠ .forallE p q := by
          rintro p q rfl
          obtain ⟨_, _, hv', _⟩ := decodeE_forallE_inv hty
          rw [hv] at hv'
          cases hv'
          exact hne _ _ rfl
        refine Runs.bind (hI.instListRevH hs hty hacc) ?_
        intro ty' s₁ _ hs₁ hx₁ hty'
        refine Runs.bind (hk.whnf s₁ d ty' _ hs₁ hty' hwty) ?_
        rintro w s₂ _ hs₂ hx₂ ⟨W, hW, hwW, hwh⟩
        refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
        intro vw hvw0
        have hvw := (viewE_ok.mp hvw0).1
        clear hvw0
        split
        · rename_i dom body
          have hd := decodeE_of_view hs₂.wf hvw
          simp only at hd
          rw [hW] at hd
          obtain ⟨domE, bodyE, hdom, hbody, rfl⟩ := opt2_eq_some.mp hd.symm
          have hx02 := hx₁.trans hx₂
          refine Runs.bind_read (fun _ _ h => noVarH_ok h) fun c _ => ?_
          cases c with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine (inferSpineEH_sim _henv hI hk (a :: rest) (aE :: restE) w _ #[] [] s₂ hs₂ hW (by simp) ?_
              (by simpa [Expr.instantiateList_nil] using hwW) (by simp) hwargs).mono ?_
            · simp only [List.map_cons]
              rw [decodeE_ext hx02 haE, map_decodeE_ext hx02 hrest]
            · rintro st res _ ⟨w', hw', hww', hpure⟩
              exact ⟨w', hw', hww', inferSpine_whnf_eq hneE hwh hpure⟩
          | true =>
          simp only [↓reduceIte]
          rw [wscoped_forallE_iff] at hwW
          refine Runs.bind (hk.infer s₂ d a aE hs₂ (decodeE_ext hx02 haE) hwa) ?_
          rintro ta s₃ _ hs₃ hx₃ ⟨TA, hTA, hwTA, hinf⟩
          refine Runs.bind (defeqArgH_runs hI hk hs₃ (decodeE_ext (hx02.trans hx₃) haE) hTA
            (decodeE_ext hx₃ hdom) hwTA hwW.1) ?_
          intro b s₄ _ hs₄ hx₄ hdef
          refine Runs.if_stop (fun _ _ => failE_bind_not_ok) ?_
          intro hb
          subst hb
          have hx04 := (hx02.trans hx₃).trans hx₄
          refine (ih restE body bodyE #[a] [aE] s₄ hs₄ (decodeE_ext (hx₃.trans hx₄) hbody) ?_
            (map_decodeE_ext hx04 hrest) ?_ ?_ ?_ hwrest).mono ?_
          · simp [decodeE_ext hx04 haE]
          · rw [List.reverse_singleton, instList_single]
            exact Expr.WScoped.instantiate1_gen hwa 0 hwW.2
          · intro x hx
            rw [List.mem_singleton.mp hx]; exact hwa
          · intro x hx
            rw [List.mem_singleton.mp hx]; exact hr hinf
          · rintro st res _ ⟨w', hw', hww', hpure⟩
            refine ⟨w', hw', hww', ?_⟩
            rw [inferSpine_whnf_step' hneE hwh hinf hdef]
            rw [List.reverse_singleton] at hpure
            exact hpure
        · exact Runs.failE'

/-- **The arguments behind the head's type**, by either walk. -/
theorem inferSpineAH_sim (henv : EnvWF env) (hI : IfaceOK P env fe) (hk : RecSpec P env fe k (pureFns .verified eager env))
    {on : Bool} {probe : H → RM (Option H)} {put : H → H → RM Unit} {bodyW : Nat → H → H → RM (H × Bool)}
    (hprobe : ProbeOK probe) (hput : PutOK P env fe eager put) (hlaw : LamLaw P env fe eager bodyW) {d : Nat} {e tf : H} {TF : Expr} {args : List H}
    {argsE : List Expr} {s₀ : RState} (hs : KOKL P env fe s₀) (htf : s₀.store.decodeE tf = some TF) (hargs : args.map s₀.store.decodeE = argsE.map some)
    (hwT : Expr.WScoped d TF) (hwargs : ∀ a ∈ argsE, Expr.WScoped d a) :
    Runs P env fe s₀ (inferSpineAH on probe put bodyW k fe d e tf args)
      (fun st res => ∃ v, st.decodeE res = some v ∧ Expr.WScoped d v ∧ inferSpine (pureFns .verified eager env) d TF [] argsE = .ok v) := by
  unfold inferSpineAH
  refine Runs.bind_read (c := (get : RM RState)) (fun a s₁ h => by cases h; rfl) fun st _ => ?_
  split
  · exact inferSpineWH_sim henv hI hk hprobe hput hlaw args argsE tf TF #[] [] s₀ hs htf (by simp) hargs (by simpa [Expr.instantiateList_nil] using hwT) (by simp)
      (by simp) hwargs
  · exact inferSpineEH_sim henv hI hk args argsE tf TF #[] [] s₀ hs htf (by simp) hargs (by simpa [Expr.instantiateList_nil] using hwT) (by simp) hwargs

/-! ## The body -/

theorem keptTypeH_read (eager : Bool) : ProbeOK (keptTypeH eager) := by
  intro a s o s' h
  simp only [keptTypeH, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind,
    Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

/-- The infer slot's put at a term's own type (`memoU_step`'s last step). -/
theorem putUM_infer_ok (henv : EnvWF env) : PutOK P env fe eager (putUM fe eager .infer) := by
  intro s₀ a t A T d hs ha ht hw hop r s' hr
  rw [putUM_run] at hr
  cases hf : s₀.freshFor fe a with
  | none => simp only [hf] at hr; cases hr
  | some s₂ =>
    simp only [hf, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    obtain ⟨hs₂, -, -, hx₂, -⟩ := hs.freshFor ha hf
    refine ⟨hs₂.putU henv (decodeE_ext hx₂ ha) (decodeE_ext hx₂ ht) hw (fun d' hd' => ?_), ?_, trivial⟩
    · rw [Slot.depth_inv henv .infer hd' hw.to_wscopedB]; exact hop
    · rw [RState.store_putU]; exact hx₂

/-- **The full-grade inference body with the lambda's case, run form.** -/
theorem inferBodyWH_sim (henv : EnvWF env) (hI : IfaceOK P env fe) (hJ : ProjIfaceOK P env fe) (hk : KnotSpec P env fe eager k) :
    BodyRuns P env fe (inferBodyWH eager k fe) (fun d e => inferBody (pureFns .verified eager env) env d e) := by
  intro s₀ d i e hs hd hw
  have hr := hk.toRec
  unfold inferBodyWH
  refine Runs.viewE_bind (fun v hv => ?_)
  cases v with
  | app f a =>
    have hd' := decodeE_of_view hs.wf hv
    simp only at hd'
    rw [hd] at hd'
    obtain ⟨F, A, -, -, rfl⟩ := opt2_eq_some.mp hd'.symm
    refine Runs.bind (hI.getAppFnH hs hd) (fun h s₁ _ hs₁ hx₁ hh => ?_)
    refine Runs.bind (hI.getAppArgsH hs₁ (decodeE_ext hx₁ hd)) (fun args s₂ _ hs₂ hx₂ hargs => ?_)
    refine Runs.bind (hr.infer s₂ d h _ hs₂ (decodeE_ext hx₂ hh) (Expr.WScoped.getAppFn hw)) (fun tf s₃ _ hs₃ hx₃ htf => ?_)
    obtain ⟨TF, hTF, hwTF, hopTF⟩ := htf
    refine (inferSpineAH_sim henv hI hr (keptTypeH_read eager) (putUM_infer_ok henv)
      (fun s d W a A hs ha hw hW hl => inferLamKH_runs henv hs ha hw hW hl (inferLamWH_runs henv hI hk probeU_read hs ha hw (Or.inr hW)))
      hs₃ hTF (map_decodeE_ext hx₃ hargs) hwTF (Expr.WScoped.getAppArgs hw)).mono (fun st res _ hres => ?_)
    obtain ⟨v, hv, hwv, hop⟩ := hres
    exact ⟨v, hv, hwv, inferSpine_sound_body d F A v (by rw [hopTF]; exact hop)⟩
  | letE ty v b =>
    have hd' := decodeE_of_view hs.wf hv
    simp only at hd'
    rw [hd] at hd'
    obtain ⟨TY, V, B, hTY, hV, hB, rfl⟩ := opt3_eq_some.mp hd'.symm
    refine (inferLetH_runs hI hr hs hTY hV hB hw).mono (fun st res _ hres => ?_)
    obtain ⟨R, hR, hwR, hop⟩ := hres
    exact ⟨R, hR, hwR, (inferTypeCore_unfold env d (.letE TY V B)).symm.trans hop⟩
  | _ => exact inferBodySH_sim henv hI hJ hk probeU_read s₀ d i e hs hd hw

theorem inferSWB_link (henv : EnvWF env) :
    ∀ eager k, KnotSpec P env fe eager k → BodySpec P env fe (inferSWB fe eager k) (inferTypeCore .verified eager env) := by
  intro eager k hk
  refine bodySpec_of_runs ?_
  intro s₀ d i e hs hd hw r s' hr
  obtain ⟨h1, h2, v, hv, hwv, hop⟩ := inferBodyWH_sim henv ifaceOK_holds projIfaceOK_holds hk s₀ d i e hs hd hw r s' hr
  exact ⟨h1, h2, v, hv, hwv, by rw [inferTypeCore_unfold]; exact hop⟩

end ConLecheX86.Link
