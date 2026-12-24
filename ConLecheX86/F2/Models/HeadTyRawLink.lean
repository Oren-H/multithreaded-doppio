-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module
public import ConLecheX86.F2.Models.LamWantedSpine
public import ConLecheX86.F2.Models.HeadTyRaw

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV} {k : KnotH} {eager : Bool}

def LrPiece (P env : Env) (fe : EnvV) (lr : H → Array H → RM H) (S : Store) (Ks : List Name) (Us : List Level) : Prop :=
  ∀ {s₀ : RState} {t : H} {args : Array H} {T : Expr} {As : List Expr}, KOKL P env fe s₀ → S.Ext s₀.store → s₀.store.decodeE t = some T →
    args.toList.map s₀.store.decodeE = As.map some →
    Runs P env fe s₀ (lr t args) (fun st r => st.decodeE r = some ((T.instantiateLevelParams Ks Us).instantiateList As.reverse))

/-- **What is asked of the match**: it only reads, and `true` means that the node is the piece so built. -/
def MtPiece (P env : Env) (fe : EnvV) (mt : H → Array H → H → RM Bool) (S : Store) (Ks : List Name) (Us : List Level) : Prop :=
  ∀ {s₀ : RState} {t ta : H} {args : Array H} {T : Expr} {As : List Expr}, KOKL P env fe s₀ → S.Ext s₀.store → s₀.store.decodeE t = some T →
    args.toList.map s₀.store.decodeE = As.map some → (∀ a ∈ As, a.looseBVarsBounded 0 = true) → ∀ b s', mt t args ta s₀ = .ok (b, s') →
      s' = s₀ ∧ (b = true → s₀.store.decodeE ta = some ((T.instantiateLevelParams Ks Us).instantiateList As.reverse))

theorem inferSpineRH_sim (henv : EnvWF env) (hI : IfaceOK P env fe) (hk : RecSpec P env fe k (pureFns .verified eager env))
    {on : Bool} {probe : H → RM (Option H)} {put : H → H → RM Unit} {bodyW : Nat → H → H → RM (H × Bool)}
    (hprobe : ProbeOK probe) (hput : PutOK P env fe eager put) (hlaw : LamLaw P env fe eager bodyW)
    {lr : H → Array H → RM H} {mt : H → Array H → H → RM Bool} {Ks : List Name} {Us : List Level} {S : Store} (hlr : LrPiece P env fe lr S Ks Us)
    (hmt : MtPiece P env fe mt S Ks Us) {d : Nat} :
    ∀ (args : List H) (argsE : List Expr) (ty : H) (tyE : Expr) (acc : Array H) (accE : List Expr)
      (s₀ : RState), KOKL P env fe s₀ → S.Ext s₀.store →
      s₀.store.decodeE ty = some tyE → acc.toList.map s₀.store.decodeE = accE.map some →
      args.map s₀.store.decodeE = argsE.map some →
      Expr.WScoped d ((tyE.instantiateLevelParams Ks Us).instantiateList accE.reverse) → (∀ a ∈ accE, Expr.WScoped d a) →
      (∀ a ∈ accE, a.looseBVarsBounded 0 = true) → (∀ a ∈ argsE, Expr.WScoped d a) →
      Runs P env fe s₀ (inferSpineRH lr mt on probe put bodyW k fe d ty acc args)
        (fun st res => ∃ v, st.decodeE res = some v ∧ Expr.WScoped d v ∧
          inferSpine (pureFns .verified eager env) d (tyE.instantiateLevelParams Ks Us) accE.reverse argsE = .ok v) := by
  have hrefl := fun d a x => defeqArg_self .verified eager env d a x
  have hr : ∀ {d : Nat} {e t : Expr}, (pureFns .verified eager env).infer d e = .ok t → e.looseBVarsBounded 0 = true :=
    ConLecheX86.Hand.Models.InferClosed.pureFns_infer_closed env eager
  intro args
  induction args with
  | nil =>
    intro argsE ty tyE acc accE s₀ hs hS hty hacc hargs hwty _ _ _
    cases argsE with
    | cons _ _ => simp at hargs
    | nil =>
      rw [inferSpineRH.eq_1]
      refine (hlr hs hS hty hacc).mono ?_
      intro st res _ hres
      exact ⟨_, hres, hwty, by rw [inferSpine_nil]; rfl⟩
  | cons a rest ih =>
    intro argsE ty tyE acc accE s₀ hs hS hty hacc hargs hwty hwacc hclacc hwargs
    cases argsE with
    | nil => simp at hargs
    | cons aE restE =>
      simp only [List.map_cons, List.cons.injEq] at hargs
      obtain ⟨haE, hrest⟩ := hargs
      have hwa : Expr.WScoped d aE := hwargs aE (by simp)
      have hwrest : ∀ x ∈ restE, Expr.WScoped d x := fun x hx => hwargs x (by simp [hx])
      rw [inferSpineRH.eq_2]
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
        rw [show (Expr.forallE domE bodyE).instantiateLevelParams Ks Us = .forallE (domE.instantiateLevelParams Ks Us) (bodyE.instantiateLevelParams Ks Us) from rfl,
          instList_forallE, wscoped_forallE_iff] at hwty
        have hnext : ∀ (s₃ : RState) (TA : Expr), KOKL P env fe s₃ → s₀.store.Ext s₃.store →
            (pureFns .verified eager env).infer d aE = .ok TA →
            defeqArg (pureFns .verified eager env) d aE TA ((domE.instantiateLevelParams Ks Us).instantiateList accE.reverse) = .ok true →
            Runs P env fe s₃ (inferSpineRH lr mt on probe put bodyW k fe d body (acc.push a) rest)
              (fun st res => ∃ v, st.decodeE res = some v ∧ Expr.WScoped d v ∧
                inferSpine (pureFns .verified eager env) d ((Expr.forallE domE bodyE).instantiateLevelParams Ks Us) accE.reverse (aE :: restE) = .ok v) := by
          intro s₃ TA hs₃ hx03 hinf hdef
          refine (ih restE body bodyE (acc.push a) (accE ++ [aE]) s₃ hs₃ (hS.trans hx03) (decodeE_ext hx03 hbody) ?_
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
            rw [show (Expr.forallE domE bodyE).instantiateLevelParams Ks Us = .forallE (domE.instantiateLevelParams Ks Us) (bodyE.instantiateLevelParams Ks Us) from rfl,
              inferSpine_pi_step' hinf hdef]
            rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hpure
            exact hpure
        refine Runs.bind_read (fun b s' h => (lamArg_ok hprobe h).1) (fun w hw => ?_)
        have hw := (lamArg_ok hprobe hw).2
        cases w
        case true =>
          obtain ⟨lt, lb, hla⟩ := hw rfl
          obtain ⟨Lt, Lb, rfl, -, -⟩ := decodeE_view_lam hs.wf haE hla
          simp only [↓reduceIte]
          refine Runs.bind (hlr hs hS hdom hacc) ?_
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
            have hdef : defeqArg (pureFns .verified eager env) d (.lam Lt Lb) TA ((domE.instantiateLevelParams Ks Us).instantiateList accE.reverse) = .ok true := by
              rcases hans with ⟨-, h⟩ | ⟨-, -, WE, hWE, h⟩
              · simp only at heq h
                rw [heq, hdom2] at h
                injection h with h
                rw [h]; exact hrefl _ _ _
              · rw [hdom2] at hWE
                injection hWE with hWE
                rw [defeqArg_lam, hWE]; exact h.2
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
        refine Runs.bind_read (fun b s' h => (hmt hs₁ (hS.trans hx₁) hdom₁ hacc₁ hclacc b s' h).1) ?_
        intro b hb0
        have hmatch := (hmt hs₁ (hS.trans hx₁) hdom₁ hacc₁ hclacc b s₁ hb0).2
        cases b
        ·
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine Runs.bind (hlr hs₁ (hS.trans hx₁) hdom₁ hacc₁) ?_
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
          have hTAeq : TA = (domE.instantiateLevelParams Ks Us).instantiateList accE.reverse := by
            have h := hmatch rfl
            rw [hTA] at h
            exact Option.some.inj h
          exact hnext s₁ TA hs₁ hx₁ hinf (by rw [hTAeq]; exact hrefl _ _ _)
      ·
        rename_i hne
        have hneE : ∀ p q, tyE.instantiateLevelParams Ks Us ≠ .forallE p q := by
          intro p q hE
          cases tyE <;> simp only [Expr.instantiateLevelParams, reduceCtorEq] at hE
          obtain ⟨_, _, hv', _⟩ := decodeE_forallE_inv hty
          rw [hv] at hv'
          cases hv'
          exact hne _ _ rfl
        refine Runs.bind (hlr hs hS hty hacc) ?_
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
            refine (inferSpineEH_sim henv hI hk (a :: rest) (aE :: restE) w _ #[] [] s₂ hs₂ hW (by simp) ?_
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
          refine (inferSpineWH_sim henv hI hk hprobe hput hlaw rest restE body bodyE #[a] [aE] s₄ hs₄ (decodeE_ext (hx₃.trans hx₄) hbody) ?_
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

/-! ## The body -/

/-- **What the body's four functions are asked.** -/
structure RawOK (P env : Env) (fe : EnvV) (F : RawFns) : Prop where
  first : ∀ {h : H} {s s' : RState} {b : Bool}, F.first fe h s = .ok (b, s') → s' = s
  mark : ∀ {h : H} {s₀ : RState}, KOKL P env fe s₀ → Runs P env fe s₀ (F.mark h) (fun _ _ => True)
  lr : ∀ {S : Store} {h : H} {N : Name} {Us : List Level} {ci : ConstantInfo}, S.decodeE h = some (.const N Us) → P.find? N = some ci →
    Us.length = ci.toConstantVal.levelParams.length → LrPiece P env fe (F.lr fe h) S ci.toConstantVal.levelParams Us
  mt : ∀ {S : Store} {h : H} {N : Name} {Us : List Level} {ci : ConstantInfo}, S.decodeE h = some (.const N Us) → P.find? N = some ci →
    Us.length = ci.toConstantVal.levelParams.length → MtPiece P env fe (F.mt fe h) S ci.toConstantVal.levelParams Us

theorem rawTyH_says {first : EnvV → H → RM Bool} (hf : ∀ {h : H} {s s' : RState} {b : Bool}, first fe h s = .ok (b, s') → s' = s) {h : H} {s s' : RState}
    {o : Option H} (hs : KOKL P env fe s) {X : Expr} (hh : s.store.decodeE h = some X) (hr : rawTyH first fe h s = .ok (o, s')) :
    s' = s ∧ ∀ ty, o = some ty → ∃ N Us ci, X = .const N Us ∧ P.find? N = some ci ∧ Us.length = ci.toConstantVal.levelParams.length ∧
      s.store.decodeE ty = some ci.toConstantVal.type := by
  have none' : ∀ {s'' : RState} {o' : Option H}, (pure none : RM (Option H)) s = .ok (o', s'') → s'' = s ∧ ∀ ty, o' = some ty → False := by
    intro s'' o' h1
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp h1
    exact ⟨rfl, fun _ h2 => nomatch h2⟩
  unfold rawTyH at hr
  obtain ⟨v, s₁, hv, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hv, rfl⟩ := viewE_ok.mp hv
  cases v with
  | const n us =>
    obtain ⟨b, s₂, h1, hr⟩ := RM.bind_ok.mp hr
    obtain rfl := hf h1
    cases b with
    | false => obtain ⟨h2, h3⟩ := none' hr; exact ⟨h2, fun ty e => (h3 ty e).elim⟩
    | true =>
      simp only [↓reduceIte] at hr
      obtain ⟨kt, s₃, h2, hr⟩ := RM.bind_ok.mp hr
      obtain rfl := keptTypeH_read false _ _ _ _ h2
      cases kt with
      | some _ => obtain ⟨h4, h3⟩ := none' hr; exact ⟨h4, fun ty e => (h3 ty e).elim⟩
      | none =>
        obtain ⟨sg, s₄, h3, hr⟩ := RM.bind_ok.mp hr
        obtain ⟨rfl, rfl⟩ : sg = s₃ ∧ s₄ = s₃ := by
          have := Except.ok.inj h3; exact ⟨(Prod.mk.inj this).1.symm, (Prod.mk.inj this).2.symm⟩
        have hr2 : (match fe.base.findH s₄.store n, s₄.store.viewLs? us with
            | some c, some vs => (pure (if vs.length ≠ 0 ∧ vs.length = c.cv.lps.length ∧ s₄.store.hasLP c.cv.type = true ∧ s₄.store.lbr c.cv.type = 0 ∧
                ownLevels s₄.store vs c.cv.lps = false then some c.cv.type else none) : RM (Option H))
            | _, _ => pure none) s₄ = .ok (o, s') := hr
        clear hr
        cases hc : fe.base.findH s₄.store n with
        | none => rw [hc] at hr2; obtain ⟨h4, h3⟩ := none' hr2; exact ⟨h4, fun ty e => (h3 ty e).elim⟩
        | some c =>
        cases hvs : s₄.store.viewLs? us with
        | none => rw [hc, hvs] at hr2; obtain ⟨h4, h3⟩ := none' hr2; exact ⟨h4, fun ty e => (h3 ty e).elim⟩
        | some vs =>
          rw [hc, hvs] at hr2
          obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr2
          refine ⟨rfl, fun ty e => ?_⟩
          split at e
          · rename_i hcond
            obtain rfl := Option.some.inj e
            obtain ⟨N, Us, rfl, hN, hUs⟩ : ∃ N Us, X = .const N Us ∧ s'.store.decodeN n = some N ∧ s'.store.decodeLs us = some Us := by
              have hd := decodeE_of_view hs.wf hv
              simp only at hd
              rw [hh] at hd
              obtain ⟨N, Us, a, b, c⟩ := opt2_eq_some.mp hd.symm
              exact ⟨N, Us, c.symm, a, b⟩
            have hP := hs.base.find n N hN
            obtain ⟨-, ci, hci⟩ := EnvOK.findH_dec hs.base hc
            rw [hc, Option.bind_some, hci] at hP
            obtain ⟨ls, hl1, -, hl2⟩ := decodeLs_inv hUs
            rw [hvs] at hl1; cases hl1
            have h5 := EnvGrow.decCI_cv hci
            obtain ⟨-, h6, h7⟩ := M3c.rd_decCV h5
            refine ⟨N, Us, ci, rfl, hP.symm, ?_, h7⟩
            rw [← decodeLList_length hl2, hcond.2.1, M3c.rd_mapM_length h6]
          · cases e
  | _ => obtain ⟨h4, h3⟩ := none' hr; exact ⟨h4, fun ty e => (h3 ty e).elim⟩

theorem rawHeadH_says {first : EnvV → H → RM Bool} (hf : ∀ {h : H} {s s' : RState} {b : Bool}, first fe h s = .ok (b, s') → s' = s) {e h : H} {s s' : RState}
    {o : Option H} (hs : KOKL P env fe s) {X : Expr} (hh : s.store.decodeE h = some X) {n : Nat} (hr : rawHeadH first eager fe e h n s = .ok (o, s')) :
    s' = s ∧ ∀ ty, o = some ty → eager = false ∧ ∃ N Us ci, X = .const N Us ∧ P.find? N = some ci ∧ Us.length = ci.toConstantVal.levelParams.length ∧
      s.store.decodeE ty = some ci.toConstantVal.type := by
  unfold rawHeadH at hr
  cases eager with
  | true => obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr; exact ⟨rfl, fun _ h1 => nomatch h1⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hr
    obtain ⟨sg, s₁, h1, hr2⟩ := RM.bind_ok.mp hr
    clear hr
    obtain ⟨rfl, rfl⟩ : sg = s ∧ s₁ = s := by
      have := Except.ok.inj h1; exact ⟨(Prod.mk.inj this).1.symm, (Prod.mk.inj this).2.symm⟩
    split at hr2
    · obtain ⟨h2, h3⟩ := rawTyH_says hf hs hh hr2
      exact ⟨h2, fun ty e => ⟨rfl, h3 ty e⟩⟩
    · obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr2; exact ⟨rfl, fun _ h1 => nomatch h1⟩

/-- The type of a constant by con-leche's rule. -/
theorem infer_const {d : Nat} {N : Name} {Us : List Level} {ci : ConstantInfo} (hf : env.find? N = some ci) (hl : Us.length = ci.toConstantVal.levelParams.length) :
    inferTypeCore .verified eager env d (.const N Us) = .ok (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams Us) := by
  rw [inferTypeCore_unfold]
  simp only [inferBody, hf, hl, ↓reduceIte]
  rfl

theorem inferBodyRH_sim {F : RawFns} (hF : RawOK P env fe F) (henv : EnvWF env) (hI : IfaceOK P env fe) (hJ : ProjIfaceOK P env fe) (hk : KnotSpec P env fe eager k) :
    BodyRuns P env fe (inferBodyRH F eager k fe) (fun d e => inferBody (pureFns .verified eager env) env d e) := by
  intro s₀ d i e hs hd hw
  have hr := hk.toRec
  have hW := inferBodyWH_sim henv hI hJ hk s₀ d i e hs hd hw
  unfold inferBodyRH
  unfold inferBodyWH at hW
  refine Runs.viewE_bind (fun v hv => ?_)
  cases v with
  | app f a =>
    have hd' := decodeE_of_view hs.wf hv
    simp only at hd'
    rw [hd] at hd'
    obtain ⟨Fe, A, -, -, rfl⟩ := opt2_eq_some.mp hd'.symm
    refine Runs.bind (hI.getAppFnH hs hd) (fun h s₁ _ hs₁ hx₁ hh => ?_)
    refine Runs.bind (hI.getAppArgsH hs₁ (decodeE_ext hx₁ hd)) (fun args s₂ _ hs₂ hx₂ hargs => ?_)
    have hh2 := decodeE_ext hx₂ hh
    have hread := fun o s' (ho : rawHeadH F.first eager fe i h args.length s₂ = .ok (o, s')) => rawHeadH_says hF.first hs₂ hh2 ho
    refine Runs.bind_read (fun o s' ho => (hread o s' ho).1) (fun o ho => ?_)
    have hsay := (hread o s₂ ho).2
    cases o with
    | none =>
      dsimp only
      refine Runs.bind (hr.infer s₂ d h _ hs₂ hh2 (Expr.WScoped.getAppFn hw)) (fun tf s₃ _ hs₃ hx₃ htf => ?_)
      obtain ⟨TF, hTF, hwTF, hopTF⟩ := htf
      refine (inferSpineAH_sim henv hI hr (keptTypeH_read eager) (putUM_infer_ok henv)
        (fun s d W a A hs ha hw hW hl => inferLamKH_runs henv hs ha hw hW hl (inferLamWH_runs henv hI hk probeU_read hs ha hw (Or.inr hW)))
        hs₃ hTF (map_decodeE_ext hx₃ hargs) hwTF (Expr.WScoped.getAppArgs hw)).mono (fun st res _ hres => ?_)
      obtain ⟨v, hv, hwv, hop⟩ := hres
      exact ⟨v, hv, hwv, inferSpine_sound_body d Fe A v (by rw [hopTF]; exact hop)⟩
    | some ty =>
      obtain ⟨rfl, N, Us, ci, hX, hP, hl, hty⟩ := hsay ty rfl
      dsimp only
      have hE : env.find? N = some ci := hs₂.tabC.keep N ci hP
      rw [hX] at hh2
      have hopTF : (pureFns .verified false env).infer d (.const N Us) = .ok (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams Us) :=
        infer_const hE hl
      have hwTF : Expr.WScoped d (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams Us) :=
        inferTypeCore_WScoped henv (infer_const (eager := false) hE hl) (by simp [Expr.WScoped])
      refine Runs.bind (hF.mark hs₂) (fun _ s₃ _ hs₃ hx₃ _ => ?_)
      refine (inferSpineRH_sim henv hI hr (keptTypeH_read false) (putUM_infer_ok henv)
        (fun s d W a A hs ha hw hW hl => inferLamKH_runs henv hs ha hw hW hl (inferLamWH_runs henv hI hk probeU_read hs ha hw (Or.inr hW))) (hF.lr hh2 hP hl) (hF.mt hh2 hP hl)
        args _ ty _ #[] [] s₃ hs₃ hx₃ (decodeE_ext hx₃ hty) (by simp)
        (map_decodeE_ext hx₃ hargs) (by simpa [Expr.instantiateList_nil] using hwTF) (by simp) (by simp)
        (Expr.WScoped.getAppArgs hw)).mono (fun st res _ hres => ?_)
      obtain ⟨v, hv, hwv, hop⟩ := hres
      exact ⟨v, hv, hwv, inferSpine_sound_body d Fe A v (by rw [hX, hopTF]; exact hop)⟩
  | letE ty v b =>
    refine fun r s' hrun => hW r s' ?_
    exact RM.bind_ok.mpr ⟨_, _, viewE_ok.mpr ⟨hv, rfl⟩, hrun⟩
  | _ =>
    refine fun r s' hrun => hW r s' ?_
    exact RM.bind_ok.mpr ⟨_, _, viewE_ok.mpr ⟨hv, rfl⟩, hrun⟩

theorem inferBodyRH_link {F : RawFns} (hF : RawOK P env fe F) (henv : EnvWF env) :
    ∀ eager k, KnotSpec P env fe eager k → BodySpec P env fe (fun d e => inferBodyRH F eager k fe d e) (inferTypeCore .verified eager env) := by
  intro eager k hk
  refine bodySpec_of_runs ?_
  intro s₀ d i e hs hd hw r s' hr
  obtain ⟨h1, h2, v, hv, hwv, hop⟩ := inferBodyRH_sim hF henv ifaceOK_holds projIfaceOK_holds hk s₀ d i e hs hd hw r s' hr
  exact ⟨h1, h2, v, hv, hwv, by rw [inferTypeCore_unfold]; exact hop⟩

end ConLecheX86.Link
