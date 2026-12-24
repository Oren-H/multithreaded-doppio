module

public import ConLecheX86.Hand.Link.ProjLazy
public import ConLecheX86.F2.Models.Head.ProjOne
public import ConLecheX86.F2.Models.Head.ForceLink
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Shift
import ConLeche.Verify.InstLevels

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Link

/-- **What is asked of the one walk** for levels and values. -/
def LrRuns (P env : Env) (fe : EnvV) (lr : Handle → Handle → Array Handle → RM Handle) : Prop :=
  ∀ {s₀ : RState} {t L : Handle} {args : Array Handle} {T T' : Expr} {As : Array Expr}, KOKL P env fe s₀ → s₀.store.decodeE t = some T → L ≠ 0 →
    LvR s₀.store env L T T' → T.looseBVarsBounded args.size = true → ArgsDec s₀.store args As →
    Runs P env fe s₀ (lr L t args) (fun st r => st.decodeE r = some (T'.instantiateList As.toList.reverse))

end ConLecheX86.Link.Head

namespace ConLecheX86.Hand.Link.ProjLazy

open ConLeche ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Link Std.WP
open ConLecheX86.Hand.Model.ProjLazy ConLecheX86.Hand.Link.ProjOneDelta
open ConLecheX86.Link.Head (LrRuns LvR dec_bounds)

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH}

/-- The body under `n` lambdas has at most `n` loose variables more than the term. -/
theorem peelLams_bounded : ∀ {n m : Nat} {T B : Expr}, T.looseBVarsBounded m = true → peelLams n T = some B → B.looseBVarsBounded (m + n) = true
  | 0, m, T, B, h, hp => by
    simp only [peelLams, Option.some.injEq] at hp; subst hp; exact h
  | n + 1, m, T, B, h, hp => by
    cases T with
    | lam ty body =>
      simp only [peelLams] at hp
      simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
      have := peelLams_bounded h.2 hp
      rwa [show m + (n + 1) = m + 1 + n by lia]
    | _ => simp [peelLams] at hp

/-- The field of a constructor's application is one of its arguments. -/
theorem reduceProjCore_bounded {n i : Nat} {SN K : Name} {us : List Level} {B m : Expr} (hB : B.looseBVarsBounded n = true) (hK : B.getAppFn = .const K us)
    (h : reduceProjCore .verified env SN i B = some m) : m.looseBVarsBounded n = true := by
  rw [reduceProjCore_head hK] at h
  split at h
  · split at h
    · rename_i hc
      split at h
      · simp only [Option.some.injEq] at h
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia), Option.getD_some] at h
        rw [← h]
        exact looseBVarsBounded_getAppArgs hB _ (List.getElem_mem _)
      · cases h
    · cases h
  · cases h

/-- `oneWalkH` reads the state; where it says yes, the constant cache does not hold the constant. -/
theorem oneWalkH_run {h f : Handle} {s s' : RState} {w : Bool} (hr : oneWalkH fe h f s = .ok (w, s')) :
    s' = s ∧ (w = true → s.constVal.get? h = none) := by
  unfold oneWalkH at hr
  obtain ⟨o, s₁, h1, h2⟩ := RM.bindA_ok.mp hr
  rw [probeConstVal_run] at h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
  cases hk : s.constVal.get? h with
  | some v =>
    rw [hk] at h2
    obtain ⟨rfl, rfl⟩ := RM.pureA_ok.mp h2
    exact ⟨rfl, fun h => nomatch h⟩
  | none =>
    rw [hk] at h2
    refine ⟨?_, fun _ => rfl⟩
    dsimp only at h2
    obtain ⟨v, s₂, h3, h4⟩ := RM.bindA_ok.mp h2
    obtain ⟨-, rfl⟩ := Red.view_ok.mp h3
    cases v
    case const => exact (Prod.mk.inj (Except.ok.inj h4)).2.symm
    all_goals exact (RM.pureA_ok.mp h4).2

/-- **`proj_lazy` from the head, with the one walk**: with `h` the head of `pe` and `na` its argument count, a field answered decodes to the full-mode pure step's
continuation at `.proj SN i PE`. -/
theorem projLazyAtOH_runs {LR : Handle → Handle → Array Handle → RM Handle} (hLR : LrRuns P env fe LR) (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {s₀ : RState} {d i na : Nat}
    {sn pe h : Handle} {SN : Name} {PE : Expr} (hs : KOKL P env fe s₀)
    (hsn : s₀.store.decodeN sn = some SN) (hpe : s₀.store.decodeE pe = some PE) (hw : Expr.WScoped d PE)
    (hh : s₀.store.decodeE h = some PE.getAppFn) (hna : na = PE.getAppArgs.length) :
    RunsA P env fe s₀ (projLazyAtOH LR fe eager sn i pe h na) (PLAns eager env d SN i PE) := by
  unfold projLazyAtOH
  refine RunsA.bind_read (fun a s₁ h => (Red.view_ok.mp h).2) ?_
  intro v hvr
  have hv := (Red.view_ok.mp hvr).1
  cases v
  case const c us =>
    obtain ⟨C, US, hCeq, hC, hUS⟩ := decodeE_const_of_view hv hh
    have hPE : PE = Expr.mkAppN (.const C US) PE.getAppArgs := by
      rw [← hCeq]; exact (Expr.mkAppN_getApp PE).symm
    dsimp only
    refine RunsA.bind_read (fun a s₁ h => (Link.M3c.rd_levelsNilQH_ok.mp h).2) ?_
    intro l1 hl1
    have hl1' : l1 = US.isEmpty := by
      rw [(Link.M3c.rd_levelsNilQH_ok.mp hl1).1, Link.M3c.rd_levelsNil hUS]
    split
    · exact PLAns.none' hs
    rename_i hT2
    refine RunsA.bind_read (fun a s₁ h => (Link.M3c.rd_levelsNilQH_ok.mp h).2) ?_
    intro l2 hl2
    have hl2' : l2 = US.isEmpty := by
      rw [(Link.M3c.rd_levelsNilQH_ok.mp hl2).1, Link.M3c.rd_levelsNil hUS]
    split
    · exact PLAns.none' hs
    rename_i hT1
    have hn1 : PE.getAppArgs.length = 1 → US = [] → ¬ UnOpName C := by
      intro h1 hU hCs
      refine hT1 ⟨by lia, by rw [hl2', hU]; rfl, ?_⟩
      have hI : ∀ k : WkN, M3c.wkIs fe c k = (C == k.name) := fun k => nameIs_iff hs.wf hs.view.wk hC k
      rw [hI, hI]
      rcases hCs with h | h
      · exact .inl (by rw [h]; exact beq_self_eq_true _)
      · exact .inr (by rw [h]; exact beq_self_eq_true _)
    have hn2 : PE.getAppArgs.length = 2 → US = [] → ¬ BinOpName C := by
      intro h1 hU hb
      exact hT2 ⟨by lia, by rw [hl1', hU]; rfl, opNameH_of hs hC (.inl hb)⟩
    refine RunsA.bind_read (fun a s₁ h => (Red.findC_ok.mp h).2) ?_
    intro o ho
    have hfv := Link.M3c.rd_findV hs.view hC
    rw [← (Red.findC_ok.mp ho).1] at hfv
    cases o with
    | none => exact PLAns.none' hs
    | some ci =>
      obtain ⟨CI, hCI, hfind⟩ := hfv
      have hdc := Link.M3c.rd_decCI hCI
      cases ci
      case defnInfo cvh x hint =>
        obtain ⟨cv, val, hcv, hx, rfl⟩ := hdc
        dsimp only
        refine RunsA.bind_read (fun a s₁ h => (Red.lsLen_ok.mp h).2) ?_
        intro nus hnus
        have hnus' : nus = US.length := lsLen_of_decodeLs hUS (Red.lsLen_ok.mp hnus).1
        have hlps : cv.levelParams.length = cvh.lps.length :=
          Link.M3c.rd_mapM_length (Link.M3c.rd_decCV hcv).2.1
        split
        · rename_i hlen
          have hlv : US.length = cv.levelParams.length := by lia
          · have hh' : s₀.store.decodeE h = some (.const C US) := by rw [hh, hCeq]
            refine RunsA.bind_read (fun a s₁ h => (Prod.mk.inj (Except.ok.inj h)).2.symm) ?_
            intro kv hkv
            rw [probeConstVal_run] at hkv
            replace hkv := (Prod.mk.inj (Except.ok.inj hkv)).1
            obtain ⟨T, hT, hTl⟩ : ∃ T, s₀.store.decodeE (kv.getD x) = some T ∧
                lvE kv cv.levelParams US T = val.instantiateLevelParams cv.levelParams US := by
              cases kv with
              | none => exact ⟨val, hx, rfl⟩
              | some v =>
                obtain ⟨n', us', cv', val', hint', hk', -, hf', hi, -⟩ := hs.constVal h v hkv
                rw [hh'] at hk'
                simp only [Option.some.injEq, Expr.const.injEq] at hk'
                obtain ⟨rfl, rfl⟩ := hk'
                rw [hfind] at hf'
                simp only [Option.some.injEq, ConstantInfo.defnInfo.injEq] at hf'
                obtain ⟨rfl, rfl, rfl⟩ := hf'
                exact ⟨_, hi, rfl⟩
            refine RunsA.bind_read (fun a s₂ h => (peelLamsH_run _ hT h).1) ?_
            intro ob hob
            have hpl := (peelLamsH_run _ hT hob).2
            cases ob with
            | none => exact PLAns.none' hs
            | some b =>
              obtain ⟨B, hB, hpB⟩ := hpl b rfl
              have hTf : T.hasFvar = false := by
                have h := (unfoldDefinition_value_wf henv hfind US).1
                rw [← hTl] at h
                cases kv with
                | some _ => exact h
                | none => rwa [lvE, ConLeche.Expr.hasFvar_instantiateLevelParams] at h
              have hTb : T.looseBVarsBounded 0 = true := by
                have h := (unfoldDefinition_value_wf henv hfind US).2
                rw [← hTl] at h
                cases kv with
                | some _ => exact h
                | none => rwa [lvE, ConLeche.Expr.looseBVarsBounded_instantiateLevelParams] at h
              have hbB : B.looseBVarsBounded na = true := by simpa using peelLams_bounded hTb hpB
              have hwB : Expr.WScoped d B := peelLams_WScoped (Expr.WScoped.of_not_hasFvar hTf) hpB
              dsimp only
              refine RunsA.bind_read (fun a s h => (Red.view_ok.mp h).2) ?_
              intro vb hvb
              split
              · exact PLAns.none' hs
              rename_i hnl
              refine RunsA.bind (reduceProjCoreH_runs henv hs hsn hB hwB) ?_
              intro of s₂ hr₂ hs₂ hx₂ ⟨O, hO, hrel⟩
              have hcv₂ : s₂.constVal.get? h = kv := by
                rw [reduceProjCoreH_constVal (Red.view_ok.mp hvb).1 (fun w hw => hnl w hw) hr₂, hkv]
              cases of with
              | none => exact PLAns.none' hs₂
              | some f0 =>
                cases O with
                | none => exact absurd hrel id
                | some m =>
                  replace hO := Except.ok.inj hO
                  obtain ⟨hm, hwm⟩ := hrel
                  dsimp only
                  refine RunsA.bind_read (fun a s h => (Red.appFn_ok.mp h).2) ?_
                  intro hb' hhb
                  have hHB := appFnS_decode (decodeE_ext hx₂ hB) (Red.appFn_ok.mp hhb).1
                  refine RunsA.bind_read (fun a s h => (Red.view_ok.mp h).2) ?_
                  intro vk hvkr
                  have hvk := (Red.view_ok.mp hvkr).1
                  cases vk
                  case const kk us' =>
                    obtain ⟨K, US', hKeq, hK, hUS'⟩ := decodeE_const_of_view hvk hHB
                    dsimp only
                    split
                    · exact PLAns.none' hs₂
                    rename_i hT3
                    have hBeq : B = Expr.mkAppN (.const K US') B.getAppArgs := by
                      rw [← hKeq]; exact (Expr.mkAppN_getApp B).symm
                    have hO' : reduceProjCore .verified env SN i
                        (Expr.mkAppN (.const K US') B.getAppArgs) = some m := by
                      rw [← hBeq]; exact hO
                    have hctor := reduceProjCore_ctor hO'
                    obtain ⟨vs, xs, hBL, hxl, hvs⟩ := lvE_spine kv cv.levelParams US K US' B.getAppArgs
                    rw [← hBeq] at hBL
                    have hOL := lvE_proj (kv := kv) (ks := cv.levelParams) (us := US) hBeq hO
                    have hwmL : Expr.WScoped d (lvE kv cv.levelParams US m) := by
                      cases kv with
                      | some _ => exact hwm
                      | none => exact WScoped_instLP _ _ hwm
                    have hwBL : Expr.WScoped d (lvE kv cv.levelParams US B) := by
                      cases kv with
                      | some _ => exact hwB
                      | none => exact WScoped_instLP _ _ hwB
                    have hk1 : xs.length = 1 → vs = [] → ¬ UnOpName K := by
                      intro _ _ hKs
                      rcases hKs with h | h
                      · refine hT3 (Or.inl ?_)
                        have hI : M3c.wkIs fe kk .natSuccName = (K == natSuccName) :=
                          nameIs_iff hs₂.wf hs₂.view.wk hK .natSuccName
                        rw [hI, h]; exact beq_self_eq_true _
                      · exact hT3 (Or.inr (opNameH_of hs₂ hK (.inr h)))
                    have hk2 : xs.length = 2 → vs = [] → ¬ BinOpName K := by
                      intro _ _ hb
                      exact hT3 (Or.inr (opNameH_of hs₂ hK (.inl hb)))
                    have hpBL : peelLams na (val.instantiateLevelParams cv.levelParams US) =
                        some (lvE kv cv.levelParams US B) := by
                      rw [← hTl]; exact lvE_peel hpB
                    have hpB' : peelLams PE.getAppArgs.length (val.instantiateLevelParams cv.levelParams US) =
                        some (lvE kv cv.levelParams US B) := by
                      rw [← hna]; exact hpBL
                    have hstep := stepW_proj_oneDelta (eager := eager) (d := d) (i := i) (SN := SN) hfind hlv hpB'
                      hBL hctor hn1 hn2 hk1 hk2 hOL
                    rw [← hPE] at hstep
                    have hwas : ∀ v ∈ PE.getAppArgs.reverse, Expr.WScoped d v :=
                      fun v hv => Expr.WScoped.getAppArgs hw v (List.mem_reverse.mp hv)
                    split
                    ·
                      rename_i h0
                      refine RunsA.bind (atLevelsH_runs hs₂ (decodeE_ext hx₂ hh') hfind hm) ?_
                      intro f₁ s₃ _ hs₃ hx₃ hf₁
                      rw [hcv₂] at hf₁
                      refine RunsA.pure' hs₃ ?_
                      intro f hf
                      cases hf
                      have hnil : PE.getAppArgs = [] := List.eq_nil_of_length_eq_zero (by lia)
                      refine ⟨_, hf₁, hwmL, ?_⟩
                      rw [hstep, hnil, List.reverse_nil, Expr.instantiateList_nil]
                    ·
                      refine RunsA.bind (askSeenH_runs hs₂ pe) ?_
                      intro a s₃ hr₃ hs₃ hx₃ _
                      have hcv₃ : s₃.constVal.get? h = kv := by rw [askSeenH_constVal hr₃, hcv₂]
                      split
                      · exact PLAns.none' hs₃
                      have hx₀₃ := hx₂.trans hx₃
                      refine RunsA.bind_read (fun _ _ h => (oneWalkH_run h).1) ?_
                      intro w hw1
                      split
                      ·
                        rename_i hc
                        obtain ⟨ha0, rfl⟩ : a = 0 ∧ w = true := by simpa using hc
                        have hk0 := (oneWalkH_run hw1).2 rfl
                        rw [hcv₃] at hk0
                        subst hk0
                        refine RunsA.bind (Red.appArgsArr_runs hs₃ (decodeE_ext hx₀₃ hpe)) ?_
                        intro args s₄ _ hs₄ hx₄ ⟨As, hAs, hAsL⟩
                        have hx₀₄ := hx₀₃.trans hx₄
                        have hh₄ := decodeE_ext hx₀₄ hh'
                        have hsz : args.size = na := by
                          have h1 : As.size = args.size := by first | exact hAs.1 | exact hAs.1.symm
                          rw [← h1, hna, ← hAsL, Array.length_toList]
                        have hL : RunsA P env fe s₄ (asks (LR h f0 args)) (fun st r => st.decodeE r =
                            some ((m.instantiateLevelParams cv.levelParams US).instantiateList As.toList.reverse)) :=
                          RunsA.asks <| hLR hs₄.asked (decodeE_ext (hx₃.trans hx₄) hm) (dec_bounds hs₄.wf hh₄).1
                            (.inr ⟨(dec_bounds hs₄.wf hh₄).1, C, US, cv, val, hint, hh₄, hfind, hlv, rfl⟩)
                            (by rw [hsz]; exact reduceProjCore_bounded hbB hKeq hO) hAs
                        refine RunsA.bind hL ?_
                        intro r s₅ _ hs₅ hx₅ hr
                        refine RunsA.pure' hs₅ ?_
                        intro f hf
                        cases hf
                        rw [hAsL] at hr
                        exact ⟨_, hr, Expr.WScoped.instantiateList hwas 0 hwmL, hstep⟩
                      unfold twoWalksH
                      refine RunsA.bind (partsAtH_runs (na := na) (a := a) hs₃ (decodeE_ext hx₀₃ hh') hfind hlv
                        (decodeE_ext hx₀₃ hB) (decodeE_ext hx₃ hm) (by rw [hcv₃]; exact hpBL)) ?_
                      intro op s₄ _ hs₄ hx₄ hparts
                      rw [hcv₃] at hparts
                      cases op with
                      | none => exact PLAns.none' hs₄
                      | some p =>
                      obtain ⟨b', f'⟩ := p
                      obtain ⟨hpf, hpb⟩ := hparts b' f' rfl
                      dsimp only
                      have hx₀₄ := hx₀₃.trans hx₄
                      refine RunsA.bind (Red.appArgsArr_runs hs₄ (decodeE_ext hx₀₄ hpe)) ?_
                      intro args s₅ _ hs₅ hx₅ ⟨As, hAs, hAsL⟩
                      have hsz : na = As.size := by rw [hna, ← hAsL, Array.length_toList]
                      have hext : (As.extract 0 na).toList = PE.getAppArgs := by
                        rw [hsz, Array.extract_size]; exact hAsL
                      split
                      ·
                        rename_i ha0
                        refine RunsA.bind (askRangeH_runs hs₅ (decodeE_ext hx₅ (hpf ha0)) hAs) ?_
                        intro r s₆ _ hs₆ hx₆ hr
                        refine RunsA.pure' hs₆ ?_
                        intro f hf
                        cases hf
                        rw [hext] at hr
                        exact ⟨_, hr, Expr.WScoped.instantiateList hwas 0 hwmL, hstep⟩
                      ·
                        rename_i ha0
                        have hwh : ∀ d', whnf .verified eager env d' PE =
                            .ok ((lvE kv cv.levelParams US B).instantiateList PE.getAppArgs.reverse) := by
                          intro d'
                          have h1 := whnf_oneDelta (mode := .verified) (eager := eager) (d := d') hfind hlv hpB'
                            hBL hctor hn1 hn2 hk1 hk2
                          rw [← hPE] at h1
                          exact h1
                        refine RunsA.bind (askRangeH_runs hs₅ (decodeE_ext hx₅ (hpb ha0)) hAs) ?_
                        intro e' s₆ _ hs₆ hx₆ he'
                        rw [hext] at he'
                        have hx₀₆ := hx₀₄.trans (hx₅.trans hx₆)
                        have hct : SlotCount P env eager s₆.store .whnf PE := fun _ he => by
                          have h1 := whnfLoop_oneDelta (mode := .verified) (eager := false) (d := d) 0 hfind hlv hpB'
                            hBL hctor hn1 hn2 hk1 hk2
                          rw [← hPE] at h1
                          exact Counted.of_run henv hw h1 (by rw [RoundBudget.ownRounds_eq]; decide)
                        refine RunsA.bind (putUM_runsA hs₆ henv (decodeE_ext hx₀₆ hpe) he' hw
                          (fun d' _ => by rw [slotOp_whnf]; exact hwh d') hct) ?_
                        intro u s₇ _ hs₇ hx₇ _
                        have hwe : Expr.WScoped d ((lvE kv cv.levelParams US B).instantiateList PE.getAppArgs.reverse) :=
                          Expr.WScoped.instantiateList hwas 0 hwBL
                        refine RunsA.mono (reduceProjCoreH_runs henv hs₇ (decodeN_ext (hx₀₆.trans hx₇) hsn)
                          (decodeE_ext hx₇ he') hwe) ?_
                        intro st o _ ⟨O, hO₂, hrel₂⟩ f hf
                        cases hf
                        cases O with
                        | none => exact absurd hrel₂ id
                        | some m₂ =>
                          obtain ⟨hm₂, hwm₂⟩ := hrel₂
                          have hs' : (if false = true then whnfCore .verified eager env d PE true
                              else whnf .verified eager env d PE) =
                                .ok ((lvE kv cv.levelParams US B).instantiateList PE.getAppArgs.reverse) := by
                            simp only [Bool.false_eq_true, ↓reduceIte]
                            exact hwh d
                          exact ⟨m₂, hm₂, hwm₂, by rw [stepW_proj hs' (Except.ok.inj hO₂)]⟩
                  all_goals exact PLAns.none' hs₂
        · exact PLAns.none' hs
      all_goals exact PLAns.none' hs
  all_goals exact PLAns.none' hs

theorem projLazyOH_runs {LR : Handle → Handle → Array Handle → RM Handle} (hLR : LrRuns P env fe LR) (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {s₀ : RState} {d i : Nat}
    {sn pe : Handle} {SN : Name} {PE : Expr} (hs : KOKL P env fe s₀)
    (hsn : s₀.store.decodeN sn = some SN) (hpe : s₀.store.decodeE pe = some PE) (hw : Expr.WScoped d PE) :
    RunsA P env fe s₀ (projLazyOH LR fe eager sn i pe) (PLAns eager env d SN i PE) := by
  unfold projLazyOH
  refine RunsA.bind_read (fun a s₁ h => (Red.view_ok.mp h).2) ?_
  intro v hvr
  have hv := (Red.view_ok.mp hvr).1
  cases v
  case app f a =>
    dsimp only
    refine RunsA.bind_read (fun a s₁ h => probeU_state h) ?_
    intro po _
    cases po with
    | some _ => exact PLAns.none' hs
    | none =>
      dsimp only
      refine RunsA.bind_read (fun a s₁ h => (Red.numArgs_ok.mp h).2) ?_
      intro na hna
      have hna' := numArgsS_decode hpe (Red.numArgs_ok.mp hna).1
      refine RunsA.bind_read (fun a s₁ h => (Red.appFn_ok.mp h).2) ?_
      intro hd hhd
      have hH := appFnS_decode hpe (Red.appFn_ok.mp hhd).1
      exact projLazyAtOH_runs hLR henv hk hs hsn hpe hw hH (by lia)
  case const c us =>
    dsimp only
    refine RunsA.bind_read (fun a s₁ h => probeU_state h) ?_
    intro po _
    cases po with
    | some _ => exact PLAns.none' hs
    | none =>
      dsimp only
      obtain ⟨C, US, rfl, -, -⟩ := decodeE_const_of_view hv hpe
      exact projLazyAtOH_runs hLR henv hk hs hsn hpe hw (by simpa [Expr.getAppFn] using hpe)
        (by simp [Expr.getAppArgs])
  all_goals exact PLAns.none' hs

end ConLecheX86.Hand.Link.ProjLazy
