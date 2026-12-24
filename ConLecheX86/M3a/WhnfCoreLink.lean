-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M3a.WhnfCore
public import ConLecheX86.M3a.IotaSpec
public import ConLecheX86.M3a.IotaLinkRec
public import ConLecheX86.M3b.ProjLemmas
public import ConLecheX86.M3k.Memo
public import ConLecheX86.M3k.Fresh
public import ConLeche.Verify.Cached.DiscC4
public import ConLeche.Verify.InferLemmas
public import ConLeche.Verify.StrLitExpr

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.WhnfCoreH Std.WP

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH}

/-! ## 0. The pure side: the easy terms, the stuck heads -/

/-- The six value kinds answer themselves (con-leche `whnfCoreBody`'s first six clauses). -/
theorem whnfCore_of_val {e : Expr}
    (h : (∃ u, e = .sort u) ∨ (∃ k t, e = .fvar k t) ∨ (∃ t b, e = .forallE t b) ∨
      (∃ t b, e = .lam t b) ∨ (∃ n us, e = .const n us) ∨ (∃ l, e = .lit l))
    (d : Nat) (c : Bool) : whnfCore .verified eager env d e c = .ok e := by
  rw [whnfCore_unfold]
  rcases h with ⟨u, rfl⟩ | ⟨k, t, rfl⟩ | ⟨t, b, rfl⟩ | ⟨t, b, rfl⟩ | ⟨n, us, rfl⟩ | ⟨l, rfl⟩ <;> rfl

/-- The pure step on a value is done at the value. -/
theorem stepW_of_val {e : Expr}
    (h : (∃ u, e = .sort u) ∨ (∃ k t, e = .fvar k t) ∨ (∃ t b, e = .forallE t b) ∨
      (∃ t b, e = .lam t b) ∨ (∃ n us, e = .const n us) ∨ (∃ l, e = .lit l))
    (d : Nat) (c : Bool) :
    whnfCoreStepW .verified (pureFns .verified eager env) env c d e = .ok (.done e) := by
  rcases h with ⟨u, rfl⟩ | ⟨k, t, rfl⟩ | ⟨t, b, rfl⟩ | ⟨t, b, rfl⟩ | ⟨n, us, rfl⟩ | ⟨l, rfl⟩ <;> rfl

/-- An easy node decodes to a value. -/
theorem val_of_easy {st : Store} {e : Handle} {v : NodeE} {E : Expr} (hv : st.viewE? e = some v)
    (he : easyN v = true) (hd : st.decodeE e = some E) :
    (∃ u, E = .sort u) ∨ (∃ k t, E = .fvar k t) ∨ (∃ t b, E = .forallE t b) ∨
      (∃ t b, E = .lam t b) ∨ (∃ n us, E = .const n us) ∨ (∃ l, E = .lit l) := by
  cases E with
  | bvar i => rw [decodeE_bvar_inv hd] at hv; cases hv; simp [easyN] at he
  | app F A =>
    obtain ⟨_, _, hv', -⟩ := decodeE_app_inv hd; rw [hv'] at hv; cases hv; simp [easyN] at he
  | letE T V B =>
    obtain ⟨_, _, _, hv', -⟩ := decodeE_letE_inv hd; rw [hv'] at hv; cases hv; simp [easyN] at he
  | proj n i x =>
    obtain ⟨_, _, hv', -⟩ := decodeE_proj_inv hd; rw [hv'] at hv; cases hv; simp [easyN] at he
  | sort u => exact Or.inl ⟨u, rfl⟩
  | fvar k t => exact Or.inr (Or.inl ⟨k, t, rfl⟩)
  | forallE t b => exact Or.inr (Or.inr (Or.inl ⟨t, b, rfl⟩))
  | lam t b => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, b, rfl⟩)))
  | const n us => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, us, rfl⟩))))
  | lit l => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))))

/-- A stuck head (con-leche `isStuckHeadC`) on a node of that kind. -/
theorem isStuckHeadC_of_view {st : Store} {h : Handle} {v : NodeE} {H : Expr}
    (hv : st.viewE? h = some v) (hs : Red.isStuckHeadN v = true) (hd : st.decodeE h = some H) :
    Cached.isStuckHeadC H = true := by
  cases H with
  | bvar i => rw [decodeE_bvar_inv hd] at hv; cases hv; simp [Red.isStuckHeadN] at hs
  | app F A =>
    obtain ⟨_, _, hv', -⟩ := decodeE_app_inv hd; rw [hv'] at hv; cases hv
    simp [Red.isStuckHeadN] at hs
  | lam T B =>
    obtain ⟨_, _, hv', -⟩ := decodeE_lam_inv hd; rw [hv'] at hv; cases hv
    simp [Red.isStuckHeadN] at hs
  | letE T V B =>
    obtain ⟨_, _, _, hv', -⟩ := decodeE_letE_inv hd; rw [hv'] at hv; cases hv
    simp [Red.isStuckHeadN] at hs
  | proj n i x =>
    obtain ⟨_, _, hv', -⟩ := decodeE_proj_inv hd; rw [hv'] at hv; cases hv
    simp [Red.isStuckHeadN] at hs
  | _ => rfl

/-- A stuck head answers itself. -/
theorem whnfCore_of_stuckHead {H : Expr} (hs : Cached.isStuckHeadC H = true) (d : Nat) (c : Bool) :
    whnfCore .verified eager env d H c = .ok H := by
  apply whnfCore_of_val
  cases H <;> simp_all [Cached.isStuckHeadC]

/-! ## 1. The parts (each against its pure function at the pure knot `pureFns .verified eager env`) -/

/-- A decoded constructor record comes from a constructor record on handles. -/
theorem decCI_ctorInfo_inv {st : Store} {ci : CInfoH} {cv' : ConstantVal} {nP nF : Nat} {T' : Name}
    (h : st.decCI ci = some (.ctorInfo cv' nP nF T')) :
    ∃ v T, ci = .ctorInfo v nP nF T := by
  cases ci with
  | ctorInfo v nP' nF' T =>
    cases h1 : st.decCV v <;> cases h2 : st.decodeN T <;> simp [Store.decCI, h1, h2] at h
    obtain ⟨-, rfl, rfl, -⟩ := h
    exact ⟨v, T, rfl⟩
  | axiomInfo v => cases h1 : st.decCV v <;> simp [Store.decCI, h1] at h
  | defnInfo v x hint =>
    cases h1 : st.decCV v <;> cases h2 : st.decodeE x <;> simp [Store.decCI, h1, h2] at h
  | thmInfo v => cases h1 : st.decCV v <;> simp [Store.decCI, h1] at h
  | indInfo v c =>
    cases h1 : st.decCV v <;> cases h2 : st.decCaps c <;> simp [Store.decCI, h1, h2] at h
  | recInfo v mI rP isK rs =>
    cases h1 : st.decCV v <;> cases h2 : rs.mapM st.decRule <;> simp [Store.decCI, h1, h2] at h

/-- con-leche `projCertAt env true`. -/
theorem projCertH_runs {s₀ : RState} {c : Handle} {args : List Handle} {K : Name} {As : List Expr}
    (hs : KOKL P env fe s₀) (hc : s₀.store.decodeN c = some K) (ha : s₀.store.decEs args = some As) :
    RunsA P env fe s₀ (projCertH fe c args) (fun _ b => b = projCertAt env true K As) := by
  unfold projCertH
  refine RunsA.bind_read (fun a s h => (Red.findC_ok.mp h).2) ?_
  intro oc hoc
  have hoc' := (Red.findC_ok.mp hoc).1
  subst hoc'
  have hfind := hs.view.find c K hc
  have hlen : args.length = As.length := (decEs_getElem ha).1
  simp only [projCertAt, if_true, projCert]
  cases hfv : fe.findV s₀.store c with
  | none =>
    rw [hfv] at hfind; simp only [Option.bind_none] at hfind; rw [← hfind]
    exact RunsA.pure' hs rfl
  | some ci =>
    have hsome := Link.findV_decCI_isSome hs.view hfv
    rw [hfv] at hfind; simp only [Option.bind_some] at hfind
    rw [← hfind]
    cases ci with
    | ctorInfo v nP nF T =>
      cases hcv : s₀.store.decCV v with
      | none => simp [Store.decCI, hcv] at hsome
      | some cv' =>
        cases hT : s₀.store.decodeN T with
        | none => simp [Store.decCI, hcv, hT] at hsome
        | some T' =>
          have hci : s₀.store.decCI (.ctorInfo v nP nF T) = some (.ctorInfo cv' nP nF T') := by
            simp [Store.decCI, hcv, hT]
          rw [hci]
          have hty : s₀.store.decodeE v.type = some cv'.type := by
            cases h1 : s₀.store.decodeN v.name <;> cases h2 : s₀.store.decNs v.lps <;>
              cases h3 : s₀.store.decodeE v.type <;> simp [Store.decCV, h1, h2, h3] at hcv
            subst hcv; rfl
          intro r s' hr
          simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
            Except.pure, Except.bind] at hr
          cases hr
          refine ⟨hs, Store.Ext.refl _, ?_⟩
          simp only [teleArityOk]
          rw [hlen]; exact peelPisS_isSome hs.wf _ hty
    | _ =>
      obtain ⟨CI, hCI⟩ := Option.isSome_iff_exists.mp hsome
      rw [hCI]
      refine RunsA.pure' hs ?_
      cases CI with
      | ctorInfo cvC nP nF T =>
        obtain ⟨_, _, hh0⟩ := decCI_ctorInfo_inv hCI
        cases hh0
      | _ => rfl

/-- con-leche `reduceProjCore`: the literal projection at a literal of bytes, else the projection rule. -/
theorem reduceProjCoreH_runs (henv : EnvWF env) {s₀ : RState} {d : Nat} {sn c : Handle} {i : Nat} {SN : Name}
    {C : Expr} (hs : KOKL P env fe s₀) (hsn : s₀.store.decodeN sn = some SN)
    (hc : s₀.store.decodeE c = some C) (hw : Expr.WScoped d C) :
    RunsA P env fe s₀ (reduceProjCoreH fe sn i c)
      (OptAns d (pure (reduceProjCore .verified env SN i C))) := by
  unfold reduceProjCoreH
  refine RunsA.bind_read (fun a s h => (Red.view_ok.mp h).2) ?_
  intro nv hnv'
  have hnv := (Red.view_ok.mp hnv').1
  split
  · rename_i w
    refine (Red.litProjH_runs henv hs hsn hnv hc).mono fun st o _ ho => ⟨_, rfl, ?_⟩
    have hred : reduceProjCore .verified env SN i C = litProj? env SN i C := by
      obtain ⟨l, hl⟩ : ∃ l, C = .lit l := by
        rcases decodeE_lit_of_view hnv hc with ⟨-, x, rfl, -⟩ | ⟨-, x, rfl, -⟩ <;> exact ⟨_, rfl⟩
      subst hl
      unfold reduceProjCore
      cases litProj? env SN i (.lit l) with
      | some e => rfl
      | none => cases env.findProj? SN i <;> rfl
    rw [hred]
    cases o with
    | none =>
      cases hq : litProj? env SN i C with
      | none => trivial
      | some x => rw [hq] at ho; exact ho.elim
    | some h =>
      cases hq : litProj? env SN i C with
      | none => rw [hq] at ho; exact ho.elim
      | some x => rw [hq] at ho; exact ⟨ho, Expr.WScoped.of_not_hasFvar (litProj?_closed hq).1⟩
  rename_i hnl
  have hlit : litProj? env SN i C = none := by
    cases C with
    | lit l =>
      cases l with
      | strVal x => obtain ⟨_, hv', -⟩ := decodeE_strLit_inv hc; rw [hnv] at hv'; exact absurd (Option.some.inj hv') (hnl _)
      | byteArrayVal x => obtain ⟨_, hv', -⟩ := decodeE_byteLit_inv hc; rw [hnv] at hv'; exact absurd (Option.some.inj hv') (hnl _)
      | natVal n => rfl
    | _ => rfl
  have hred : reduceProjCore .verified env SN i C =
      (match env.findProj? SN i with
        | some entry =>
          match C.getAppFn with
          | .const k us =>
            if k = entry.ctor ∧ i < entry.numFields ∧
                C.getAppArgs.length = entry.numParams + entry.numFields ∧
                us.length = entry.levelParams.length then
              (if projCertAt env true k C.getAppArgs then
                some (C.getAppArgs.getD (entry.numParams + i) (.bvar 0))
              else none)
            else none
          | _ => none
        | none => none) := by
    rw [reduceProjCore, hlit]; rfl
  rw [hred]
  have hs₁ := hs
  have he' := hc
  have hwC' := hw
  refine RunsA.bind_read (fun a s h => (Red.findProj_ok.mp h).2) ?_
  intro oe hoe
  have hoe' := (Red.findProj_ok.mp hoe).1
  subst hoe'
  cases hfp : fe.findProjV s₀.store sn i with
  | none =>
    rw [findProjV_none hs₁.wf hs₁.view hsn hfp]
    exact RunsA.pure' hs₁ ⟨none, rfl, trivial⟩
  | some entry =>
    obtain ⟨E, hE, hD⟩ := ProjH.findProjV_spec hs₁.wf hs₁.view henv hsn hfp
    rw [hE]
    dsimp only
    refine RunsA.bind_read (fun a s h => (Red.appFn_ok.mp h).2) ?_
    intro hd hhd
    have hH := appFnS_decode he' (Red.appFn_ok.mp hhd).1
    refine RunsA.bind_read (fun a s h => (Red.view_ok.mp h).2) ?_
    intro u hur
    have hu := (Red.view_ok.mp hur).1
    cases u
    case const kk us =>
      obtain ⟨K, US, hKeq, hK, hUS⟩ := decodeE_const_of_view hu hH
      rw [hKeq]
      dsimp only
      refine RunsA.bind_read (fun a s h => (Red.appArgs_ok.mp h).2) ?_
      intro args hargs
      obtain ⟨hs', hl, hA⟩ := appArgsAccS_decode he' (Red.appArgs_ok.mp hargs).1
      rw [List.append_nil] at hl
      subst hl
      obtain ⟨hlen, hel⟩ := decEs_getElem hA
      refine RunsA.bind_read (fun a s h => (Red.lsLen_ok.mp h).2) ?_
      intro nus hnus
      have hnus' := lsLen_of_decodeLs hUS (Red.lsLen_ok.mp hnus).1
      have hbeq : (kk == entry.ctor) = (K == E.ctor) := (beq_decodeN hs₁.wf hK hD.ctor).symm
      have hlp : entry.levelParams.length = E.levelParams.length := by
        have := ProjH.decNs_length hD.levelParams; omega
      by_cases hg : K = E.ctor ∧ i < E.numFields ∧
          C.getAppArgs.length = E.numParams + E.numFields ∧ US.length = E.levelParams.length
      · have hg' : (kk == entry.ctor) = true ∧ i < entry.numFields ∧
            args.length = entry.numParams + entry.numFields ∧ nus = entry.levelParams.length := by
          refine ⟨by rw [hbeq, beq_iff_eq]; exact hg.1, by rw [hD.numFields]; exact hg.2.1,
            by rw [hD.numParams, hD.numFields, hlen]; exact hg.2.2.1, by omega⟩
        rw [if_pos hg, if_pos hg']
        have hidx : entry.numParams + i < args.length := by
          rw [hD.numParams, hlen]; omega
        have hidx' : E.numParams + i < C.getAppArgs.length := by
          rw [← hlen, ← hD.numParams]; exact hidx
        have hget : args[entry.numParams + i]? = some args[entry.numParams + i] :=
          List.getElem?_eq_getElem hidx
        simp only [hget, pure_bind]
        have harg : s₀.store.decodeE args[entry.numParams + i] =
            some (C.getAppArgs.getD (E.numParams + i) (.bvar 0)) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx', Option.getD_some, hel _ hidx (by rw [← hlen]; exact hidx)]
          simp only [hD.numParams]
        have hwarg : Expr.WScoped d (C.getAppArgs.getD (E.numParams + i) (.bvar 0)) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx', Option.getD_some]
          exact Expr.WScoped.getAppArgs hwC' _ (List.getElem_mem hidx')
        refine RunsA.bind (projCertH_runs hs₁ hK hA) ?_
        intro b s₂ _ hs₂ x₂ hb
        subst hb
        by_cases hc' : projCertAt env true K C.getAppArgs = true
        · rw [if_pos hc', if_pos hc']
          exact RunsA.pure' hs₂ ⟨_, rfl, decodeE_ext x₂ harg, hwarg⟩
        · rw [if_neg hc', if_neg hc']
          exact RunsA.pure' hs₂ ⟨none, rfl, trivial⟩
      · have hg' : ¬ ((kk == entry.ctor) = true ∧ i < entry.numFields ∧
            args.length = entry.numParams + entry.numFields ∧ nus = entry.levelParams.length) := by
          rintro ⟨h1, h2, h3, h4⟩
          refine hg ⟨by rw [hbeq, beq_iff_eq] at h1; exact h1, by rw [← hD.numFields]; exact h2,
            by rw [← hD.numParams, ← hD.numFields, ← hlen]; exact h3, by omega⟩
        rw [if_neg hg, if_neg hg']
        exact RunsA.pure' hs₁ ⟨none, rfl, trivial⟩
    all_goals
      have hnc : ∀ K US, C.getAppFn ≠ .const K US := fun K US h1 => by
        rw [h1] at hH; obtain ⟨_, _, hu', -⟩ := decodeE_const_inv hH; rw [hu'] at hu; cases hu
      refine RunsA.pure' hs₁ ⟨none, ?_, trivial⟩
      cases hF : C.getAppFn
      all_goals first | exact absurd hF (hnc _ _) | rfl

/-- con-ron `extract_succ_push`: one more argument of the range. -/
theorem extract_succ_push {α : Type} (args : Array α) {s i : Nat} (hs : s ≤ i)
    (hi : i < args.size) :
    args.extract s (i + 1) = (args.extract s i).push args[i] := by
  apply Array.ext
  · simp only [Array.size_extract, Array.size_push]; omega
  · intro j h1 h2
    simp only [Array.size_extract] at h1
    rw [Array.getElem_extract, Array.getElem_push]
    split
    · rw [Array.getElem_extract]
    · rename_i h; simp only [Array.size_extract] at h; congr 1; omega

/-- The peeled arguments, innermost first, after one more binder. -/
theorem extract_rev_succ {As : Array Expr} {s i : Nat} (hs : s ≤ i) (hi : i < As.size) :
    (As.extract s (i + 1)).toList.reverse = As[i] :: (As.extract s i).toList.reverse := by
  rw [extract_succ_push As hs hi, Array.toList_push, List.reverse_append]
  rfl

theorem mem_of_mem_extract_rev {As : Array Expr} {s i : Nat} {x : Expr}
    (hx : x ∈ (As.extract s i).toList.reverse) : x ∈ As.toList := by
  rw [List.mem_reverse, Array.toList_extract, List.extract_eq_take_drop] at hx
  exact List.mem_of_mem_drop (List.mem_of_mem_take hx)

theorem drop_cons_of_lt {As : Array Expr} {i : Nat} (hi : i < As.size) :
    As.toList.drop i = As[i] :: As.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hi)]; simp

theorem drop_nil_of_ge {As : Array Expr} {i : Nat} (hi : ¬ i < As.size) : As.toList.drop i = [] := by
  simp; omega

/-- A decode that is not a λ, by the node's kind. -/
theorem not_lam_of_view {st : Store} {t : Handle} {v : NodeE} {T : Expr} (hv : st.viewE? t = some v)
    (hd : st.decodeE t = some T) (hnl : ∀ ty b, v ≠ .lam ty b) : ∀ ty b, T ≠ .lam ty b := by
  intro ty b hT
  subst hT
  obtain ⟨_, _, hv', -⟩ := decodeE_lam_inv hd
  rw [hv'] at hv
  cases hv
  exact hnl _ _ rfl

theorem betaPeelH_runs {d : Nat} {args : Array Handle} {As : Array Expr} :
    ∀ (n : Nat) {s i : Nat} {s₀ : RState} {t : Handle} {T : Expr}, args.size - i = n →
      s ≤ i → i ≤ args.size → KOKL P env fe s₀ → s₀.store.decodeE t = some T →
      Expr.WScoped d T → ArgsDec s₀.store args As → (∀ x ∈ As.toList, Expr.WScoped d x) →
      RunsA P env fe s₀ (betaPeelH t s args i)
        (StepAns d (betaPeelW .verified (pureFns .verified eager env) env d T
          ((As.extract s i).toList.reverse) (As.toList.drop i))) := by
  intro n
  induction n with
  | zero =>
    intro s i s₀ t T hn hsi hi hs ht hwT ha hwA
    have hge : ¬ i < args.size := by omega
    have hge' : ¬ i < As.size := by rw [← ha.1]; exact hge
    rw [betaPeelH, dif_neg hge, drop_nil_of_ge hge', betaPeelW_nil]
    refine RunsA.bind (Red.instRevRange_runs hs ht ha) ?_
    intro e' s₁ _ hs₁ _ hd'
    exact RunsA.pure' hs₁ ⟨_, rfl, hd', Expr.WScoped.instantiateList
      (fun x hx => hwA x (mem_of_mem_extract_rev hx)) 0 hwT⟩
  | succ n ih =>
    intro s i s₀ t T hn hsi hi hs ht hwT ha hwA
    have hlt : i < args.size := by omega
    have hlt' : i < As.size := ha.1 ▸ hlt
    rw [betaPeelH, dif_pos hlt, drop_cons_of_lt hlt']
    refine RunsA.bind_read (fun a s₁ h => (Red.view_ok.mp h).2) ?_
    intro v hvr
    have hv := (Red.view_ok.mp hvr).1
    have hwAi : Expr.WScoped d As[i] := hwA _ (by simp)
    have hnonlam : (∀ ty b, T ≠ .lam ty b) → RunsA P env fe s₀
        (Red.instRevRange t args s i >>= fun e' =>
          Red.mkAppRange e' args i args.size >>= fun r => pure (WhnfStepH.cont r))
        (StepAns d (betaPeelW .verified (pureFns .verified eager env) env d T
          ((As.extract s i).toList.reverse) (As[i] :: As.toList.drop (i + 1)))) := by
      intro hnl
      rw [betaPeelW_ne_lam _ _ _ hnl]
      refine RunsA.bind (Red.instRevRange_runs hs ht ha) ?_
      intro e' s₁ _ hs₁ hx₁ hd'
      refine RunsA.bind (Red.mkAppRange_runs _ rfl hs₁ hd' (ha.ext hx₁)) ?_
      intro r s₂ _ hs₂ _ hr
      refine RunsA.pure' hs₂ ⟨_, rfl, ?_, ?_⟩
      · rw [hr, ha.1, mkAppRange_size, drop_cons_of_lt hlt']
      · refine Expr.WScoped.mkAppN (Expr.WScoped.instantiateList
          (fun x hx => hwA x (mem_of_mem_extract_rev hx)) 0 hwT) ?_
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hwAi
        · exact hwA x (List.mem_of_mem_drop hx)
    cases v with
    | lam ty b =>
      obtain ⟨TT, B, rfl, _, hB⟩ := decodeE_lam_of_view hv ht
      rw [betaPeelW_lam]
      have hwB : Expr.WScoped d B := by
        have : Expr.WScoped d TT ∧ Expr.WScoped d B := by simpa [Expr.WScoped] using hwT
        exact this.2
      have := ih (s := s) (i := i + 1) (by omega) (by omega) (by omega) hs hB hwB ha hwA
      rw [extract_rev_succ hsi hlt'] at this
      exact this
    | _ => exact hnonlam (not_lam_of_view hv ht (fun _ _ h => nomatch h))

theorem iotaRec_none {d : Nat} {x : Expr}
    (h : ∀ c us cv mI rP isK rules, x.getAppFn = .const c us →
      env.find? c = some (.recInfo cv mI rP isK rules) →
      x.getAppArgs.length = mI + 1 → us.length = cv.levelParams.length → False) :
    iotaRec .verified (pureFns .verified eager env) env d x = pure none := by
  rw [Cached.iotaRec_eq]
  split
  · next c us hfn =>
    split
    · next cv mI rP isK rules hfc =>
      rw [if_neg]
      rintro ⟨hlen, hlvl, -⟩
      exact h c us cv mI rP isK rules hfn hfc hlen hlvl
    · rfl
  · rfl

/-- `mapM` over `Option` keeps the length. -/
theorem mapM_option_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some zs =>
        simp only [hx, hxs, bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        simp [mapM_option_length hxs]

/-- A decoded record that is a recursor came from a recursor record of the same counts. -/
theorem decCI_recInfo_inv {st : Store} {ci : CInfoH} {cv' : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules' : List RecRule} (h : st.decCI ci = some (.recInfo cv' mI rP isK rules')) :
    ∃ cv rules, ci = .recInfo cv mI rP isK rules ∧ cv'.levelParams.length = cv.lps.length := by
  cases ci with
  | recInfo cv mI' rP' isK' rules =>
    simp only [Store.decCI, bind, Option.bind] at h
    cases hcv : st.decCV cv with
    | none => simp [hcv] at h
    | some cv'' =>
      cases hr : rules.mapM st.decRule with
      | none => simp [hcv, hr] at h
      | some rs =>
        simp only [hcv, hr, pure, Option.some.injEq, ConstantInfo.recInfo.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        refine ⟨cv, rules, rfl, ?_⟩
        simp only [Store.decCV, bind, Option.bind] at hcv
        cases h1 : st.decodeN cv.name with
        | none => simp [h1] at hcv
        | some n =>
          cases h2 : st.decNs cv.lps with
          | none => simp [h1, h2] at hcv
          | some ls =>
            cases h3 : st.decodeE cv.type with
            | none => simp [h1, h2, h3] at hcv
            | some t =>
              simp only [h1, h2, h3, pure, Option.some.injEq] at hcv
              subst hcv
              exact mapM_option_length h2
  | axiomInfo v => cases h1 : st.decCV v <;> simp [Store.decCI, h1] at h
  | defnInfo v x hint =>
    cases h1 : st.decCV v <;> cases h2 : st.decodeE x <;> simp [Store.decCI, h1, h2] at h
  | thmInfo v => cases h1 : st.decCV v <;> simp [Store.decCI, h1] at h
  | indInfo v c =>
    cases h1 : st.decCV v <;> cases h2 : st.decCaps c <;> simp [Store.decCI, h1, h2] at h
  | ctorInfo v nP nF T =>
    cases h1 : st.decCV v <;> cases h2 : st.decodeN T <;> simp [Store.decCI, h1, h2] at h

/-- `appArgsArr` reads the spine's arguments and leaves the state. -/
theorem appArgsArr_dec {e : Handle} {E : Expr} {s s' : RState} {a : Array Handle}
    (hr : Red.appArgsArr e s = .ok (a, s')) (he : s.store.decodeE e = some E) :
    s' = s ∧ ∃ As : Array Expr, ArgsDec s.store a As ∧ As.toList = E.getAppArgs := by
  obtain ⟨l, hl, rfl, rfl⟩ := Red.appArgsArr_ok.mp hr
  obtain ⟨hs', rfl, hdec⟩ := appArgsAccS_decode he hl
  rw [List.append_nil]
  exact ⟨rfl, E.getAppArgs.toArray, argsDec_of_decEs hdec, by simp⟩

theorem whnfAppH_runs (hι : IotaOK P env fe eager k) {d : Nat} {args : Array Handle}
    {As : Array Expr} :
    ∀ (n : Nat) {i : Nat} {s₀ : RState} {v : Handle} {V : Expr}, args.size - i = n →
      i ≤ args.size → KOKL P env fe s₀ → s₀.store.decodeE v = some V → Expr.WScoped d V →
      ArgsDec s₀.store args As → (∀ x ∈ As.toList, Expr.WScoped d x) →
      RunsA P env fe s₀ (whnfAppH fe eager k d v args i)
        (StepAns d (whnfAppW .verified (pureFns .verified eager env) env d V (As.toList.drop i))) := by
  intro n
  induction n with
  | zero =>
    intro i s₀ v V hn hi hs hV hwV ha hwA
    have hge : ¬ i < args.size := by omega
    have hge' : ¬ i < As.size := by rw [← ha.1]; exact hge
    rw [whnfAppH, dif_neg hge, drop_nil_of_ge hge', whnfAppW_nil]
    exact RunsA.pure' hs ⟨.done V, rfl, hV, hwV⟩
  | succ n ih =>
    intro i s₀ v V hn hi hs hV hwV ha hwA
    have hlt : i < args.size := by omega
    have hlt' : i < As.size := ha.1 ▸ hlt
    have hwAi : Expr.WScoped d As[i] := hwA _ (by simp)
    have hwrest : ∀ x ∈ As.toList.drop (i + 1), Expr.WScoped d x :=
      fun x hx => hwA x (List.mem_of_mem_drop hx)
    rw [whnfAppH, dif_pos hlt, drop_cons_of_lt hlt']
    refine RunsA.bind_read (fun a s₁ h => (Red.view_ok.mp h).2) ?_
    intro w hwr
    have hw := (Red.view_ok.mp hwr).1
    cases w
    case lam ty b =>
      obtain ⟨TT, B, rfl, _, hB⟩ := decodeE_lam_of_view hw hV
      rw [whnfAppW_lam]
      have hwB : Expr.WScoped d B := by
        have : Expr.WScoped d TT ∧ Expr.WScoped d B := by simpa [Expr.WScoped] using hwV
        exact this.2
      have := betaPeelH_runs (eager := eager) (P := P) (fe := fe) (As := As) _ (s := i) (i := i + 1)
        rfl (by omega) (by omega) hs hB hwB ha hwA
      rw [extract_rev_succ (Nat.le_refl i) hlt'] at this
      simpa using this
    all_goals
      have hnl := not_lam_of_view hw hV (fun _ _ h => nomatch h)
      rw [whnfAppW_ne_lam _ _ _ hnl]
      refine RunsA.bind (Red.mkApp_runs hs hV (ha.2 i hlt hlt')) ?_
      intro fa s₁ _ hs₁ hx₁ hfa
      have ha₁ := ha.ext hx₁
      have hwfa : Expr.WScoped d (.app V As[i]) := by
        simp only [Expr.WScoped]; exact ⟨hwV, hwAi⟩
      have hfall : ∀ (hn0 : iotaRec .verified (pureFns .verified eager env) env d
            (.app V As[i]) = pure none),
          RunsA P env fe s₁ (whnfAppH fe eager k d fa args (i + 1))
            (StepAns d (do
              match ← iotaRec .verified (pureFns .verified eager env) env d (.app V As[i]) with
              | some e'' => pure (WhnfStep.cont (Expr.mkAppN e'' (As.toList.drop (i + 1))))
              | none => (whnfAppW .verified (pureFns .verified eager env) env d (.app V As[i])
                  (As.toList.drop (i + 1))))) := by
        intro hn0
        rw [hn0]
        exact ih (i := i + 1) (by omega) (by omega) hs₁ hfa hwfa ha₁ hwA
      refine RunsA.bind_read (fun a s h => (Red.appFn_ok.mp h).2) ?_
      intro hd hhd
      have hH := appFnS_decode hfa (Red.appFn_ok.mp hhd).1
      refine RunsA.bind_read (fun a s h => (Red.view_ok.mp h).2) ?_
      intro u hur
      have hu := (Red.view_ok.mp hur).1
      cases u
      case const c us =>
        obtain ⟨C, US, hCeq, hC, hUS⟩ := decodeE_const_of_view hu hH
        have hfind := hs₁.view.find c C hC
        refine RunsA.bind_read (fun a s h => (Red.findC_ok.mp h).2) ?_
        intro oc hoc
        have hoc' := (Red.findC_ok.mp hoc).1
        subst hoc'
        cases hfv : fe.findV s₁.store c with
        | none =>
          refine hfall (iotaRec_none fun c' us' cv' mI' rP' isK' rules' h1 h2 _ _ => ?_)
          rw [hCeq] at h1; cases h1
          rw [hfv] at hfind; simp only [Option.bind_none] at hfind; rw [← hfind] at h2; cases h2
        | some ci =>
          cases hci : ci with
          | recInfo cv mI rP isK rules =>
            subst hci
            refine RunsA.bind_read (fun a s h => (Red.numArgs_ok.mp h).2) ?_
            intro na hna
            have hna' := numArgsS_decode hfa (Red.numArgs_ok.mp hna).1
            refine RunsA.bind_read (fun a s h => (Red.lsLen_ok.mp h).2) ?_
            intro nus hnus
            have hnus' := lsLen_of_decodeLs hUS (Red.lsLen_ok.mp hnus).1
            split
            ·
              rename_i hg
              refine RunsA.bind_read (fun a s h => (appArgsArr_dec h hfa).1) ?_
              intro fargs hfargs
              obtain ⟨-, As', hAs', hAs'L⟩ := appArgsArr_dec hfargs hfa
              have hlen : (Expr.app V As[i]).getAppArgs.length = mI + 1 := by omega
              have hwA' : ∀ x ∈ As'.toList, Expr.WScoped d x := by
                rw [hAs'L]; exact Expr.WScoped.getAppArgs hwfa
              have hn' : mI + 1 ≤ As'.size := by
                have := congrArg List.length hAs'L; simp at this; omega
              have hlvl : US.length = cv.lps.length := by omega
              refine RunsA.bind (hι s₁ d c us cv mI rP isK rules fargs C US As' hs₁ hC hUS hfv hlvl
                hAs' hwA' hn') ?_
              intro o s₂ _ hs₂ hx₂ ⟨O, hO, hrel⟩
              have hx : Expr.mkAppN (.const C US) (As'.toList.take (mI + 1)) = .app V As[i] := by
                rw [hAs'L, List.take_of_length_le (by omega), ← hCeq]; exact Expr.mkAppN_getApp _
              rw [hx] at hO
              rw [hO]
              cases o with
              | none =>
                cases O with
                | some _ => exact absurd hrel id
                | none =>
                  exact ih (i := i + 1) (by omega) (by omega) hs₂ (decodeE_ext hx₂ hfa) hwfa
                    (ha₁.ext hx₂) hwA
              | some e'' =>
                cases O with
                | none => exact absurd hrel id
                | some E'' =>
                  obtain ⟨hE'', hwE''⟩ := hrel
                  refine RunsA.bind (Red.mkAppRange_runs _ rfl hs₂ hE'' ((ha₁.ext hx₂))) ?_
                  intro r s₃ _ hs₃ _ hr
                  refine RunsA.pure' hs₃ ⟨_, rfl, ?_, Expr.WScoped.mkAppN hwE'' hwrest⟩
                  rw [hr, ha.1, mkAppRange_size]
            ·
              rename_i hg
              refine hfall (iotaRec_none fun c' us' cv' mI' rP' isK' rules' h1 h2 h3 h4 => ?_)
              rw [hCeq] at h1; cases h1
              rw [hfv] at hfind; simp only [Option.bind_some] at hfind; rw [← hfind] at h2
              obtain ⟨cv0, rules0, hh, hlen⟩ := decCI_recInfo_inv h2
              cases hh
              exact hg ⟨by omega, by omega⟩
          | _ =>
            subst hci
            refine hfall (iotaRec_none fun c' us' cv' mI' rP' isK' rules' h1 h2 _ _ => ?_)
            rw [hCeq] at h1; cases h1
            rw [hfv] at hfind; simp only [Option.bind_some] at hfind; rw [← hfind] at h2
            obtain ⟨_, _, hh, -⟩ := decCI_recInfo_inv h2
            cases hh
      all_goals
        refine hfall (iotaRec_none fun c' us' cv' mI' rP' isK' rules' h1 _ _ _ => ?_)
        rw [h1] at hH
        obtain ⟨_, _, hu', -⟩ := decodeE_const_inv hH
        rw [hu'] at hu; cases hu

/-- The stuck arm (con-leche `whnfStuckI`): against `whnfAppW` at the stuck head, read the stuck arm's
way by con-leche's `whnfAppW_stuck`. -/
theorem whnfStuckH_runs (hι : IotaOK P env fe eager k) {s₀ : RState} {d : Nat} {h e : Handle}
    {E : Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E)
    (hh : s₀.store.decodeE h = some E.getAppFn) (hst : Cached.isStuckHeadC E.getAppFn = true)
    (hw : Expr.WScoped d E) :
    RunsA P env fe s₀ (whnfStuckH fe eager k d h e)
      (StepAns d (whnfAppW .verified (pureFns .verified eager env) env d E.getAppFn
        E.getAppArgs)) := by
  have hwL : ∀ x ∈ E.getAppArgs, Expr.WScoped d x := Expr.WScoped.getAppArgs hw
  have hnone : Cached.iotaTarget env E.getAppFn = none →
      whnfAppW .verified (pureFns .verified eager env) env d E.getAppFn E.getAppArgs =
        pure (.done E) := by
    intro h0; rw [Cached.whnfAppW_stuck hst, h0]; dsimp only; rw [Expr.mkAppN_getApp]
  have hbig : ∀ {k : Nat}, Cached.iotaTarget env E.getAppFn = some k → ¬ k ≤ E.getAppArgs.length →
      whnfAppW .verified (pureFns .verified eager env) env d E.getAppFn E.getAppArgs =
        pure (.done E) := by
    intro k h0 hk; rw [Cached.whnfAppW_stuck hst, h0]; dsimp only; rw [if_neg hk, Expr.mkAppN_getApp]
  have hfire : ∀ {k : Nat}, Cached.iotaTarget env E.getAppFn = some k → k ≤ E.getAppArgs.length →
      whnfAppW .verified (pureFns .verified eager env) env d E.getAppFn E.getAppArgs =
        (iotaRec .verified (pureFns .verified eager env) env d
          (Expr.mkAppN E.getAppFn (E.getAppArgs.take k)) >>=
            Cached.whnfStuckTail E.getAppFn E.getAppArgs k) := by
    intro k h0 hk; rw [Cached.whnfAppW_stuck hst, h0]; dsimp only; rw [if_pos hk]
  have hdone : Cached.iotaTarget env E.getAppFn = none →
      RunsA P env fe s₀ (pure (WhnfStepH.done e))
        (StepAns d (whnfAppW .verified (pureFns .verified eager env) env d E.getAppFn
          E.getAppArgs)) := fun h0 => by
    rw [hnone h0]; exact RunsA.pure' hs ⟨_, rfl, he, hw⟩
  rw [whnfStuckH]
  refine RunsA.bind_read (fun a s h => (Red.view_ok.mp h).2) ?_
  intro u hur
  have hu := (Red.view_ok.mp hur).1
  cases u
  case const c us =>
    obtain ⟨C, US, hCeq, hC, hUS⟩ := decodeE_const_of_view hu hh
    have hfind := hs.view.find c C hC
    refine RunsA.bind_read (fun a s h => (Red.findC_ok.mp h).2) ?_
    intro oc hoc
    have hoc' := (Red.findC_ok.mp hoc).1
    subst hoc'
    have hnr : (∀ cv mI rP isK rules, env.find? C = some (.recInfo cv mI rP isK rules) → False) →
        Cached.iotaTarget env E.getAppFn = none := fun h0 => Cached.iotaTarget_notrec hCeq h0
    cases hfv : fe.findV s₀.store c with
    | none =>
      refine hdone (hnr fun cv mI rP isK rules h2 => ?_)
      rw [hfv] at hfind; simp only [Option.bind_none] at hfind; rw [← hfind] at h2; cases h2
    | some ci =>
      rw [hfv] at hfind; simp only [Option.bind_some] at hfind
      cases hci : ci with
      | recInfo cv mI rP isK rules =>
        subst hci
        refine RunsA.bind_read (fun a s h => (Red.lsLen_ok.mp h).2) ?_
        intro nus hnus
        have hnus' := lsLen_of_decodeLs hUS (Red.lsLen_ok.mp hnus).1
        refine RunsA.bind_read (fun a s h => (Red.numArgs_ok.mp h).2) ?_
        intro na hna
        have hna' := numArgsS_decode he (Red.numArgs_ok.mp hna).1
        by_cases hrec : ∃ cv' mI' rP' isK' rules',
            env.find? C = some (.recInfo cv' mI' rP' isK' rules')
        · obtain ⟨cv', mI', rP', isK', rules', hfc⟩ := hrec
          rw [hfc] at hfind
          obtain ⟨cv0, rules0, hh0, hlen0⟩ := decCI_recInfo_inv hfind
          cases hh0
          split
          ·
            rename_i hg
            have htk := Cached.iotaTarget_rec hCeq hfc (show US.length = cv'.levelParams.length by omega)
            have hk : mI + 1 ≤ E.getAppArgs.length := by omega
            rw [hfire htk hk]
            refine RunsA.bind_read (fun a s h => (appArgsArr_dec h he).1) ?_
            intro fargs hfargs
            obtain ⟨-, As', hAs', hAs'L⟩ := appArgsArr_dec hfargs he
            have hwA' : ∀ x ∈ As'.toList, Expr.WScoped d x := by rw [hAs'L]; exact hwL
            have hn' : mI + 1 ≤ As'.size := by
              have := congrArg List.length hAs'L; simp at this; omega
            refine RunsA.bind (hι s₀ d c us cv mI rP isK rules fargs C US As' hs hC hUS hfv
              (by omega) hAs' hwA' hn') ?_
            intro o s₂ _ hs₂ hx₂ ⟨O, hO, hrel⟩
            rw [hAs'L, ← hCeq] at hO
            rw [hO]
            cases o with
            | none =>
              cases O with
              | some _ => exact absurd hrel id
              | none =>
                refine RunsA.pure' hs₂ ⟨_, rfl, ?_, ?_⟩
                · show s₂.store.decodeE e = some (Expr.mkAppN E.getAppFn E.getAppArgs)
                  rw [Expr.mkAppN_getApp]; exact decodeE_ext hx₂ he
                · show Expr.WScoped d (Expr.mkAppN E.getAppFn E.getAppArgs)
                  rw [Expr.mkAppN_getApp]; exact hw
            | some e'' =>
              cases O with
              | none => exact absurd hrel id
              | some E'' =>
                obtain ⟨hE'', hwE''⟩ := hrel
                refine RunsA.bind (Red.mkAppRange_runs _ rfl hs₂ hE'' (hAs'.ext hx₂)) ?_
                intro r s₃ _ hs₃ _ hr
                refine RunsA.pure' hs₃ ⟨_, rfl, ?_,
                  Expr.WScoped.mkAppN hwE'' (fun x hx => hwL x (List.mem_of_mem_drop hx))⟩
                show s₃.store.decodeE r = some (Expr.mkAppN E'' (E.getAppArgs.drop (mI + 1)))
                rw [hr, hAs'.1, mkAppRange_size, hAs'L]
          ·
            rename_i hg
            by_cases hl : US.length = cv'.levelParams.length
            · have htk := Cached.iotaTarget_rec hCeq hfc hl
              rw [hbig htk (by omega)]; exact RunsA.pure' hs ⟨_, rfl, he, hw⟩
            · exact hdone (Cached.iotaTarget_lvl hCeq hfc hl)
        ·
          have hnr' : ∀ cv mI rP isK rules,
              env.find? C = some (.recInfo cv mI rP isK rules) → False :=
            fun cv mI rP isK rules h0 => hrec ⟨_, _, _, _, _, h0⟩
          rw [hnone (hnr hnr')]
          split
          · refine RunsA.bind_read (fun a s h => (appArgsArr_dec h he).1) ?_
            intro fargs hfargs
            obtain ⟨-, As', hAs', hAs'L⟩ := appArgsArr_dec hfargs he
            have hwA' : ∀ x ∈ As'.toList, Expr.WScoped d x := by rw [hAs'L]; exact hwL
            have hn' : mI + 1 ≤ As'.size := by
              have := congrArg List.length hAs'L; simp at this; omega
            refine RunsA.bind (hι s₀ d c us cv mI rP isK rules fargs C US As' hs hC hUS hfv
              (by omega) hAs' hwA' hn') ?_
            intro o s₂ _ hs₂ hx₂ ⟨O, hO, hrel⟩
            rw [iotaRec_none (fun c' us' cv' mI' rP' isK' rules' h1 h2 _ _ => by
              rw [Expr.getAppFn_mkAppN] at h1; cases h1; exact hnr' _ _ _ _ _ h2)] at hO
            cases hO
            cases o with
            | some _ => exact absurd hrel id
            | none => exact RunsA.pure' hs₂ ⟨_, rfl, decodeE_ext hx₂ he, hw⟩
          · exact RunsA.pure' hs ⟨_, rfl, he, hw⟩
      | _ =>
        subst hci
        refine hdone (hnr fun cv' mI' rP' isK' rules' h2 => ?_)
        rw [h2] at hfind
        obtain ⟨_, _, hh0, -⟩ := decCI_recInfo_inv hfind
        cases hh0
  all_goals
    have htn : Cached.iotaTarget env E.getAppFn = none := Cached.iotaTarget_notconst fun c' us' h1 => by
      rw [h1] at hh; obtain ⟨_, _, hu', -⟩ := decodeE_const_inv hh; rw [hu'] at hu; cases hu
    exact hdone htn

/-- The spine's argument array: `appArgsArr` answers handles decoding to `Expr.getAppArgs`. -/
theorem Red.appArgsArr_runs {s₀ : RState} {e : Handle} {E : Expr} (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE e = some E) :
    RunsA P env fe s₀ (Red.appArgsArr e)
      (fun st args => ∃ As : Array Expr, ArgsDec st args As ∧ As.toList = E.getAppArgs) := by
  intro r s' hr
  obtain ⟨l, hl, rfl, rfl⟩ := Red.appArgsArr_ok.mp hr
  obtain ⟨hs', rfl, hdec⟩ := appArgsAccS_decode he hl
  rw [List.append_nil]
  exact ⟨hs, Store.Ext.refl _, E.getAppArgs.toArray, argsDec_of_decEs hdec, by simp⟩

/-! ## 2. The step, one lemma per exit of `whnfCoreStepW` -/

/-- The pure step's `.app` exit: the spine head's normal form, then the batched walk. -/
theorem stepW_app {c : Bool} {d : Nat} {F A V : Expr}
    (hv : whnfCore .verified eager env d (Expr.app F A).getAppFn c = .ok V) :
    whnfCoreStepW .verified (pureFns .verified eager env) env c d (.app F A) =
      whnfAppW .verified (pureFns .verified eager env) env d V (Expr.app F A).getAppArgs := by
  have hv' : (pureFns .verified eager env).whnfCore c d (Expr.app F A).getAppFn = .ok V := hv
  simp only [whnfCoreStepW, hv', bind, Except.bind]

/-- The pure step's `.proj` exit: the scrutinee in the clause's mode, then the projection rule. -/
theorem stepW_proj {c : Bool} {d i : Nat} {SN : Name} {PE C : Expr} {o : Option Expr}
    (hs : (if c then whnfCore .verified eager env d PE true else whnf .verified eager env d PE) =
      .ok C)
    (hr : reduceProjCore .verified env SN i C = o) :
    whnfCoreStepW .verified (pureFns .verified eager env) env c d (.proj SN i PE) =
      .ok (match o with
        | some m' => .cont m'
        | none => .done (.proj SN i PE)) := by
  cases c <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hs <;>
    simp only [whnfCoreStepW, whnf_def, whnfCore_def, ite_true, Bool.false_eq_true, ite_false, hs, hr,
      bind, Except.bind] <;> cases o <;> rfl

/-- **The step** (con-leche `whnfCoreStepI` against `whnfCoreStepW` at the pure knot), one case per
exit: the six values (done at themselves), `.app` (the stuck arm, or the head's normal form and the
batched spine), `.proj` (the scrutinee, then the projection rule: the field continues, a stuck rule
answers the node), `.letE` (ζ continues), `.bvar` (a stop). -/
theorem whnfCoreStepH_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k)
    (hι : IotaOK P env fe eager k) (cheap : Bool) {s₀ : RState} {d : Nat} {h e : Handle} {E : Expr}
    (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E)
    (hh : s₀.store.decodeE h = some E.getAppFn) (hw : Expr.WScoped d E) :
    RunsA P env fe s₀ (whnfCoreStepH fe eager k d cheap h e)
      (StepAns d (whnfCoreStepW .verified (pureFns .verified eager env) env cheap d E)) := by
  unfold whnfCoreStepH
  refine RunsA.bind_read (fun a s₁ h => (Red.view_ok.mp h).2) ?_
  intro v hvr
  have hv := (Red.view_ok.mp hvr).1
  have hval : easyN v = true →
      RunsA P env fe s₀ (pure (WhnfStepH.done e))
        (StepAns d (whnfCoreStepW .verified (pureFns .verified eager env) env cheap d E)) := by
    intro heasy
    exact RunsA.pure' hs ⟨.done E, stepW_of_val (val_of_easy hv heasy he) d cheap, he, hw⟩
  cases v with
  | sort u => exact hval rfl
  | fvar idx ty => exact hval rfl
  | forallE t b => exact hval rfl
  | lam t b => exact hval rfl
  | const n us => exact hval rfl
  | natLit x => exact hval rfl
  | strLit x => exact hval rfl
  | bvar i => exact RunsA.throw'
  | app f a =>
    obtain ⟨F, A, rfl, hF, hA⟩ := decodeE_app_of_view hv he
    refine RunsA.bind_read (fun a s₁ h => by obtain ⟨_, _, _, h'⟩ := Red.isStuckHead_ok.mp h; exact h') ?_
    intro b hbr
    obtain ⟨vh, hvh, rfl, -⟩ := Red.isStuckHead_ok.mp hbr
    have hwH : Expr.WScoped d (Expr.app F A).getAppFn := Expr.WScoped.getAppFn hw
    split
    ·
      rename_i hsb
      have hst := isStuckHeadC_of_view hvh hsb hh
      refine RunsA.mono (whnfStuckH_runs hι hs he hh hst hw) ?_
      intro st r _ ⟨R, hR, hrel⟩
      refine ⟨R, ?_, hrel⟩
      rw [stepW_app (whnfCore_of_stuckHead hst d cheap)]
      exact hR
    · refine RunsA.bind (Red.appArgsArr_runs hs he) ?_
      intro args s₁ _ hs₁ hx₁ ⟨As, hAs, hAsL⟩
      refine RunsA.bind (triple_iff_run.mp
        (hk.whnfCore cheap s₁ d h _ hs₁ (decodeE_ext hx₁ hh) hwH)) ?_
      intro w s₂ _ hs₂ hx₂ ⟨V, hV, hwV, hop⟩
      have hwAs : ∀ x ∈ As.toList, Expr.WScoped d x := by
        rw [hAsL]; exact Expr.WScoped.getAppArgs hw
      refine RunsA.mono (whnfAppH_runs hι _ rfl (Nat.zero_le _) hs₂ hV hwV (hAs.ext hx₂) hwAs) ?_
      intro st r _ ⟨R, hR, hrel⟩
      refine ⟨R, ?_, hrel⟩
      rw [stepW_app hop, ← hAsL]
      simpa using hR
  | proj sn i pe =>
    obtain ⟨SN, PE, rfl, hSN, hPE⟩ := decodeE_proj_of_view hv he
    have hwPE : Expr.WScoped d PE := by simpa [Expr.WScoped] using hw
    have hcont : ∀ (scr : RM Handle),
        RunsA P env fe s₀ scr (EAns d (if cheap then whnfCore .verified eager env d PE true
          else whnf .verified eager env d PE)) →
        RunsA P env fe s₀ (scr >>= fun c => reduceProjCoreH fe sn i c >>= fun o =>
            match o with
            | some m' => pure (WhnfStepH.cont m')
            | none => pure (WhnfStepH.done e))
          (StepAns d (whnfCoreStepW .verified (pureFns .verified eager env) env cheap d
            (.proj SN i PE))) := by
      intro scr hscr
      refine RunsA.bind hscr ?_
      intro c s₁ _ hs₁ hx₁ ⟨C, hC, hwC, hopC⟩
      refine RunsA.bind (reduceProjCoreH_runs henv hs₁ (decodeN_ext hx₁ hSN) hC hwC) ?_
      intro o s₂ _ hs₂ hx₂ ⟨O, hO, hrel⟩
      have hstep := stepW_proj hopC (Except.ok.inj hO)
      cases o with
      | some m' =>
        cases O with
        | none => exact absurd hrel id
        | some M =>
          exact RunsA.pure' hs₂ ⟨.cont M, by rw [hstep], hrel⟩
      | none =>
        cases O with
        | some _ => exact absurd hrel id
        | none =>
          exact RunsA.pure' hs₂ ⟨.done (.proj SN i PE), by rw [hstep],
            decodeE_ext (hx₁.trans hx₂) he, hw⟩
    cases cheap
    · exact hcont _ (triple_iff_run.mp (hk.whnf s₀ d pe PE hs hPE hwPE))
    · exact hcont _ (triple_iff_run.mp (hk.whnfCore true s₀ d pe PE hs hPE hwPE))
  | letE t x b =>
    obtain ⟨T, V, B, rfl, hT, hV, hB⟩ := decodeE_letE_of_view hv he
    have hw' : Expr.WScoped d T ∧ Expr.WScoped d V ∧ Expr.WScoped d B := by
      simpa [Expr.WScoped] using hw
    refine RunsA.bind (Red.inst1_runs hs hB hV) ?_
    intro e' s₁ _ hs₁ _ hd'
    exact RunsA.pure' hs₁ ⟨.cont (B.instantiate1 V), rfl, hd',
      Expr.WScoped.instantiate1_gen hw'.2.1 0 hw'.2.2⟩

def PendH (eager : Bool) (env : Env) (c : Bool) (d : Nat) (st : Store) (pend : List Handle)
    (E : Expr) : Prop :=
  ∀ k' ∈ pend, ∃ K, st.decodeE k' = some K ∧ Expr.WScoped d K ∧
    ∀ V, whnfCore .verified eager env d E c = .ok V → whnfCore .verified eager env d K c = .ok V

theorem PendH.nil {c : Bool} {d : Nat} {st : Store} {E : Expr} : PendH eager env c d st [] E := by
  intro k' hk; cases hk

theorem PendH.ext {c : Bool} {d : Nat} {st st' : Store} {pend : List Handle} {E : Expr}
    (h : PendH eager env c d st pend E) (hx : st.Ext st') : PendH eager env c d st' pend E := by
  intro k' hk
  obtain ⟨K, hK, hw, hans⟩ := h k' hk
  exact ⟨K, decodeE_ext hx hK, hw, hans⟩

theorem PendH.pushKey (b : Bool) {c : Bool} {d : Nat} {st : Store} {pend : List Handle} {i : Handle}
    {E : Expr} (h : PendH eager env c d st pend E) (hd : st.decodeE i = some E)
    (hw : Expr.WScoped d E) : PendH eager env c d st (WhnfCoreH.pushKey b i pend) E := by
  unfold WhnfCoreH.pushKey
  split
  · intro k' hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨E, hd, hw, fun V hV => hV⟩
    · exact h k' hk
  · exact h

theorem PendH.cont {c : Bool} {d : Nat} {st : Store} {pend : List Handle} {E E' : Expr}
    (h : PendH eager env c d st pend E)
    (hs : whnfCoreStepW .verified (pureFns .verified eager env) env c d E = .ok (.cont E')) :
    PendH eager env c d st pend E' := by
  intro k' hk
  obtain ⟨K, hK, hw, hans⟩ := h k' hk
  exact ⟨K, hK, hw, fun V hG => hans V (whnfCore_of_stepW_cont hs hG)⟩

theorem storeChainFH_runs (henv : EnvWF env) {cheap : Bool} {d : Nat} {s₀ : RState}
    {pend : List Handle} {v : Handle} {E V : Expr} (hs : KOKL P env fe s₀)
    (hv : s₀.store.decodeE v = some V) (hp : PendH eager env cheap d s₀.store pend E)
    (hE : whnfCore .verified eager env d E cheap = .ok V) :
    RunsA P env fe s₀ (storeChainFH fe eager cheap pend [] v) (fun _ _ => True) := by
  intro r s' hr
  cases r
  cases cheap with
  | true =>
    rw [storeChainFH_run] at hr
    simp only [Bool.true_or, ite_true, Except.ok.injEq, Prod.mk.injEq, true_and] at hr
    subst hr
    exact ⟨hs, Store.Ext.refl _, trivial⟩
  | false =>
    have := KOKL.storeChainF hs henv hv (fun k' hk => by
      obtain ⟨K, hK, hwK, hKV⟩ := hp k' hk
      refine ⟨K, hK, ⟨d, hwK⟩, fun d' hd' => ?_⟩
      have := Slot.depth_inv (env := env) henv .whnfCore (eager := eager) hd' hwK.to_wscopedB
      show Slot.op eager env .whnfCore d' K = .ok V
      rw [this]; exact hKV V hE) hr
    exact ⟨this.1, this.2.2, trivial⟩

/-! ## 4. The loop and the body -/

theorem lookup_run {cheap key : Bool} {e : Handle} {s₀ s₁ : RState} {o : Option Handle}
    (hr : (if key && !cheap then whnfCoreLookupH fe eager false e else pure none : RM (Option Handle)) s₀
      = .ok (o, s₁)) :
    s₁ = s₀ ∧ ∀ r, o = some r → cheap = false ∧
      (((s₀.memos eager).get .whnfCore).get? e = some r ∨
        s₀.getL ((Slot.whnfCore).sid eager) e = some r) := by
  split at hr
  · rename_i hc
    have hcf : cheap = false := by cases cheap with | false => rfl | true => simp at hc
    simp only [whnfCoreLookupH, Bool.false_eq_true, ite_false, probeU, bind, StateT.bind, get,
      getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind] at hr
    cases hq : ((s₀.memos eager).get .whnfCore).get? e with
    | some r' =>
      rw [hq] at hr
      have h1 := Except.ok.inj hr
      refine ⟨(congrArg Prod.snd h1).symm, fun r hor => ⟨hcf, Or.inl ?_⟩⟩
      exact (congrArg Prod.fst h1).trans hor
    | none =>
      rw [hq] at hr
      cases hb : fe.ovl.isEmpty with
      | false =>
        simp only [hb, Bool.not_false, ite_true] at hr
        have h1 := Except.ok.inj hr
        refine ⟨(congrArg Prod.snd h1).symm, fun r hor => ⟨hcf, Or.inr ?_⟩⟩
        exact (congrArg Prod.fst h1).trans hor
      | true =>
        simp only [hb, Bool.not_true, Bool.false_eq_true, ite_false] at hr
        have h1 := Except.ok.inj hr
        refine ⟨(congrArg Prod.snd h1).symm, fun r hor => ?_⟩
        exact absurd ((congrArg Prod.fst h1).trans hor) (by simp)
  · obtain ⟨rfl, rfl⟩ := RM.pureA_ok.mp hr
    exact ⟨rfl, fun r hr => nomatch hr⟩

/-- **The loop** (con-leche `whnfCoreLoopI`), by induction on its budget: a successful run answers the
pure `whnfCore` of the term, and every key it stored is backed. -/
theorem whnfCoreLoopH_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k)
    (hι : IotaOK P env fe eager k) (cheap : Bool) (d : Nat) :
    ∀ (n : Nat) (s₀ : RState) (pend : List Handle) (e : Handle) (E : Expr),
      KOKL P env fe s₀ → s₀.store.decodeE e = some E → Expr.WScoped d E →
      PendH eager env cheap d s₀.store pend E →
      RunsA P env fe s₀ (whnfCoreLoopH fe eager k d cheap n pend e)
        (SimE (fun d e => whnfCore .verified eager env d e cheap) d E) := by
  intro n
  induction n with
  | zero =>
    intro s₀ pend e E _ _ _ _
    unfold whnfCoreLoopH
    exact RunsA.throw'
  | succ n ih =>
    intro s₀ pend e E hs he hw hp
    unfold whnfCoreLoopH
    refine RunsA.bind_read (fun a s₁ h => (Red.view_ok.mp h).2) ?_
    intro v hvr
    have hv := (Red.view_ok.mp hvr).1
    split
    ·
      rename_i heasy
      have hval := val_of_easy hv heasy he
      have hE := whnfCore_of_val (eager := eager) (env := env) hval d cheap
      refine RunsA.bind (storeChainFH_runs henv hs he hp hE) ?_
      intro _ s₁ _ hs₁ hx₁ _
      refine RunsA.pure' hs₁ ?_
      exact ⟨E, decodeE_ext hx₁ he, hw, hE⟩
    · refine RunsA.bind_read (fun a s₁ h => (Red.appFn_ok.mp h).2) ?_
      intro h hhr
      have hh := appFnS_decode he (Red.appFn_ok.mp hhr).1
      refine RunsA.bind_read (fun a s₁ h => (Red.view_ok.mp h).2) ?_
      intro hv' _
      refine RunsA.bind_read (fun a s₁ h => (lookup_run h).1) ?_
      intro o hor
      have hlk := (lookup_run hor).2
      cases o with
      | some r =>
        obtain ⟨hcf, hl⟩ := hlk r rfl
        subst hcf
        obtain ⟨a, b, ha, hb, hop⟩ : UEntryOKV env ((Slot.whnfCore).op eager env) s₀.store e r := by
          rcases hl with hl | hT
          · obtain ⟨a, b, ha, hb, -, hop⟩ := (hs.memos eager).slotAt .whnfCore e r hl
            exact ⟨a, b, ha, hb, hop⟩
          · exact hs.lok.getL rfl hT
        rw [he] at ha; cases ha
        have hrun : whnfCore .verified eager env d E false = .ok b := hop d hw.to_wscopedB
        refine RunsA.bind (storeChainFH_runs henv hs hb hp hrun) ?_
        intro _ s₁ _ hs₁ hx₁ _
        refine RunsA.pure' hs₁ ?_
        exact ⟨b, decodeE_ext hx₁ hb, whnfCore_WScoped henv hrun hw, hrun⟩
      | none =>
        refine RunsA.bind (whnfCoreStepH_runs henv hk hι cheap hs he hh hw) ?_
        intro st s₁ _ hs₁ hx₁ ⟨R, hR, hrel⟩
        have he₁ := decodeE_ext hx₁ he
        cases st with
        | done r =>
          cases R with
          | cont _ => exact absurd hrel id
          | done x =>
            obtain ⟨hr, hwx⟩ := hrel
            have hE : whnfCore .verified eager env d E cheap = .ok x := whnfCore_of_stepW_done hR
            refine RunsA.bind (storeChainFH_runs henv hs₁ hr
              ((hp.ext hx₁).pushKey _ he₁ hw) hE) ?_
            intro _ s₂ _ hs₂ hx₂ _
            refine RunsA.pure' hs₂ ?_
            exact ⟨x, decodeE_ext hx₂ hr, hwx, hE⟩
        | cont e' =>
          cases R with
          | done _ => exact absurd hrel id
          | cont x =>
            obtain ⟨hr, hwx⟩ := hrel
            refine RunsA.mono (ih s₁ _ e' x hs₁ hr hwx (((hp.ext hx₁).pushKey _ he₁ hw).cont hR)) ?_
            intro st' r' _ ⟨v', hv', hwv', hop'⟩
            exact ⟨v', hv', hwv', whnfCore_of_stepW_cont hR hop'⟩

theorem whnfCoreBodyH_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k)
    (hι : IotaOK P env fe eager k) (c : Bool) :
    BodyRunsA P env fe (whnfCoreBodyH fe eager k c) (fun d e => whnfCore .verified eager env d e c) :=
  fun s₀ d i e hs hd hw =>
    whnfCoreLoopH_runs henv hk hι c d _ s₀ [] i e hs hd hw PendH.nil

/-- **L-RED of the `whnfCore` body, from the ι step's hypothesis**. -/
theorem whnfCoreBodyH_spec_of (henv : EnvWF env)
    (hι : ∀ eager k, KnotSpec P env fe eager k → IotaOK P env fe eager k) :
    ∀ eager k, KnotSpec P env fe eager k → ∀ c,
      BodySpec P env fe (whnfCoreBodyH fe eager k c)
        (fun d e => whnfCore .verified eager env d e c) :=
  fun eager k hk c => bodySpec_of_runsA (whnfCoreBodyH_runs henv hk (hι eager k hk) c)

theorem decL_of_argsDec {st : Store} {args : Array Handle} {As : Array Expr}
    (ha : ArgsDec st args As) : DecL st args.toList As.toList := by
  unfold DecL
  apply List.ext_getElem
  · simp [ha.1]
  · intro i h1 h2
    simp only [List.getElem_map, Array.getElem_toList]
    have h1' : i < args.size := by simpa using h1
    have h2' : i < As.size := by simpa [ha.1] using h1
    exact ha.2 i h1' h2'

theorem iotaOK_of_sim (henv : EnvWF env) (hk : KnotSpec P env fe eager k) :
    IotaOK P env fe eager k := by
  intro s₀ d c us cv mI rP isK rules args C US As hs hc hus hfc hlvl ha hwA hn
  refine RunsA.mono (iotaRecH_sim henv hk hs hfc hc hus hlvl (by rw [ha.1]; exact hn)
    (decL_of_argsDec ha) hwA) ?_
  intro st o _ ⟨oE, h1, h2⟩
  refine ⟨oE, h2, ?_⟩
  cases o <;> cases oE <;> simp_all [OptRelS, SimOE]

/-- **L-RED of the `whnfCore` body** (the `whnfCore` field of `BodiesOK P env fe B` for
`B.whnfCore = whnfCoreBodyH fe`). Proved from `whnfCoreBodyH_spec_of` and `iotaOK_of_sim`. -/
theorem whnfCoreBodyH_spec (P env : Env) (fe : EnvV) (henv : EnvWF env) :
    ∀ eager k, KnotSpec P env fe eager k → ∀ c,
      BodySpec P env fe (whnfCoreBodyH fe eager k c)
        (fun d e => whnfCore .verified eager env d e c) :=
  whnfCoreBodyH_spec_of henv (fun _ _ hk => iotaOK_of_sim henv hk)

end ConLecheX86.Link
