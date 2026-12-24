-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module
public import ConLecheX86.M3b.Hyp
public import ConLecheX86.M3b.InferPure
public import ConLecheX86.M3b.ProjLemmas
public import ConLecheX86.M3b.ProjGuardLink
public import ConLeche.Verify.ProjGuard
public import ConLecheX86.M1.LinkHdr

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

structure ProjIfaceOK (P env : Env) (fe : EnvV) : Prop where
  /-- `formerResSort` on a handle: a level handle of the sort the stored type ends in,
  or none (M3a) -/
  formerResSortH : ∀ {s₀ : RState} {t : H} {T : Expr}, KOKL P env fe s₀ → s₀.store.decodeE t = some T →
    Runs P env fe s₀ (formerResSortH t) (fun st o => o.map st.decodeL = (formerResSort T).map some)
  /-- `formerSortLoop r.whnf` over a record that
  simulates `r` (M3a) -/
  formerSortLoopH : ∀ {k : KnotH} {r : CoreFns}, EnvWF env → RecSpec P env fe k r →
    ∀ {s₀ : RState} {d n : Nat} {e : H} {E : Expr}, KOKL P env fe s₀ → s₀.store.decodeE e = some E →
    Expr.WScoped d E →
    Runs P env fe s₀ (formerSortLoopH k d n e)
      (fun st o => ∃ O, formerSortLoop r.whnf d n E = .ok O ∧ o.map st.decodeL = O.map some)

variable {P env : Env} {fe : EnvV} {k : KnotH} {r : CoreFns}

/-! ## The guard -/

/-- **The guard's rows, all at the depth `d`** against `checkGuardRows r.inferIO r.whnf`. -/
theorem checkGuardRowsH_runs (hk : RecSpec P env fe k r) (g : Level) {d : Nat} :
    ∀ (rows : List H) (ROWS : List Expr) (s₀ : RState), KOKL P env fe s₀ →
      rows.map s₀.store.decodeE = ROWS.map some → (∀ x ∈ ROWS, Expr.WScoped d x) →
      Runs P env fe s₀ (checkGuardRowsH k g d rows)
        (fun _ _ => checkGuardRows r.inferIO r.whnf g (ROWS.map fun x => (d, x)) = .ok ())
  | [], ROWS, s₀, hs, hm, _ => by
    cases ROWS with
    | nil => exact Runs.pure' hs rfl
    | cons _ _ => simp at hm
  | dom :: rest, ROWS, s₀, hs, hm, hw => by
    cases ROWS with
    | nil => simp at hm
    | cons DOM REST =>
      simp only [List.map_cons, List.cons.injEq] at hm
      obtain ⟨hdom, hrest⟩ := hm
      unfold checkGuardRowsH
      refine Runs.bind (hk.inferIO s₀ d dom DOM hs hdom (hw DOM List.mem_cons_self)) ?_
      rintro t s₁ - hs₁ hx₁ ⟨TT, htt, hwt, hinf⟩
      refine Runs.bind (hk.whnf s₁ d t TT hs₁ htt hwt) ?_
      rintro w s₂ - hs₂ hx₂ ⟨W, hW, -, hwh⟩
      refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
      intro v hv
      have hv := (viewE_ok.mp hv).1
      split
      · rename_i u
        have hd := decodeE_of_view hs₂.wf hv
        simp only at hd
        rw [hW] at hd
        obtain ⟨U, hU, hWU⟩ := Option.map_eq_some_iff.mp hd.symm
        subst hWU
        refine Runs.bind_read (fun _ _ h => (levelOf_ok.mp h).2) ?_
        intro uL huL
        have huL := (levelOf_ok.mp huL).1
        rw [hU] at huL
        cases huL
        refine ProjH.runs_unless ?_
        intro hz
        refine (checkGuardRowsH_runs hk g rest REST s₂ hs₂
          (ProjH.mapDecE_ext (hx₁.trans hx₂) hrest) fun x hx => hw x (List.mem_cons_of_mem _ hx)).mono ?_
        intro _ _ _ hq
        simp only [List.map_cons, checkGuardRows, hinf, hwh, bind, Except.bind, hz]
        exact hq
      · exact Runs.failE'

/-- con-leche's rows are well scoped at their depths. -/
theorem projGuardRowsAt_ws {nP idx : Nat} {cty : Expr} {rows : List (Nat × Expr)} (hc : cty.hasFvar = false)
    (h : ProjH.projGuardRowsAt nP idx cty = some rows) : GuardRowsWS rows := by
  unfold ProjH.projGuardRowsAt at h
  split at h
  · rename_i fvs r ho
    have h1 := (openPisAtFvars_WScoped nP cty 0 ho (Expr.WScoped.of_not_hasFvar hc)).2
    rw [Nat.zero_add] at h1
    exact projGuardRowsGo_ws idx h1 h
  · exact nomatch h

/-- **The guard from the depth `D` asks what con-leche's asks from 0.** -/
theorem projGuardH_runs (henv : EnvWF env) (hr : RenLaw r) (hk : RecSpec P env fe k r) (g : Level) {s₀ : RState} {D nP idx : Nat} {cty : H} {CTY : Expr}
    (hs : KOKL P env fe s₀) (hc : s₀.store.decodeE cty = some CTY) (hcl : CTY.hasFvar = false) :
    Runs P env fe s₀ (projGuardH k g D nP idx cty)
      (fun _ _ => ∃ rows, ProjH.projGuardRowsAt nP idx CTY = some rows ∧ checkGuardRows r.inferIO r.whnf g rows = .ok ()) := by
  unfold projGuardH
  refine projGuardK_runs henv hs hc hcl fun s l rows h1 h2 h3 => ?_
  have hws := projGuardRowsAt_ws hcl h2
  have hd : ∀ p ∈ rows, D + p.1 ≤ D + nP + idx := fun p hp => by
    have h4 : guardRowsFrom 0 nP idx CTY = some rows := by rw [guardRowsFrom_zero]; exact h2
    have := guardRowsFrom_depth h4 p hp; omega
  refine (checkGuardRowsH_runs hk g l _ s h1 h3 (fun x hx => ?_)).mono fun _ _ _ hq => ⟨rows, h2, checkGuardRows_up hr g hws hd ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (wscoped_up (hws p hp)).mono (hd p hp)
  · rw [List.map_map] at hq; exact hq

/-- **The sort a projection's rows answer to** against `projGuardSort`. -/
theorem projGuardSortH_runs (henv : EnvWF env) (hI : IfaceOK P env fe) (hJ : ProjIfaceOK P env fe) (hr : RenLaw r)
    (hk : RecSpec P env fe k r) {D : Nat} {s₀ : RState} {cvT : CValH} {caps : IndCapsH} {us : H}
    {CVT : ConstantVal} {CAPS : IndCaps} {USL : List Level} (hs : KOKL P env fe s₀)
    (hcv : s₀.store.decCV cvT = some CVT) (hcaps : s₀.store.decCaps caps = some CAPS)
    (hus : s₀.store.decodeLs us = some USL) (hcl : CVT.type.hasFvar = false) :
    Runs P env fe s₀ (projGuardSortH k D cvT caps us)
      (fun _ o => projGuardSort r.whnf CVT CAPS USL = .ok o) := by
  obtain ⟨-, hlps, hty⟩ := ProjH.decCV_inv hcv
  obtain ⟨hnp, hni⟩ := ProjH.decCaps_inv hcaps
  unfold projGuardSortH
  refine Runs.bind (hJ.formerResSortH hs hty) ?_
  rintro o s₁ - hs₁ hx₁ ho
  split
  · rename_i s
    cases hf : formerResSort CVT.type with
    | none => rw [hf] at ho; simp at ho
    | some S =>
      rw [hf] at ho
      simp only [Option.map_some, Option.some.injEq] at ho
      refine Runs.bind_read (fun _ _ h => (levelOf_ok.mp h).2) ?_
      intro sL hsL
      have hsL := (levelOf_ok.mp hsL).1
      rw [ho] at hsL
      cases hsL
      refine Runs.pure' hs₁ ?_
      simp only [projGuardSort, hf]
      rfl
  · have hf : formerResSort CVT.type = none := by
      cases hf : formerResSort CVT.type with
      | none => rfl
      | some _ => rw [hf] at ho; simp at ho
    refine Runs.bind (hI.instLevelParamsH hs₁ (ProjH.decNs_ext hx₁ hlps) (decodeLs_ext hx₁ hus)
      (decodeE_ext hx₁ hty)) ?_
    rintro ty s₂ - hs₂ hx₂ hty2
    have hcTY : (CVT.type.instantiateLevelParams CVT.levelParams USL).hasFvar = false := by rw [Expr.hasFvar_instantiateLevelParams]; exact hcl
    have hwTY : Expr.WScoped D (CVT.type.instantiateLevelParams CVT.levelParams USL) := Expr.WScoped.of_not_hasFvar hcTY
    refine Runs.bind (hJ.formerSortLoopH henv hk hs₂ hty2 hwTY) ?_
    rintro o2 s₃ - hs₃ hx₃ ⟨O, hO, ho2⟩
    rw [formerSortLoop_closed hr D _ hcTY] at hO
    split
    · rename_i s
      cases O with
      | none => simp at ho2
      | some S =>
        simp only [Option.map_some, Option.some.injEq] at ho2
        refine Runs.bind_read (fun _ _ h => (levelOf_ok.mp h).2) ?_
        intro sL hsL
        have hsL := (levelOf_ok.mp hsL).1
        rw [ho2] at hsL
        cases hsL
        refine Runs.pure' hs₃ ?_
        rw [hnp, hni] at hO
        simp only [projGuardSort, hf, hO, bind, Except.bind]
        rfl
    · exact Runs.failE'

/-- The stored constant's type at the levels (StateC `constTyAtM` on a miss) against con-leche's. -/
theorem constTyOfH_runs (hI : IfaceOK P env fe) {s₀ : RState} {n us : H} {N : Name}
    {USL : List Level} (hs : KOKL P env fe s₀) (hn : s₀.store.decodeN n = some N)
    (hus : s₀.store.decodeLs us = some USL) :
    Runs P env fe s₀ (constTyOfH fe n us) (fun st h => ∃ CI, env.find? N = some CI ∧
      st.decodeE h = some (CI.toConstantVal.type.instantiateLevelParams
        CI.toConstantVal.levelParams USL)) := by
  unfold constTyOfH
  refine Runs.bind_read (fun _ _ h => (findC_ok.mp h).2) ?_
  intro o ho
  have ho := (findC_ok.mp ho).1
  split
  · rename_i ci
    obtain ⟨CI, hdec, hfind⟩ := ProjH.findV_spec hs.view hn ho.symm
    obtain ⟨-, hlps, hty⟩ := ProjH.decCV_inv (ProjH.decCI_cv hdec)
    refine (hI.instLevelParamsH hs hlps hus hty).mono ?_
    intro _ _ _ hq
    exact ⟨CI, hfind, hq⟩
  · exact Runs.failE'

/-- **The rows at a guard sort** against the pure guard's row step. -/
theorem checkProjRowsH_runs (henv : EnvWF env) (hI : IfaceOK P env fe) (hr : RenLaw r)
    (hk : RecSpec P env fe k r) {D : Nat} {s₀ : RState} {entry : ProjEntryH} {E : ProjEntry} {us : H}
    {USL : List Level} {g : Level} (hs : KOKL P env fe s₀) (hE : ProjH.ProjEntryD s₀.store entry E)
    (hus : s₀.store.decodeLs us = some USL) :
    Runs P env fe s₀ (checkProjRowsH k fe D entry us g)
      (fun _ _ => ∃ rows, projGuardRows env.find? E USL = some rows ∧
        checkGuardRows r.inferIO r.whnf g rows = .ok ()) := by
  unfold checkProjRowsH
  refine Runs.bind_read (fun _ _ h => (findC_ok.mp h).2) ?_
  intro o _
  split
  · refine Runs.bind (constTyOfH_runs hI hs hE.ctor hus) ?_
    rintro cty s₁ - hs₁ hx₁ ⟨CI, hCI, hcty⟩
    have hcl : (CI.toConstantVal.type.instantiateLevelParams CI.toConstantVal.levelParams USL).hasFvar = false := by
      rw [Expr.hasFvar_instantiateLevelParams]; exact (henv.consts _ (Env.find?_mem hCI)).1
    refine (projGuardH_runs henv hr hk g hs₁ hcty hcl).mono ?_
    rintro _ _ _ ⟨rows, h1, h2⟩
    refine ⟨rows, ?_, h2⟩
    rw [ProjH.projGuardRows_eq_at, hCI]
    rw [← hE.numParams, ← hE.idx]
    exact h1
  · exact Runs.failE'

/-- **The projection's guard** against `checkProjGuard r.inferIO
r.whnf`. -/
theorem checkProjGuardH_runs (henv : EnvWF env) (hI : IfaceOK P env fe) (hJ : ProjIfaceOK P env fe) (hr : RenLaw r)
    (hk : RecSpec P env fe k r) {D : Nat} {s₀ : RState} {entry : ProjEntryH} {E : ProjEntry} {us : H}
    {USL : List Level} (hs : KOKL P env fe s₀) (hE : ProjH.ProjEntryD s₀.store entry E)
    (hus : s₀.store.decodeLs us = some USL) :
    Runs P env fe s₀ (checkProjGuardH k fe D entry us)
      (fun _ _ => checkProjGuard r.inferIO r.whnf env E USL = .ok ()) := by
  unfold checkProjGuardH
  refine Runs.bind_read (fun _ _ h => (findC_ok.mp h).2) ?_
  intro o ho
  have ho := (findC_ok.mp ho).1
  split
  · rename_i cvT caps
    obtain ⟨C, hdec, hfind⟩ := ProjH.findV_spec hs.view hE.structName ho.symm
    obtain ⟨CVT, CAPS, rfl, hcv, hcaps⟩ := ProjH.decCI_indInfo hdec
    have hcl : CVT.type.hasFvar = false := (henv.consts _ (Env.find?_mem hfind)).1
    refine Runs.bind (projGuardSortH_runs henv hI hJ hr hk hs hcv hcaps hus hcl) ?_
    rintro b s₁ - hs₁ hx₁ hb
    split
    · refine Runs.pure' hs₁ ?_
      simp only [checkProjGuard, hfind, hb, bind, Except.bind]
      rfl
    · rename_i g
      refine (checkProjRowsH_runs henv hI hr hk hs₁ (hE.ext hx₁) (decodeLs_ext hx₁ hus)).mono ?_
      rintro _ _ _ ⟨rows, hp, hq⟩
      simp only [checkProjGuard, hfind, hb, hp, hq, bind, Except.bind]
  · exact Runs.failE'

/-! ## The type at the entry -/

/-- **The field type** against `ProjEntry.typeAt`. -/
theorem projTypeAtH_runs (hI : IfaceOK P env fe) {s₀ : RState} {entry : ProjEntryH} {E : ProjEntry}
    {us : H} {USL : List Level} {targs : List H} {TARGS : List Expr} {pe : H} {PE : Expr}
    (hs : KOKL P env fe s₀) (hE : ProjH.ProjEntryD s₀.store entry E)
    (hus : s₀.store.decodeLs us = some USL) (htargs : targs.map s₀.store.decodeE = TARGS.map some)
    (hpe : s₀.store.decodeE pe = some PE) :
    Runs P env fe s₀ (projTypeAtH entry us targs pe)
      (fun st h => st.decodeE h = some (E.typeAt USL TARGS PE)) := by
  unfold projTypeAtH
  refine Runs.bind (hI.instLevelParamsH hs hE.levelParams hus hE.body) ?_
  rintro b s₁ - hs₁ hx₁ hb
  refine (hI.instListRevH (Vs := TARGS ++ [PE]) hs₁ hb ?_).mono ?_
  · rw [Array.toList_push, List.toList_toArray, List.map_append, List.map_append,
      ProjH.mapDecE_ext hx₁ htargs]
    simp [decodeE_ext hx₁ hpe]
  · intro _ _ _ hq
    rw [hq]
    simp [ProjEntry.typeAt]

/-! ## The clause -/

/-- **The projection clause** (CoreC `inferBodyI` `.proj`) against `inferBody r`'s `.proj` clause. -/
theorem inferProjH_sim (henv : EnvWF env) (hI : IfaceOK P env fe) (hJ : ProjIfaceOK P env fe) (hr : RenLaw r)
    (hk : RecSpec P env fe k r) {d : Nat} {sn pe : H} {SN : Name} {i : Nat} {PE : Expr} {s₀ : RState}
    (hs : KOKL P env fe s₀) (hsn : s₀.store.decodeN sn = some SN) (hpe : s₀.store.decodeE pe = some PE)
    (hw : Expr.WScoped d PE) :
    Runs P env fe s₀ (inferProjH k fe d sn i pe)
      (fun st res => ∃ v, st.decodeE res = some v ∧ Expr.WScoped d v ∧
        inferBody r env d (.proj SN i PE) = .ok v) := by
  unfold inferProjH
  refine Runs.bind (hk.infer s₀ d pe PE hs hpe hw) ?_
  rintro tpe s₁ - hs₁ hx₁ ⟨TPE, htpe, hwtpe, hinf⟩
  refine Runs.bind (hk.whnf s₁ d tpe TPE hs₁ htpe hwtpe) ?_
  rintro te s₂ - hs₂ hx₂ ⟨TE, hte, hwte, hwh⟩
  refine Runs.bind (hI.getAppFnH hs₂ hte) ?_
  rintro hh s₃ - hs₃ hx₃ hhh
  refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
  intro v hv
  have hv := (viewE_ok.mp hv).1
  split
  · rename_i T us
    have hd := decodeE_of_view hs₃.wf hv
    simp only at hd
    rw [hhh] at hd
    obtain ⟨TN, USL, hTN, hUSL, hfn⟩ := opt2_eq_some.mp hd.symm
    refine Runs.bind_read (fun _ _ h => (findProjC_ok.mp h).2) ?_
    intro o ho
    have ho := (findProjC_ok.mp ho).1
    split
    · rename_i entry
      obtain ⟨E, hfp, hED⟩ := ProjH.findProjV_spec hs₃.wf hs₃.view henv hTN ho.symm
      refine Runs.bind (hI.getAppArgsH hs₃ (decodeE_ext hx₃ hte)) ?_
      rintro targs s₄ - hs₄ hx₄ htargs
      have hx04 : s₀.store.Ext s₄.store := ((hx₁.trans hx₂).trans hx₃).trans hx₄
      refine ProjH.runs_unless ?_
      intro hTsn
      have hTN4 := decodeN_ext hx₄ hTN
      have hSN : TN = SN := by
        have hb := beq_decodeN hs₄.wf hTN4 (decodeN_ext hx04 hsn)
        rw [hTsn] at hb
        exact beq_iff_eq.mp hb
      subst hSN
      refine ProjH.runs_unless ?_
      intro hlen
      have hlenE : TE.getAppArgs.length = E.numParams := by
        have := congrArg List.length htargs
        simp only [List.length_map] at this
        rw [← this, hlen, hED.numParams]
      refine Runs.bind_read (fun _ _ h => (lsLen_ok.mp h).2) ?_
      intro usl husl
      have husl := (lsLen_ok.mp husl).1
      have hUSL4 := decodeLs_ext hx₄ hUSL
      rw [lsLen_spec hUSL4] at husl
      cases husl
      split
      · rename_i hlv
        have hlvE : USL.length = E.levelParams.length := by
          rw [hlv, ← ProjH.decNs_length hED.levelParams]
        have hED4 := hED.ext hx₄
        refine Runs.bind (checkProjGuardH_runs henv hI hJ hr hk hs₄ hED4 hUSL4) ?_
        rintro _ s₅ - hs₅ hx₅ hgd
        refine (projTypeAtH_runs hI hs₅ (hED4.ext hx₅) (decodeLs_ext hx₅ hUSL4)
          (ProjH.mapDecE_ext hx₅ htargs) (decodeE_ext (hx04.trans hx₅) hpe)).mono ?_
        intro _ _ _ hres
        refine ⟨_, hres, ?_, ?_⟩
        · exact projEntry_typeAt_WScoped henv hfp USL hlenE (Expr.WScoped.getAppArgs hwte) hw
        · exact inferBody_proj hinf hwh hfn.symm hfp ⟨rfl, hlenE, hlvE⟩ hgd
      · exact Runs.failE'
    · exact ProjH.runs_of_never (ProjH.never_bind (fun _ _ => ProjH.never_bind
        (fun _ _ => ProjH.never_bind (fun _ _ _ _ => RM.failE_ok))))
  · exact Runs.failE'

end ConLecheX86.Link
