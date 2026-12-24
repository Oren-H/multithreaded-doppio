-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module
public import ConLecheX86.M4b.Proof.BlockTail
public import ConLecheX86.M4b.Proof.Install
public import ConLecheX86.M4b.Proof.IotaRead
public import ConLecheX86.M4b.Proof.BlockShape
public import ConLecheX86.M4b.Proof.Rel
public import ConLecheX86.M4b.Proof.Sk.Need
public import ConLecheX86.M4b.Proof.EnvPush
public import ConLecheX86.M4b.Route
public import ConLeche.Verify.Inductives.BlockShapeInv
public import ConLeche.Verify.Cached.PureRun
public import ConLeche.Semantics.Inductives.DeclBlock
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Compat

@[expose] public section

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}

theorem getStore_run_dc {s s' : σ} {st : Store}
    (h : (getStore : AM σ Store) s = .ok (st, s')) : st = IndCtx.store s ∧ s' = s := by
  have e : (getStore : AM σ Store) s = .ok (IndCtx.store s, s) := rfl
  rw [e] at h
  have he := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem view_run_dc {s s' : σ} {h : Handle} {v : NodeE}
    (hrun : view h s = .ok (v, s')) : s' = s ∧ (IndCtx.store s).viewE? h = some v := by
  unfold view at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_run_dc h1
  cases hv : (IndCtx.store s₁).viewE? h with
  | none => rw [hv] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some w =>
    rw [hv] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨rfl, rfl⟩

theorem denoteCIList_ext_dc {st st' : Store} (hx : Store.Ext st st') :
    ∀ {cs : List CInfoH} {xs : List ConstantInfo},
      denoteCIList st cs = some xs → denoteCIList st' cs = some xs
  | [], xs, h => h
  | c :: cs, xs, h => by
    simp only [denoteCIList] at h ⊢
    cases hc : st.decCI c with
    | none => rw [hc] at h; simp at h
    | some y =>
      cases hcs : denoteCIList st cs with
      | none => rw [hc, hcs] at h; simp at h
      | some ys =>
        rw [hc, hcs] at h
        rw [ConLecheX86.Link.decCI_ext hx hc, denoteCIList_ext_dc hx hcs]
        exact h

theorem EnvV.pushAll_base_dc : ∀ (L : List CInfoH) (V : EnvV), (EnvV.pushAll L V).base = V.base
  | [], _ => rfl
  | _ :: L, V => by simp only [EnvV.pushAll, EnvV.pushAll_base_dc L, EnvV.push, EnvV.pushOvl]

theorem piSortTeleLen?_spec_dc : ∀ (fuel : Nat) (h : Handle) (hP : Expr),
    PSpec σ (fun st => Store.decodeE st h = some hP) (Ind.piSortTeleLen? fuel h)
      (RV hP.piSortTeleLen?) := by
  intro fuel
  induction fuel with
  | zero =>
    intro h hP s₀ s' r hok hd hrun
    simp only [Ind.piSortTeleLen?] at hrun
    exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ fuel ih =>
    intro h hP s₀ s' r hok hd hrun
    simp only [Ind.piSortTeleLen?] at hrun
    obtain ⟨v, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, hv⟩ := view_run_dc h1
    have hd' := hd
    rw [decodeE_of_view hok.wf hv] at hd'
    cases v with
    | forallE ty body =>
      obtain ⟨x, y, hx, hy, hxy⟩ := opt2_eq_some.mp hd'
      subst hxy
      obtain ⟨o, s₂, h3, h4⟩ := AM.bind_ok h2
      obtain ⟨hstep, ho⟩ := ih body y s₁ s₂ o hok hy h3
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
      refine ⟨hstep, ?_⟩
      show Option.map (· + 1) o = (Expr.forallE x y).piSortTeleLen?
      rw [ho, Expr.piSortTeleLen?]
    | sort u =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨uP, _, rfl⟩ := Option.map_eq_some_iff.mp hd'
      exact ⟨PStep.refl hok, by show some 0 = _; rw [Expr.piSortTeleLen?]⟩
    | bvar i =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain rfl := (Option.some.inj hd').symm
      exact ⟨PStep.refl hok, by show none = _; rw [Expr.piSortTeleLen?] <;> simp⟩
    | fvar idx ty =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp hd'
      exact ⟨PStep.refl hok, by show none = _; rw [Expr.piSortTeleLen?] <;> simp⟩
    | const n us =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨x, y, _, _, rfl⟩ := opt2_eq_some.mp hd'
      exact ⟨PStep.refl hok, by show none = _; rw [Expr.piSortTeleLen?] <;> simp⟩
    | app f a =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨x, y, _, _, rfl⟩ := opt2_eq_some.mp hd'
      exact ⟨PStep.refl hok, by show none = _; rw [Expr.piSortTeleLen?] <;> simp⟩
    | lam ty b =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨x, y, _, _, rfl⟩ := opt2_eq_some.mp hd'
      exact ⟨PStep.refl hok, by show none = _; rw [Expr.piSortTeleLen?] <;> simp⟩
    | letE ty w b =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨x, y, z, _, _, _, rfl⟩ := opt3_eq_some.mp hd'
      exact ⟨PStep.refl hok, by show none = _; rw [Expr.piSortTeleLen?] <;> simp⟩
    | natLit n =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain rfl := (Option.some.inj hd').symm
      exact ⟨PStep.refl hok, by show none = _; rw [Expr.piSortTeleLen?] <;> simp⟩
    | strLit x =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨y, -, rfl⟩ := decodeE_bytesLit hv hd
      exact ⟨PStep.refl hok, by show none = _; rw [Expr.piSortTeleLen?] <;> simp⟩
    | proj sn i e =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      obtain ⟨x, y, _, _, rfl⟩ := opt2_eq_some.mp hd'
      exact ⟨PStep.refl hok, by show none = _; rw [Expr.piSortTeleLen?] <;> simp⟩

theorem denoteCV_type_dc {st : Store} {cv : CValH} {c : ConstantVal}
    (h : Store.decCV st cv = some c) : st.decodeE cv.type = some c.type := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨_, _, _, _, t, ht, rfl⟩ := h
  exact ht

/-! ## The declared parameter count -/

theorem indParamsOk_tail {nP : Nat} {rest : List CInfoH}
    {xs : List ConstantInfo} {ok : Bool} {s s' : σ} {r : Bool}
    (ih : PSpec σ (fun st => denoteCIList st rest = some xs)
      (Ind.indParamsOk nP rest) (RV (ConLeche.indParamsOk nP xs)))
    (hok : StateOK s) (hcs : denoteCIList (IndCtx.store s) rest = some xs)
    (hrun : (if ok = true then Ind.indParamsOk nP rest
      else (pure false : AM σ Bool)) s = .ok (r, s')) :
    PStep s s' ∧ r = (ok && ConLeche.indParamsOk nP xs) := by
  cases ok with
  | true =>
    simp only [ite_true] at hrun
    obtain ⟨hstep, hr⟩ := ih s s' r hok hcs hrun
    exact ⟨hstep, by rw [hr]; rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩

theorem indParamsOk_spec (nP : Nat) (block : List CInfoH)
    (b : List ConstantInfo) :
    PSpec σ (fun st => denoteCIList st block = some b)
      (Ind.indParamsOk nP block) (RV (ConLeche.indParamsOk nP b)) := by
  induction block generalizing b with
  | nil =>
    intro s₀ s' r hok hd hrun
    simp only [denoteCIList, Option.some.injEq] at hd
    subst hd
    simp only [Ind.indParamsOk] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, by simp [ConLeche.indParamsOk]⟩
  | cons ci rest ih =>
    intro s₀ s' r hok hd hrun
    simp only [denoteCIList] at hd
    cases hc : Store.decCI (IndCtx.store s₀) ci with
    | none => rw [hc] at hd; simp at hd
    | some x =>
      cases hcs : denoteCIList (IndCtx.store s₀) rest with
      | none => rw [hc, hcs] at hd; simp at hd
      | some xs =>
        rw [hc, hcs] at hd
        obtain rfl := Option.some.inj hd
        cases ci with
        | indInfo cvT caps =>
          simp only [Ind.indParamsOk] at hrun
          simp only [Store.decCI, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
            Option.some.injEq] at hc
          obtain ⟨cvP, hcv, capsP, _, rfl⟩ := hc
          obtain ⟨o, s₃, h5, h6⟩ := AM.bind_ok hrun
          obtain ⟨hstep1, ho⟩ :=
            piSortTeleLen?_spec_dc Ind.coreWalkFuel cvT.type cvP.type s₀ s₃ o
              hok (denoteCV_type_dc hcv) h5
          cases o with
          | none =>
            obtain ⟨ok, s₂, h7, h4⟩ := AM.bind_ok h6
            obtain ⟨rfl, rfl⟩ := AM.pure_ok h7
            have hcs₂ := denoteCIList_ext_dc hstep1.ext hcs
            obtain ⟨hstep2, hr⟩ := indParamsOk_tail (ih xs) hstep1.ok hcs₂ h4
            refine ⟨hstep1.trans hstep2, ?_⟩
            show r = _
            rw [hr]
            simp only [ConLeche.indParamsOk, List.all_cons, ← ho, Bool.true_and]
          | some n =>
            obtain ⟨ok, s₂, h7, h4⟩ := AM.bind_ok h6
            obtain ⟨rfl, rfl⟩ := AM.pure_ok h7
            have hcs₂ := denoteCIList_ext_dc hstep1.ext hcs
            obtain ⟨hstep2, hr⟩ := indParamsOk_tail (ih xs) hstep1.ok hcs₂ h4
            refine ⟨hstep1.trans hstep2, ?_⟩
            show r = _
            rw [hr]
            simp only [ConLeche.indParamsOk, List.all_cons, ← ho]
        | ctorInfo cv nPc nF T =>
          simp only [Store.decCI, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
            Option.some.injEq] at hc
          obtain ⟨cvP, _, TP, _, rfl⟩ := hc
          simp only [Ind.indParamsOk] at hrun
          obtain ⟨ok, s₂, h3, h4⟩ := AM.bind_ok hrun
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h3
          obtain ⟨hstep, hr⟩ := indParamsOk_tail (ih xs) hok hcs h4
          refine ⟨hstep, ?_⟩
          show r = _
          rw [hr]
          simp only [ConLeche.indParamsOk, List.all_cons]
        | axiomInfo v =>
          simp only [Store.decCI, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
            Option.some.injEq] at hc
          obtain ⟨cvP, _, rfl⟩ := hc
          simp only [Ind.indParamsOk] at hrun
          obtain ⟨ok, s₂, h3, h4⟩ := AM.bind_ok hrun
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h3
          obtain ⟨hstep, hr⟩ := indParamsOk_tail (ih xs) hok hcs h4
          refine ⟨hstep, ?_⟩
          show r = _
          rw [hr]
          simp only [ConLeche.indParamsOk, List.all_cons]
        | defnInfo v e hint =>
          simp only [Store.decCI, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
            Option.some.injEq] at hc
          obtain ⟨cvP, _, eP, _, rfl⟩ := hc
          simp only [Ind.indParamsOk] at hrun
          obtain ⟨ok, s₂, h3, h4⟩ := AM.bind_ok hrun
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h3
          obtain ⟨hstep, hr⟩ := indParamsOk_tail (ih xs) hok hcs h4
          refine ⟨hstep, ?_⟩
          show r = _
          rw [hr]
          simp only [ConLeche.indParamsOk, List.all_cons]
        | thmInfo v =>
          simp only [Store.decCI, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
            Option.some.injEq] at hc
          obtain ⟨cvP, _, rfl⟩ := hc
          simp only [Ind.indParamsOk] at hrun
          obtain ⟨ok, s₂, h3, h4⟩ := AM.bind_ok hrun
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h3
          obtain ⟨hstep, hr⟩ := indParamsOk_tail (ih xs) hok hcs h4
          refine ⟨hstep, ?_⟩
          show r = _
          rw [hr]
          simp only [ConLeche.indParamsOk, List.all_cons]
        | recInfo v mI rP k rs =>
          simp only [Store.decCI, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
            Option.some.injEq] at hc
          obtain ⟨cvP, _, rsP, _, rfl⟩ := hc
          simp only [Ind.indParamsOk] at hrun
          obtain ⟨ok, s₂, h3, h4⟩ := AM.bind_ok hrun
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h3
          obtain ⟨hstep, hr⟩ := indParamsOk_tail (ih xs) hok hcs h4
          refine ⟨hstep, ?_⟩
          show r = _
          rw [hr]
          simp only [ConLeche.indParamsOk, List.all_cons]

/-! ## The pure side's step lemma -/

theorem checkDecl_ind_route {μ : CheckMode} {pins : List NatOpPinSet} {env : Env}
    {b : List ConstantInfo} {nP : Nat}
    (hparams : ConLeche.indParamsOk nP b = true) :
    ConLeche.checkDeclKind (pureOps μ) pins env (.indDecl b nP)
      = (match ConLeche.readBlock nP b with
         | .ok p => do
           let env' ← ConLeche.checkBlock (pureOps μ) env b p
           match ConLeche.blockReadsOk env'.find? p with
           | .ok _ => pure env'
           | .error e => throw e
         | .error e => throw e) := by
  simp only [ConLeche.checkDeclKind, hparams, ite_true]
  rfl

/-! ## The route, as its delta -/

/-- `find?` reads the constants only: the environment the read's view denotes and the installed one
answer alike. -/
theorem find?_pushDelta_dc (P : Env) (LP : List ConstantInfo) (QP : List ProjTable) :
    (⟨LP.reverse ++ P.consts, P.tables⟩ : Env).find? = (P.pushDelta LP QP).find? := by
  funext n
  simp only [Env.find?, Env.pushDelta]

theorem checkIndDelta_bridge {fe : EnvV} {s s' : σ} {block : List CInfoH} {b : List ConstantInfo}
    {nP : Nat} {pinsP : List NatOpPinSet} {L : List CInfoH} {Q : List ProjTableH}
    (hok : FoldOK Pf Pf fe s)
    (hb : denoteCIList (IndCtx.store s) block = some b)
    (hrun : Ind.checkIndDelta fe block nP s = .ok ((L, Q), s')) :
    IndOut Pf fe s s' (∃ (LP : List ConstantInfo) (QP : List ProjTable),
      ConLeche.checkDeclKind (ConLeche.pureOps .verified) pinsP Pf (.indDecl b nP)
        = .ok (Pf.pushDelta LP QP) ∧
      denoteCIList (IndCtx.store s') L = some LP ∧
      denoteProjTableList (IndCtx.store s') Q = some QP ∧
      (LP.map (·.name)).Nodup ∧ (∀ c ∈ LP, Pf.find? c.name = none) ∧
      (∀ c ∈ LP, Kept.ConstResT (Pf.pushDelta LP QP) c) ∧
      ∀ t ∈ QP, ∀ b ∈ t.bodies, ResT (Pf.pushDelta LP QP) b) := by
  have hok0 := hok.check
  have hwfP := hok.envWF
  simp only [Ind.checkIndDelta] at hrun
  obtain ⟨ok, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨st1, hok1⟩ := indParamsOk_spec (σ := σ) nP block b s s₁ ok hok0.state hb h1
  cases ok with
  | false =>
    simp only [Bool.not_false, ite_true] at h2
    exact absurd h2 (fun h => AM.fail_ok h)
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h2
  have hparams : ConLeche.indParamsOk nP b = true := hok1.symm
  have c1 : CheckOK Pf Pf fe s₁ := (st1.toCore hok0).ok
  have hb₁ := denoteCIList_ext_dc st1.ext hb
  obtain ⟨rb, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨c2, hro⟩ := readBlock_spec (σ := σ) (Pf := Pf) (env := Pf) fe nP block b s₁ s₂ rb c1 hb₁ h3
  cases rb with
  | error e => exact absurd h4 (fun h => AM.fail_ok h)
  | ok p =>
  obtain ⟨q, hq, hp⟩ := hro
  have hq' : ConLeche.readBlock nP b = .ok q := by
    revert hq; cases ConLeche.readBlock nP b <;> simp [Except.toOption]
  have hd := readBlock_declared hq'
  have hlps := (readBlock_inv hq').2.2.2.1
  have hb₂ := denoteCIList_ext_dc c2.ext hb₁
  obtain ⟨⟨cs, Q'⟩, s₃, h5, h6⟩ := AM.bind_ok h4
  have hout := checkBlockDelta_bridge (σ := σ) c2.ok hwfP (EnvRel.ofCheck c2.ok) hb₂ hp hd hlps h5
  obtain ⟨QP, hF, hcs, hQ, hresM, hresR⟩ := hout.run
  obtain ⟨recs, s₄a, h7, h8⟩ := AM.bind_ok h6
  have hp₃ := dShape_ext hout.ext _ _ hp
  obtain ⟨-, hrs, -⟩ := dShape_inv hp₃
  obtain ⟨st4a, hrecsa⟩ := blockRecs_run (σ := σ) p.recs q.recs hout.state hp₃ hrs h7
  obtain ⟨ubg, s₄, hbg, h8'⟩ := AM.bind_ok h8
  have ebump : s₄ = Nat.repeat IndCtx.bumpGen (cs, Q').fst.length s₄a := AM.modify_ok hbg
  have qbg : PStep s₄a s₄ := by rw [ebump]; exact PStep.bumpN st4a.ok _
  have ebg : IndCtx.store s₄ = IndCtx.store s₄a := by rw [ebump]; exact store_bumpN _ _
  have st4 : PStep s₃ s₄ :=
    ⟨qbg.ok, st4a.ext.trans qbg.ext, fun P env V h => qbg.kok P env V (st4a.kok P env V h)⟩
  have hrecs := hrecsa
  rw [← ebg] at hrecs
  obtain ⟨bb, s₅, h9, h10⟩ := AM.bind_ok h8'
  have hk4 : KOK Pf Pf fe s₄ := st4.kok _ _ _ hout.kok
  have hwf4 := (hI (σ := σ)).wf hk4
  have hV4 : EnvOKV (IndCtx.store s₄) fe Pf := (hI (σ := σ)).view hk4
  have hcs4 : cs.mapM (IndCtx.store s₄).decCI = some (ConLeche.blockConstants q) := by
    rw [← denoteCIList_eq_mapM]; exact denoteCIList_ext_dc st4.ext hcs
  have hE : IFEnvOK ⟨(ConLeche.blockConstants q).reverse ++ Pf.consts, Pf.tables⟩ (fe.pushAll cs) s₄ :=
    ⟨EnvOKV.pushAll hwf4 hV4 hcs4, ⟨Pf, Pf, fe, hk4, (EnvV.pushAll_base_dc cs fe).symm⟩⟩
  have c4 : CheckOK Pf Pf fe s₄ := ⟨st4.ok, hk4, hok0.ext⟩
  obtain ⟨c5, hx5, hread⟩ := recsRead_bridge (σ := σ) (Pf := Pf) c4 hE hrecs h9
  cases bb with
  | false => simp only [Bool.false_eq_true, ite_false] at h10; exact absurd h10 (fun h => AM.fail_ok h)
  | true =>
  simp only [ite_true] at h10
  obtain ⟨hLQ, rfl⟩ := AM.pure_ok h10
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hLQ
  have hreads : ConLeche.blockReadsOk (Pf.pushDelta (ConLeche.blockConstants q) QP).find? q = .ok () := by
    rw [ConLeche.blockReadsOk, ← find?_pushDelta_dc]; exact hread rfl
  have hfresh := ConLeche.Cached.blockRun_fresh hd (ConLeche.Semantics.blockRun_of hd hF)
  have hx35 : Store.Ext (IndCtx.store s₃) (IndCtx.store s₅) := st4.ext.trans hx5
  have hx35' : Store.Ext (IndCtx.store s₃)
      (IndCtx.store (Nat.repeat IndCtx.bumpGen
        (if (EnvV.pushAll L fe).ovl.isEmpty = true then 0 else 1) s₅)) := by
    rw [store_bumpN]; exact hx35
  have hpure : ConLeche.checkDeclKind (ConLeche.pureOps .verified) pinsP Pf (.indDecl b nP) =
      .ok (Pf.pushDelta (ConLeche.blockConstants q) QP) := by
    rw [checkDecl_ind_route hparams, hq']
    simp only [FOk] at hF
    simp only [bind, Except.bind, hF, hreads, pure, Except.pure]
  refine ⟨(PStep.bumpN c5.state _).ok,
    st1.ext.trans (c2.ext.trans (hout.ext.trans hx35')),
    (PStep.bumpN c5.state _).kok _ _ _ c5.kok,
    ConLeche.blockConstants q, QP, ?_, denoteCIList_ext_dc hx35' hcs,
    denoteProjTableList_ext hx35' hQ, hfresh.1, fun c hc => hfresh.2 _ (List.mem_map_of_mem hc),
    blockRes_shape hwfP hpure hq' hresM hresR⟩
  exact hpure

/-! ## The route -/

theorem checkIndRoute_bridge {fe fe' : EnvV}
    {s s' : σ} {block : List CInfoH} {b : List ConstantInfo}
    {nP : Nat} {pinsP : List NatOpPinSet}
    (hok : FoldOK Pf Pf fe s)
    (hb : denoteCIList (IndCtx.store s) block = some b)
    (hrun : Ind.checkIndRoute fe block nP s = .ok (fe', s')) :
    IndOut Pf fe s s' (∃ env',
      ConLeche.checkDeclKind (ConLeche.pureOps .verified) pinsP Pf (.indDecl b nP)
        = .ok env') := by
  simp only [Ind.checkIndRoute] at hrun
  obtain ⟨⟨L, Q⟩, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨-, rfl⟩ := AM.pure_ok h2
  have h := checkIndDelta_bridge (pinsP := pinsP) hok hb h1
  obtain ⟨LP, QP, hpure, -⟩ := h.run
  exact ⟨h.state, h.ext, h.kok, ⟨_, hpure⟩⟩

/-! ## `IndSpec` -/

theorem indSpec_of_bridge : IndSpec σ := by
  refine ⟨?_⟩
  intro env fe fe' s s' block b nP pinsP hok hb hrun
  have h := checkIndRoute_bridge (Pf := env) (pinsP := pinsP) hok hb hrun
  exact ⟨h.state, h.ext, h.run⟩

end ConLecheX86.Link.Ind
