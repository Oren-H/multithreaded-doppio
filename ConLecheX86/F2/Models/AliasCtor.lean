-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.F2.Models.AliasInd
public import ConLecheX86.M4b.GenRec
public import ConLecheX86.M4b.IotaRead
public import ConLecheX86.M4b.StructParts
public import ConLecheX86.M4b.SumInstall
public import ConLecheX86.M4b.Proof.StructParts
public import ConLecheX86.M4b.Proof.GenRec
public import ConLecheX86.M4b.Proof.SumInstall
public import ConLecheX86.M4b.Proof.IotaRead
import all ConLecheX86.M4b.Proof.StructParts
import all ConLecheX86.M4b.Proof.GenRec
import all ConLecheX86.M4b.Proof.SumInstall
import all ConLecheX86.M4b.Proof.IotaRead

@[expose] public section

open ConLeche ConLecheX86.Model

namespace ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ]

/-- `classRulesOk` with the rule levels through the maker form of `paramLevels`. -/
def classRulesOkMk (mode : CheckMode) (feR : EnvV) (pushed : List Handle) (g : ClassGen)
    (recCls : List Nat) (cvGs : List CValH) (cvR : CValH)
    (c : Nat) : List ClassCtor → AM σ (List Handle)
  | [] => pure []
  | x :: xs => do
    let rlvls ← paramLevelsMk cvR.levelParams
    match ← classGenRule g recCls cvGs rlvls c x with
    | none => fail (.invalid "generated recursor: the rule of  calls a class whose recursor \
        the stream omits (official: unknown constant)")
    | some gen => do
      let r ← classRuleOk mode feR pushed cvR (g.nP + g.slots.length + x.nF) gen
      let rs ← classRulesOkMk mode feR pushed g recCls cvGs cvR c xs
      pure (r :: rs)

/-- `ctorLevelsAt` with both list makers through the alias. -/
def ctorLevelsAtMk (rl : RecRuleH) (ctorLps : List Handle) : AM σ Handle := do
  match rl.fire with
  | .nested lvls _ => internLsNodeMk lvls
  | .levels lvls => internLsNodeMk lvls
  | .plain => paramLevelsMk ctorLps

/-- `structCtorResidOk` with the family's levels through the maker form of `paramLevels`. -/
def structCtorResidOkMk (T : Handle) (lps : List Handle) (nP o nIdx : Nat)
    (cbody : Handle) : AM σ Bool := do
  let us ← paramLevelsMk lps
  let hd ← internE (.const T us)
  let fn ← getAppFn coreWalkFuel cbody
  let args ← getAppArgs coreWalkFuel cbody
  let ps ← structPsAt o nP
  pure (fn == hd && args.length == nP + nIdx && args.take ps.length == ps)

def checkSumCtorMk (mode : CheckMode) (fe₀ fe : EnvV) (T : Handle)
    (lps : List Handle) (nP nIdx : Nat) (resSort : Handle) (isProp large : Bool)
    (cvC : CValH) (nF : Nat) (cvTa : CValH) : AM σ Unit := do
  checkConstantVal mode fe cvC false false false
  let (_, cbody) ← unwrapOr (← stripPis (nP + nF) cvC.type)
    (.notImplemented "direct sum: constructor telescope")
  unless ← structCtorResidOkMk T lps nP nF nIdx cbody do
    fail (.invalid "direct sum: invalid constructor return type")
  let cq ← unwrapOr (← openPisAtFvarsF nP cvC.type 0)
    (.notImplemented "direct sum: constructor telescope")
  let tq ← unwrapOr (← openPisAtFvarsF nP cvTa.type 0)
    (.notImplemented "direct sum: type former telescope")
  let tdoms ← fvarTypeDs tq.1
  checkStructDomsAt mode fe 0 cq.1 tdoms nP
  let xq ← unwrapOr (← openPisAtFvarsF nF cq.2 nP)
    (.notImplemented "direct sum: constructor field telescope")
  let us ← paramLevelsMk lps
  let hd ← internE (.const T us)
  let xfn ← getAppFn coreWalkFuel xq.2
  let xargs ← getAppArgs coreWalkFuel xq.2
  unless xfn == hd && xargs.take nP == cq.1 && xargs.length == nP + nIdx do
    fail (.notImplemented "direct sum: opened constructor residual")
  let idxArgs := xargs.drop nP
  unless ← fieldDomsResolve fe₀ xq.1 do
    fail (.notImplemented "direct sum: field domain after the block")
  unless ← idxArgsResolve fe₀ idxArgs do
    fail (.invalid "direct sum: index expression mentions the block")
  checkStructFieldSortsI mode fe isProp large resSort nP xq.1 idxArgs nF

end ConLecheX86.Model.Ind

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}

theorem internLsNodeMk_run' {s s' : σ} {hs : List Handle} {h : Handle} {lus : List Level}
    (hok : StateOK s) (hd : denoteLList (IndCtx.store s) hs = some lus)
    (hrun : (Ind.internLsNodeMk hs : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeLs h = some lus := by
  rw [denoteLList_eq_decodeLList'] at hd
  have hk : (IndCtx.store s).KidsOK (.ls hs) := by
    have h0 := decodeLList_isSome (IndCtx.store s) hs
    rw [hd] at h0
    exact List.all_eq_true.mp h0.symm
  unfold Ind.internLsNodeMk Ind.internMk at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := getStore_ok' h1
  rw [hst1, hs1] at h2
  revert h2
  cases hi : (IndCtx.store s).internMk (.ls hs) with
  | none => intro h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨h₀, st'⟩ := p
    intro h2
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
    have e2 := setStore_ok' h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    subst e2
    have hst : IndCtx.store (IndCtx.setStore s st') = st' := (hI (σ := σ)).store_set s st'
    have hi' : (IndCtx.store s).internLsMk hs = some (_, st') := hi
    obtain ⟨hwf', -, hdec⟩ := internLsMk_spec hok.wf hd hi'
    exact ⟨PStep.ofGrows' hok (Kept.internMk_grows hok.wf hk hi) hwf', by rw [hst]; exact hdec⟩

/-- `paramLevels_spec` at the maker form. -/
theorem paramLevelsMk_spec (lps : List Handle) (lpsP : List ConLeche.Name) :
    PSpec σ (fun st => denoteNList st lps = some lpsP)
      (Ind.paramLevelsMk lps) (RLs (lpsP.map Level.param)) := by
  intro s₀ s' r hok hd hrun
  simp only [Ind.paramLevelsMk] at hrun
  obtain ⟨us, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hstep1, hus⟩ := paramLevels_go_run lps hok hd h1
  obtain ⟨hstep2, hr⟩ := internLsNodeMk_run' hstep1.ok hus h2
  exact ⟨hstep1.trans hstep2, hr⟩

/-- `structCtorResidOk_spec` at the site form. -/
theorem structCtorResidOkMk_spec (T : Handle) (TP : ConLeche.Name)
    (lps : List Handle) (lpsP : List ConLeche.Name) (nP o nIdx : Nat)
    (cbody : Handle) (cbodyP : Expr) :
    PSpec σ (fun st => Store.decodeN st T = some TP ∧
        denoteNList st lps = some lpsP ∧
        Store.decodeE st cbody = some cbodyP)
      (Ind.structCtorResidOkMk T lps nP o nIdx cbody)
      (RV (ConLeche.structCtorResidOk TP lpsP nP o nIdx cbodyP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hT, hlps, hcb⟩ := hp
  simp only [Ind.structCtorResidOkMk] at hrun
  obtain ⟨us, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hus⟩ := paramLevelsMk_spec lps lpsP _ _ us hok hlps h1
  obtain ⟨hd, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨hs2, hhd⟩ := internConstE_run'_sp hs1.ok (decodeN_ext hs1.ext hT) hus h3
  have hcb2 : Store.decodeE (IndCtx.store s₂) cbody = some cbodyP :=
    decodeE_ext (hs1.ext.trans hs2.ext) hcb
  obtain ⟨fn, s₃, h5, h6⟩ := AM.bind_ok h4
  obtain ⟨rfl, hfn⟩ := getAppFn_run' _ hs2.ok hcb2 h5
  obtain ⟨args, s₄, h7, h8⟩ := AM.bind_ok h6
  obtain ⟨rfl, hargs⟩ := getAppArgs_run' _ hs2.ok hcb2 h7
  obtain ⟨ps, s₅, h9, h10⟩ := AM.bind_ok h8
  obtain ⟨hs5, hps0⟩ := structPsAt_spec o nP _ _ ps hs2.ok trivial h9
  have hps : denoteEList (IndCtx.store s₅) ps = some (ConLeche.structPsAt o nP) := by
    rw [denoteEList_eq_mapM]; exact hps0
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h10
  refine ⟨hs1.trans (hs2.trans hs5), ?_⟩
  show _ = ConLeche.structCtorResidOk TP lpsP nP o nIdx cbodyP
  have hlen : ps.length = nP := by
    have := denoteEList_len' hps
    simpa [ConLeche.structPsAt] using this
  have hargs5 := denoteEList_ext'_sp hs5.ext hargs
  rw [hlen, ConLeche.structCtorResidOk,
    beq_decodeE hs5.ok.wf (decodeE_ext hs5.ext hfn) (decodeE_ext hs5.ext hhd),
    ← beq_of_denoteEList'_sp hs5.ok.wf (denoteEList_take' hargs5 nP) hps,
    denoteEList_len' hargs5]

/-- `classRulesOk_spec` at the site form. -/
theorem classRulesOkMk_spec {envR env₂ : Env} (feR : EnvV) (pushed : List Handle)
    (pushedP : List ConLeche.Name) (hdp : DomPass envR env₂ pushedP)
    (henvR : EnvWF envR)
    (g : Ind.ClassGen) (gP : ConLeche.ClassGen) (recCls : List Nat)
    (cvGs : List CValH) (cvGsP : List ConstantVal) (cvR : CValH)
    (cvRP : ConstantVal) (c : Nat) :
    ∀ (xs : List Ind.ClassCtor) (xsP : List ConLeche.ClassCtor),
    CSpecF σ Pf envR feR
      (fun st => dClassGen st g = some gP ∧ cvGs.mapM (Store.decCV st) = some cvGsP ∧
        Store.decCV st cvR = some cvRP ∧ xs.mapM (dClassCtor st) = some xsP ∧
        denoteNList st pushed = some pushedP)
      (Ind.classRulesOkMk .verified feR pushed g recCls cvGs cvR c xs)
      (fun st r v => denoteEList st r = some v ∧ ∀ x ∈ v, resolves envR x = true)
      (ConLeche.classRulesOk (pureOps .verified) (mkFEnv env₂) (mkFEnv envR) gP
        (ConLeche.classRecOf recCls cvGsP) cvRP c xsP) := by
  intro xs
  induction xs with
  | nil =>
    intro xsP s₀ s' r hok hpre hrun
    obtain ⟨-, -, -, hxs, -⟩ := hpre
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hxs
    subst hxs
    simp only [Ind.classRulesOkMk] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, [], ⟨rfl, (fun _ h => nomatch h)⟩, by simp only [ConLeche.classRulesOk]; exact FOk.pure _⟩
  | cons x xs ih =>
    intro xsP s₀ s' r hok hpre hrun
    obtain ⟨hg, hcvs, hcvR, hxs, hie⟩ := hpre
    obtain ⟨xP, xsP', rfl, hx, hxs'⟩ := mapM_option_cons_inv hxs
    obtain ⟨hnP, -, -, -, hsl, -, -, -⟩ := dClassGen_inv hg
    have hsll : g.slots.length = gP.slots.length := (ConLeche.option_mapM_length hsl).symm
    have hnF := (dClassCtor_inv hx).2.1
    obtain ⟨-, hlps, -⟩ := decCV_inv_grB' hcvR
    simp only [Ind.classRulesOkMk] at hrun
    simp only [ConLeche.classRulesOk]
    obtain ⟨rl, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hrl⟩ := paramLevelsMk_spec _ _ s₀ s1 rl hok.state hlps k1
    obtain ⟨o, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, ho⟩ := classGenRule_spec g gP recCls cvGs cvGsP rl _ c x xP s1 s2 o p1.ok
      ⟨dClassGen_ext p1.ext _ _ hg, dClassCtor_ext p1.ext _ _ hx,
        dExt_denoteCV.list p1.ext _ _ hcvs, hrl⟩ k2
    have c12 := (p1.trans p2).toCore hok
    cases o with
    | none => exact absurd z2 (fun hc => AM.fail_ok hc)
    | some gen =>
      obtain ⟨genP, hgenP, hgen⟩ := ho
      dsimp only at z2
      obtain ⟨r1, s3, k3, z3⟩ := AM.bind_ok z2
      rw [hnP, hsll, hnF] at k3
      obtain ⟨c3, r1P, ⟨hr1, hres1⟩, hF3⟩ := classRuleOk_spec (Pf := Pf) feR pushed pushedP hdp henvR cvR cvRP _
        gen genP s2 s3 r1 c12.ok
        ⟨dExt_denoteCV c12.ext _ _ hcvR, hgen, denoteNListE_ext_grB' c12.ext _ _ hie⟩ k3
      have c13 := c12.trans c3
      obtain ⟨rs, s4, k4, z4⟩ := AM.bind_ok z3
      obtain ⟨c4, rsP, ⟨hrs, hress⟩, hF4⟩ := ih xsP' s3 s4 rs c3.ok
        ⟨dClassGen_ext c13.ext _ _ hg, dExt_denoteCV.list c13.ext _ _ hcvs,
          dExt_denoteCV c13.ext _ _ hcvR, dClassCtor_ext.list c13.ext _ _ hxs',
          denoteNListE_ext_grB' c13.ext _ _ hie⟩ k4
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z4
      refine ⟨c13.trans c4, r1P :: rsP, ⟨?_, ?_⟩, ?_⟩
      · simp only [denoteEList, denote_ext_grB' hr1 c4.ext, hrs]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hres1
        · exact hress x hx
      · rw [hgenP]
        exact FOk.bind FOk.unwrapOr (FOk.bind hF3 (FOk.bind hF4 (FOk.pure _)))

/-- `checkSumCtor_spec_b` at the site form. -/
theorem checkSumCtorMk_spec_b {env : Env} (fe₀ fe : EnvV)
    (henv : EnvWF env) (T : Handle) (TP : ConLeche.Name)
    (lps : List Handle) (lpsP : List ConLeche.Name) (nP nIdx : Nat)
    (resSort : Handle) (resSortP : Level) (isProp large : Bool)
    (cvC : CValH) (cvCP : ConstantVal) (nF : Nat)
    (cvTa : CValH) (cvTaP : ConstantVal) (env₀ : Env)
    (hws : Expr.WScoped 0 cvTaP.type) (hbase : fe₀.base = fe.base) :
    CSpec σ Pf env fe
      (fun st => Store.decodeN st T = some TP ∧
        denoteNList st lps = some lpsP ∧
        Store.decodeL st resSort = some resSortP ∧
        Store.decCV st cvC = some cvCP ∧
        Store.decCV st cvTa = some cvTaP ∧
        IFEnvOKS env₀ fe₀ st)
      (Ind.checkSumCtorMk .verified fe₀ fe T lps nP nIdx resSort isProp large cvC nF cvTa)
      (fun _ _ =>
        ConLeche.checkSumCtor (ConLeche.pureOps .verified) env₀ env TP lpsP nP
          nIdx resSortP isProp large cvCP nF cvTaP = .ok () ∧ resolves env cvCP.type = true) := by
  intro s₀ s' r hck hpre hrun
  obtain ⟨hT, hlps, hrs, hcvC, hcvTa, hok₀⟩ := hpre
  have hR₀ : RInv_sum' Pf env₀ fe₀ s₀ := ⟨hck.state, hok₀, ⟨env, fe, hck.kok, hbase.symm⟩⟩
  have hnever : ∀ {α β : Type} {e : Ind.CheckError} {g : α → AM σ β},
      AM.Never ((Ind.fail e : AM σ α) >>= g) := fun {_ _ _ _} => AM.Never.fail_any
  simp only [Ind.checkSumCtorMk] at hrun
  obtain ⟨u1, s₂, k1, z2⟩ := AM.bind_ok hrun
  cases u1
  obtain ⟨c12, hF₁, hres₁⟩ := checkConstantVal_crun_sum' henv hck hcvC k1
  have hcA : Store.decCV (IndCtx.store s₂) cvC = some cvCP := denoteCV_ext_sum' hcvC c12.ext
  have x1 := c12.ext
  have hwsA : Expr.WScoped 0 cvCP.type :=
    Expr.WScoped.of_not_hasFvar (ConLeche.checkConstantVal_typeWF hF₁).1
  obtain ⟨o3, s₃, k3, z3⟩ := AM.bind_ok z2
  obtain ⟨q3, s₄, k4, z4⟩ := AM.bind_ok z3
  cases o3 with
  | none => simp only [Ind.unwrapOr] at k4; exact absurd k4 (fun h => AM.fail_ok h)
  | some o3' =>
  simp only [Ind.unwrapOr] at k4
  obtain ⟨hq3, hs4⟩ := AM.pure_ok k4
  subst q3
  obtain ⟨cbs, cbody⟩ := o3'
  obtain ⟨hs3, cxs, cbodyP, hsp, -, hcb⟩ := stripPis_some_sum' c12.ok.state (denoteCV_type_sum' hcA) k3
  rw [hs4, hs3] at z4
  dsimp only at z4
  obtain ⟨b5, s₅, k5, z5⟩ := AM.bind_ok z4
  obtain ⟨p5, hb5⟩ := structCtorResidOkMk_spec T TP lps lpsP nP nF nIdx cbody cbodyP _ _ b5
    c12.ok.state ⟨denoteN_ext_sum' hT x1, denoteNListE_ext_sum' x1 _ _ hlps, hcb⟩ k5
  obtain ⟨hr5, z6⟩ := AM.dunless_ok hnever z5
  rw [hb5] at hr5
  have c5 := c12.trans (p5.toCore c12.ok)
  obtain ⟨o6, s₆, k6, z7⟩ := AM.bind_ok z6
  obtain ⟨p6, ho6⟩ := openPisAtFvarsF_run_sum' c5.ok.state
    (denote_ext_sum' (denoteCV_type_sum' hcA) p5.ext) k6
  obtain ⟨cq, s₇, k7, z8⟩ := AM.bind_ok z7
  cases o6 with
  | none => simp only [Ind.unwrapOr] at k7; exact absurd k7 (fun h => AM.fail_ok h)
  | some o6' =>
  simp only [Ind.unwrapOr] at k7
  obtain ⟨hq6, hs7⟩ := AM.pure_ok k7
  subst cq
  rw [hs7] at z8
  obtain ⟨cfvsP, crestP, hcq, hcfvs, hcrest⟩ := denoteOpen_some_inv_sum' ho6
  have c6 := c5.trans (p6.toCore c5.ok)
  obtain ⟨o8, s₈, k8, z9⟩ := AM.bind_ok z8
  obtain ⟨p8, ho8⟩ := openPisAtFvarsF_run_sum' c6.ok.state
    (denote_ext_sum' (denoteCV_type_sum' hcvTa) (x1.trans (p5.ext.trans p6.ext))) k8
  obtain ⟨tq, s₉, k9, z10⟩ := AM.bind_ok z9
  cases o8 with
  | none => simp only [Ind.unwrapOr] at k9; exact absurd k9 (fun h => AM.fail_ok h)
  | some o8' =>
  simp only [Ind.unwrapOr] at k9
  obtain ⟨hq8, hs9⟩ := AM.pure_ok k9
  subst tq
  rw [hs9] at z10
  obtain ⟨tfvsP, trestP, htq, htfvs, htrest⟩ := denoteOpen_some_inv_sum' ho8
  have c8 := c6.trans (p8.toCore c6.ok)
  obtain ⟨doms, s₁₀, k10, z11⟩ := AM.bind_ok z10
  obtain ⟨p10, hdoms⟩ := fvarTypeDs_run o8'.1 tfvsP c8.ok.state htfvs k10
  have c10 := c8.trans (p10.toCore c8.ok)
  obtain ⟨u11, s₁₁, k11, z12⟩ := AM.bind_ok z11
  have x6_10 : Store.Ext (IndCtx.store s₆) (IndCtx.store s₁₀) := p8.ext.trans p10.ext
  obtain ⟨c11, hF₃⟩ := checkStructDomsAt_spec fe henv 0 o6'.1 doms cfvsP
    (tfvsP.map Expr.fvarTypeD) nP (by
      intro i _ a b ha hb
      refine ⟨openers_typeD_WScoped hcq hwsA i a ha, ?_⟩
      rw [List.getElem?_map] at hb
      cases hti : tfvsP[i]? with
      | none => rw [hti] at hb; exact nomatch hb
      | some t =>
        rw [hti] at hb
        obtain rfl := (Option.some.inj hb).symm
        exact openers_typeD_WScoped htq hws i t hti) _ _ u11 c10.ok
    ⟨denoteEList_ext_sum' x6_10 _ _ hcfvs, hdoms⟩ k11
  have c11' := c10.trans c11
  obtain ⟨o12, s₁₂, k12, z13⟩ := AM.bind_ok z12
  obtain ⟨p12, ho12⟩ := openPisAtFvarsF_run_sum' c11'.ok.state
    (denote_ext_sum' hcrest ((p8.ext.trans p10.ext).trans c11.ext)) k12
  obtain ⟨xq, s₁₃, k13, z14⟩ := AM.bind_ok z13
  cases o12 with
  | none => simp only [Ind.unwrapOr] at k13; exact absurd k13 (fun h => AM.fail_ok h)
  | some o12' =>
  simp only [Ind.unwrapOr] at k13
  obtain ⟨hq12, hs13⟩ := AM.pure_ok k13
  subst xq
  rw [hs13] at z14
  obtain ⟨xfvsP, xrestP, hxq, hxfvs, hxrest⟩ := denoteOpen_some_inv_sum' ho12
  have c12' := c11'.trans (p12.toCore c11'.ok)
  obtain ⟨us, s₁₄, k14, z15⟩ := AM.bind_ok z14
  have x0_12 := c12'.ext
  obtain ⟨p14, hus⟩ := paramLevelsMk_spec lps lpsP _ _ us c12'.ok.state
    (denoteNListE_ext_sum' x0_12 _ _ hlps) k14
  obtain ⟨hd, s₁₅, k15, z16⟩ := AM.bind_ok z15
  obtain ⟨p15, hhd⟩ := internConstE_run_sum' p14.ok
    (denoteN_ext_sum' hT (x0_12.trans p14.ext)) hus k15
  have c15 := c12'.trans ((p14.trans p15).toCore c12'.ok)
  have x12_15 : Store.Ext (IndCtx.store s₁₂) (IndCtx.store s₁₅) := p14.ext.trans p15.ext
  obtain ⟨xfn, s₁₆, k16, z17⟩ := AM.bind_ok z16
  obtain ⟨hs16, hxfn⟩ := getAppFn_run_sum' c15.ok.state (denote_ext_sum' hxrest x12_15) k16
  rw [hs16] at z17
  obtain ⟨xargs, s₁₇, k17, z18⟩ := AM.bind_ok z17
  obtain ⟨hs17, hxargs⟩ := getAppArgs_run_sum' c15.ok.state (denote_ext_sum' hxrest x12_15) k17
  rw [hs17] at z18
  have hwf15 := c15.ok.state.wf
  have x7_15 : Store.Ext (IndCtx.store s₆) (IndCtx.store s₁₅) :=
    (p8.ext.trans p10.ext).trans (c11.ext.trans (p12.ext.trans x12_15))
  have hg := AM.dunless_ok hnever z18
  obtain ⟨hg1, z19⟩ := hg
  rw [← beq_decodeE hwf15 hxfn hhd,
    beq_denoteEList_sum' hwf15 (denoteEList_take_sum' hxargs nP)
      (denoteEList_ext_sum' x7_15 _ _ hcfvs),
    show xargs.length = xrestP.getAppArgs.length from denoteEList_length_sum' hxargs] at hg1
  have hR15 : RInv_sum' Pf env₀ fe₀ s₁₅ :=
    hR₀.mono_gen c15.ok.state c15.ext ⟨env, fe, c15.ok.kok, hbase.symm⟩
  obtain ⟨b20, s₂₀, k20, z20⟩ := AM.bind_ok z19
  obtain ⟨p20, hb20⟩ := fieldDomsResolve_runR_sum' o12'.1 xfvsP hR15
    (denoteEList_ext_sum' x12_15 _ _ hxfvs) k20
  obtain ⟨hg2, z21⟩ := AM.dunless_ok hnever z20
  rw [hb20] at hg2
  have hg2 := all_of_imp_sum' (g := fun x => x.fvarTypeD.constsResolve env₀)
    (fun _ => constsResolve_of_resolves) hg2
  obtain ⟨b22, s₂₂, k22, z22⟩ := AM.bind_ok z21
  obtain ⟨p22, hb22⟩ := idxArgsResolve_runR_sum' (xargs.drop nP) (xrestP.getAppArgs.drop nP)
    (hR15.mono p20) (denoteEList_drop_sum' (denoteEList_ext_sum' p20.ext _ _ hxargs) nP) k22
  obtain ⟨hg3, z23⟩ := AM.dunless_ok hnever z22
  rw [hb22] at hg3
  have hg3 := all_of_imp_sum' (g := fun e => e.constsResolve env₀) (fun _ => constsResolve_of_resolves) hg3
  have c22 := c15.trans ((p20.trans p22).toCore c15.ok)
  have x15_22 : Store.Ext (IndCtx.store s₁₅) (IndCtx.store s₂₂) := p20.ext.trans p22.ext
  have hxpos : ∀ i, i < nF → ∀ a, xfvsP[i]? = some a → Expr.WScoped (nP + i) a.fvarTypeD := by
    intro i _ a ha
    have hwsc : Expr.WScoped nP crestP := by
      have := (ConLeche.openPisAtFvars_WScoped _ _ _ hcq hwsA).2
      simpa using this
    exact openers_typeD_WScoped hxq hwsc i a ha
  obtain ⟨c23, hF₄⟩ := checkStructFieldSortsI_spec fe henv isProp large
    resSort resSortP nP o12'.1 (xargs.drop nP) xfvsP (xrestP.getAppArgs.drop nP) nF hxpos
    _ _ r c22.ok
    ⟨denoteL_ext_sum' hrs (c15.ext.trans x15_22),
      denoteEList_ext_sum' (x12_15.trans x15_22) _ _ hxfvs,
      denoteEList_drop_sum' (denoteEList_ext_sum' x15_22 _ _ hxargs) nP⟩ z23
  refine ⟨c22.trans c23, ?_, hres₁⟩
  have g₁ := hF₁
  have g₃ := hF₃
  have g₄ := hF₄
  simp only [ConLeche.checkSumCtor, bind, Except.bind, g₁, hsp, ConLeche.unwrapOr, pure,
    Except.pure, hr5, ite_true, hcq, htq]
  rw [g₃]
  simp only [hxq]
  rw [ite_eq_left hg1, ite_eq_left hg2, ite_eq_left hg3, g₄]

end ConLecheX86.Link.Ind

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option experimental.vcgen true
set_option maxHeartbeats 1000000

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind Std.WP

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}
open scoped Lean.Order
variable {env : Env} {fe : EnvV}

/-- `internLsNode_run_ir'` at the alias: a new proof, the `PStep` form
`internLsNodeMk_run'` read as `GS_ir'` (`GS_ir'.ofP`). -/
private theorem internLsNodeMk_run_ir' {s s' : σ} {hs : List Handle} {us : List Level} {h : Handle}
    (hok : StateOK s) (hd : (IndCtx.store s).decodeLList hs = some us)
    (hrun : (Ind.internLsNodeMk hs : AM σ Handle) s = .ok (h, s')) :
    GS_ir' s s' ∧ Store.decodeLs (IndCtx.store s') h = some us := by
  obtain ⟨p, hr⟩ := internLsNodeMk_run' hok (by rw [denoteLList_eq_decodeLList']; exact hd) hrun
  exact ⟨GS_ir'.ofP p, hr⟩

/-- `paramLevels_run_ir'` (private there) at the maker form: a new proof, `paramLevelsMk_spec` read as `GS_ir'`. -/
private theorem paramLevelsMk_run_ir' {lps : List Handle} {lpsP : List ConLeche.Name} {s s' : σ}
    {r : Handle} (hok : StateOK s) (hl : denoteNList (IndCtx.store s) lps = some lpsP)
    (hrun : (Ind.paramLevelsMk lps : AM σ Handle) s = .ok (r, s')) :
    GS_ir' s s' ∧ (IndCtx.store s').decodeLs r = some (lpsP.map Level.param) := by
  obtain ⟨p, hr⟩ := paramLevelsMk_spec lps lpsP s s' r hok hl hrun
  exact ⟨GS_ir'.ofP p, hr⟩

private theorem ctorLevelsAtMk_run_ir' {s s' : σ} {rl : RecRuleH} {rlP : RecRule} {lps : List Handle}
    {lpsP : List ConLeche.Name} {r : Handle} (hok : StateOK s)
    (hf : Store.decFire (IndCtx.store s) rl.fire = some rlP.fire)
    (hlps : denoteNList (IndCtx.store s) lps = some lpsP)
    (hrun : Ind.ctorLevelsAtMk rl lps s = .ok (r, s')) :
    GS_ir' s s' ∧ Store.decodeLs (IndCtx.store s') r = some (rlP.ctorLevels lpsP) := by
  unfold Ind.ctorLevelsAtMk at hrun
  unfold RecRule.ctorLevels
  generalize rlP.fire = F at hf ⊢
  cases hfire : rl.fire with
  | plain =>
    rw [hfire] at hf hrun
    simp only [Store.decFire, Option.some.injEq] at hf
    subst hf
    exact paramLevelsMk_run_ir' hok hlps hrun
  | nested lv ps =>
    rw [hfire] at hf hrun
    cases h1 : (IndCtx.store s).decLs lv <;> cases h2 : (IndCtx.store s).decEs ps <;>
      simp [Store.decFire, h1, h2, bind, pure] at hf
    subst hf
    rw [Store.decLs] at h1
    exact internLsNodeMk_run_ir' hok (by rw [decodeLList_eq_mapM_ir']; exact h1) hrun
  | levels lv =>
    rw [hfire] at hf hrun
    cases h1 : (IndCtx.store s).decLs lv <;> simp [Store.decFire, h1, bind, pure] at hf
    subst hf
    rw [Store.decLs] at h1
    exact internLsNodeMk_run_ir' hok (by rw [decodeLList_eq_mapM_ir']; exact h1) hrun

theorem ctorLevelsAtMk_run {s s' : σ} {rl : RecRuleH} {rlP : RecRule} {lps : List Handle}
    {lpsP : List ConLeche.Name} {r : Handle} (hok : CheckOK Pf env fe s)
    (hf : Store.decFire (IndCtx.store s) rl.fire = some rlP.fire)
    (hlps : denoteNList (IndCtx.store s) lps = some lpsP)
    (hrun : Ind.ctorLevelsAtMk rl lps s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ Store.decodeLs (IndCtx.store s') r = some (rlP.ctorLevels lpsP) := by
  obtain ⟨g, h⟩ := ctorLevelsAtMk_run_ir' hok.state hf hlps hrun
  exact ⟨g.toCore hok, h⟩

end ConLecheX86.Link.Ind

namespace ConLecheX86.Link.Ind.Facts

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ]

theorem internLsNodeMk_run {s s' : σ} {v : List Handle} {vP : List Level}
    {h : Handle} (hok : StateOK s) (hv : v.mapM (IndCtx.store s).decodeL = some vP)
    (hrun : (internLsNodeMk v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeLs h = some vP :=
  Link.Ind.internLsNodeMk_run' hok
    (by rw [Link.Ind.denoteLList_eq_decodeLList']; exact (decodeLList_eq_mapM_ir' _ v).trans hv) hrun

theorem paramLevelsMk_run {ps : List Handle} {psv : List Name} {us : Handle}
    {s s' : σ} (hok : StateOK s) (hd : ps.mapM (IndCtx.store s).decodeN = some psv)
    (hrun : paramLevelsMk ps s = .ok (us, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeLs us = some (psv.map Level.param) :=
  Link.Ind.paramLevelsMk_spec ps psv s s' us hok (by show denoteNList (IndCtx.store s) ps = some psv; rw [denoteNList_eq_mapM]; exact hd) hrun

end ConLecheX86.Link.Ind.Facts
