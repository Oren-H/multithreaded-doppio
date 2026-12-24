-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.F2.Models.AliasInd
public import ConLecheX86.M4b.Proof.BlockInstall
public import ConLecheX86.M4b.Proof.Rerun
import all ConLecheX86.M4b.Proof.StructParts
import all ConLecheX86.M4b.Proof.BlockShape
import all ConLecheX86.M4b.Proof.BlockInstall

@[expose] public section

namespace ConLecheX86.Model.Ind

open ConLecheX86.Model

variable {σ : Type} [IndCtx σ]

open ConLeche

/-- `readBlockShape` with the parameters' level list through the alias. -/
def readBlockShapeMk (nPd : Nat) (block : List CInfoH) :
    AM σ (Except CheckError BlockShape) := do
  match blockSplit block with
  | none => pure (.error (.invalid
      "inductive block: its records are not the inductive types, then the constructors, then the recursors"))
  | some (cvTs, cs, rs) =>
    match cvTs, rs with
    | cvT0 :: _, (cvR0, _, _, _, _) :: _ =>
      let names := cvTs.map (·.name)
      let k := cvTs.length
      match ← blockMemberCounts nPd k cs.length names rs 0 cvTs with
      | .error e => pure (.error e)
      | .ok nIdxs =>
        let lps := cvT0.levelParams
        let nP := nPd
        if !(cvTs.all fun c => c.levelParams == lps) then
          pure (.error (.invalid
            "inductive type declares other universe parameters than the block's first type"))
        else if !(cs.all fun c => c.2.1 == nP) then
          pure (.error (.invalid "constructor declares another parameter count than the block"))
        else if !(cs.all fun c => c.1.levelParams == lps) then
          if k == 1 then
            pure (.error (.invalid "constructor declares other universe parameters than its type"))
          else
            pure (.error (.invalid
              "constructor declares other universe parameters than the block's inductive types"))
        else
          let s ← match ← stripPis (nP + nIdxs.headD 0) cvT0.type with
            | some q => do
              match ← view q.2 with
              | .sort s => pure s
              | _ => zeroLevel
            | none => zeroLevel
          let z ← zeroLevel
          let eq ← lvlEq? s z
          let isProp : Bool := match eq with
            | some true => true
            | some false => false
            | none => false
          let ctors : List (CValH × Nat) := cs.map fun c => (c.1, c.2.2)
          let lvls ← paramLevelsMk lps
          let groups ← blockGroups names lvls nP k ctors
          let members : List MemberShape := ((cvTs.zip nIdxs).zip groups).map
            fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩
          let recsL ← rs.mapM fun r => do
            let tgt ← recTargetOf names r.2.1 r.1.type
            pure (⟨r.1, r.2.2.1, r.2.1, tgt, r.2.2.2.2, r.2.2.2.1⟩ : RecShape)
          let large? : Option Handle := match cvR0.levelParams with
            | [] => none
            | elim :: relps => if relps == lps && !lps.contains elim then some elim else none
          match large? with
          | some elim => pure (.ok ⟨members, recsL, nP, elim, s, true, isProp, none⟩)
          | none => do
            let anon ← internNNode .anonymous
            pure (.ok ⟨members, recsL, nP, anon, s, false, isProp, none⟩)
    | [], _ => pure (.error (.invalid "inductive block declares no inductive type"))
    | _ :: _, [] => pure (.error (.invalid
        "inductive block carries no recursor records; the input must carry the recursors of every inductive block"))

/-- `BlockShape.nestCtx` with the level list through the alias. -/
def BlockShape.nestCtxMk (p : BlockShape) (fvsP : List Handle) : AM σ NestCtx := do
  let lps := p.lps
  let lvls ← paramLevelsMk lps
  pure { names := p.memberNames, lps := lps, nP := p.nP, nIdxs := p.nIdxs,
         params := fvsP, sort := p.resSort, formers := p.formers, lvls := lvls,
         bound := p.boundedProp }

/-- `blockNestCtx` over `nestCtxMk`. -/
def blockNestCtxMk (p : BlockShape) : AM σ (NestCtx × List Handle) := do
  match p.formers with
  | [] => fail (.internal "direct rec: no type former")
  | cvTa₀ :: _ => do
    let pq ← unwrapOr (← openPisAtFvarsF p.nP cvTa₀.type 0)
      (.internal "direct rec: type former telescope")
    let ctx ← p.nestCtxMk pq.1
    let holes ← unwrapOr (← nestHoles ctx)
      (.internal "direct rec: a member is not a stored former")
    pure (ctx, holes)

end ConLecheX86.Model.Ind

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}

/-- `intern_run'_sp` at the alias. -/
theorem intern_run'_spMkB {s s' : σ} {v : Node} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : Ind.internMk v s = .ok (h, s')) :
    (IndCtx.store s).internMk v = some (h, IndCtx.store s') ∧ PStep s s' := by
  unfold Ind.internMk at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := getStore_ok' h1
  rw [hst1, hs1] at h2
  revert h2
  cases hi : (IndCtx.store s).internMk v with
  | none => intro h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨h₀, st'⟩ := p
    intro h2
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
    have e2 := setStore_ok' h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    subst e2
    have hst : IndCtx.store (IndCtx.setStore s st') = st' := (hI (σ := σ)).store_set s st'
    obtain ⟨hwf', -, -, -⟩ := internMk_spec hok.wf hk hi
    exact ⟨by rw [hst], PStep.ofGrows' hok (Kept.internMk_grows hok.wf hk hi) hwf'⟩

/-- `internLsNode_run'` at the alias. -/
theorem internLsNodeMk_run'B {s s' : σ} {hs : List Handle} {h : Handle} {lus : List Level}
    (hok : StateOK s) (hd : denoteLList (IndCtx.store s) hs = some lus)
    (hrun : (Ind.internLsNodeMk hs : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeLs h = some lus := by
  rw [denoteLList_eq_decodeLList'] at hd
  have hk : (IndCtx.store s).KidsOK (.ls hs) := by
    have h0 := decodeLList_isSome (IndCtx.store s) hs
    rw [hd] at h0
    exact List.all_eq_true.mp h0.symm
  obtain ⟨hi, hp⟩ := intern_run'_spMkB (v := .ls hs) hok hk hrun
  exact ⟨hp, (internLsMk_spec hok.wf hd hi).2.2⟩

/-- `paramLevels_spec` at the alias. -/
theorem paramLevelsMk_specB (lps : List Handle) (lpsP : List ConLeche.Name) :
    PSpec σ (fun st => denoteNList st lps = some lpsP)
      (Ind.paramLevelsMk lps) (RLs (lpsP.map Level.param)) := by
  intro s₀ s' r hok hd hrun
  simp only [Ind.paramLevelsMk] at hrun
  obtain ⟨us, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hstep1, hus⟩ := paramLevels_go_run lps hok hd h1
  obtain ⟨hstep2, hr⟩ := internLsNodeMk_run'B hstep1.ok hus h2
  exact ⟨hstep1.trans hstep2, hr⟩

/-- `shapeTailM` with the level list through the alias. -/
def shapeTailMMk (nPd : Nat) (cvT0 cvR0 : CValH) (cvTs : List CValH)
    (cs : List (CValH × Nat × Nat)) (rs : List (CValH × Nat × Nat × Bool × List RecRuleH))
    (nIdxs : List Nat) (y : Handle) : AM σ (Except Ind.CheckError Ind.BlockShape) := do
  let z ← zeroLevel
  let eq ← lvlEq? y z
  let lvls ← paramLevelsMk cvT0.levelParams
  let groups ← Ind.blockGroups (cvTs.map (·.name)) lvls nPd cvTs.length
    (cs.map fun c => (c.1, c.2.2))
  let recsL ← rs.mapM fun r => do
    let tgt ← Ind.recTargetOf (cvTs.map (·.name)) r.2.1 r.1.type
    pure (⟨r.1, r.2.2.1, r.2.1, tgt, r.2.2.2.2, r.2.2.2.1⟩ : Ind.RecShape)
  match (match cvR0.levelParams with
      | [] => none
      | elim :: relps =>
        if (relps == cvT0.levelParams && !cvT0.levelParams.contains elim) = true then some elim
        else none) with
  | some elim =>
    pure (.ok { members := ((cvTs.zip nIdxs).zip groups).map
                   (fun a => { cvT := a.1.1, declared := a.1.1, nIdx := a.1.2, ctors := a.2 }),
                 recs := recsL, nP := nPd, elim := elim, resSort := y, large := true,
                 isProp := match eq with
                   | some true => true
                   | some false => false
                   | none => false })
  | none => do
    let anon ← internNNode NodeN.anonymous
    pure (.ok { members := ((cvTs.zip nIdxs).zip groups).map
                   (fun a => { cvT := a.1.1, declared := a.1.1, nIdx := a.1.2, ctors := a.2 }),
                 recs := recsL, nP := nPd, elim := anon, resSort := y, large := false,
                 isProp := match eq with
                   | some true => true
                   | some false => false
                   | none => false })

/-- `isProp_match_eq` at this module's matcher (the matcher of `shapeTailMMk`'s `match`). -/
theorem isProp_match_eqMk (b : Bool) :
    (match some b with
      | some true => true
      | some false => false
      | none => false) = b := by
  cases b <;> rfl

/-- `shapeTail_run` at `shapeTailMMk`. -/
theorem shapeTailMk_run {env : Env} {fe : EnvV} (nPd : Nat)
    (cvT0 cvR0 : CValH) (cvT0P cvR0P : ConstantVal) (cvTs : List CValH)
    (cvTsP : List ConstantVal) (cs : List (CValH × Nat × Nat))
    (csP : List (ConstantVal × Nat × Nat)) (rs : List (CValH × Nat × Nat × Bool × List RecRuleH))
    (rsP : List (ConstantVal × Nat × Nat × Bool × List RecRule)) (nIdxs : List Nat) (y : Handle)
    {s₀ s s' : σ} {r : Except Ind.CheckError Ind.BlockShape}
    (hc : CheckOK Pf env fe s₀) (q : PStep s₀ s)
    (hT0 : Store.decCV (IndCtx.store s) cvT0 = some cvT0P)
    (hR0 : Store.decCV (IndCtx.store s) cvR0 = some cvR0P)
    (hTs : cvTs.mapM (Store.decCV (IndCtx.store s)) = some cvTsP)
    (hcs : denoteCtors3 (IndCtx.store s) cs = some csP) (hrs : rs.mapM (dRecT (IndCtx.store s)) = some rsP)
    (hy : Store.decodeL (IndCtx.store s) y = some (resSortOfP cvT0P.type (nPd + nIdxs.headD 0)))
    (hrun : shapeTailMMk nPd cvT0 cvR0 cvTs cs rs nIdxs y s = .ok (r, s')) :
    PStep s₀ s' ∧ ROp (fun q st p => dShape st p = some q)
      (shapeTailP nPd cvT0P cvR0P cvTsP csP rsP nIdxs) (IndCtx.store s') r.toOption := by
  simp only [shapeTailMMk] at hrun
  obtain ⟨z, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨e, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨pz, hzl⟩ := zeroLevel_run_bs' q.ok k1
  obtain ⟨pe, he⟩ := lvlEq?_run_bs' ((q.trans pz).kok _ _ _ hc.kok) (decodeL_ext pz.ext hy) hzl k2
  have q2 : PStep s s2 := pz.trans pe
  obtain ⟨lvls, s3, k3, z3⟩ := AM.bind_ok z2
  have hlps := denoteCV_lps_bs' hT0
  obtain ⟨p3, hl⟩ := paramLevelsMk_specB _ _ s2 s3 lvls q2.ok
    (denoteNListE_ext_bs' q2.ext _ _ hlps) k3
  have x3 := q2.ext.trans p3.ext
  obtain ⟨groups, s4, k4, z4⟩ := AM.bind_ok z3
  have hlenT : cvTs.length = cvTsP.length := (ConLeche.option_mapM_length hTs).symm
  rw [hlenT] at k4
  have g1 := denoteNListE_ext_bs' x3 _ _ (cvNames_go hTs)
  have g3 := dCtors_ext x3 _ _ (denoteCtors3_dCtors cs csP hcs)
  have G := blockGroups_spec (σ := σ) (cvTs.map (·.name)) (cvTsP.map (·.name)) lvls
    cvT0P.levelParams nPd cvTsP.length (cs.map fun c => (c.1, c.2.2))
    (csP.map fun c => (c.1, c.2.2))
  have G2 := G s3 s4 groups p3.ok ⟨g1, hl, g3⟩
  have k4' : Ind.blockGroups (cvTs.map (·.name)) lvls nPd cvTsP.length
      (cs.map fun c => (c.1, c.2.2)) s3 = .ok (groups, s4) := k4
  have R := G2 k4'
  have p4 := R.1
  have hg : groups.mapM (dCtors (IndCtx.store s4)) = some (ConLeche.blockGroups (cvTsP.map (·.name))
      cvT0P.levelParams nPd cvTsP.length (csP.map fun c => (c.1, c.2.2))) := R.2
  have x4 := x3.trans p4.ext
  obtain ⟨recsL, s5, k5, z5⟩ := AM.bind_ok z4
  obtain ⟨p5, hR⟩ := recsL_run (cvTs.map (·.name)) (cvTsP.map (·.name)) rs rsP s4 s5 recsL
    p4.ok (denoteNListE_ext_bs' x4 _ _ (cvNames_go hTs))
    (mapM_option_ext (fun a b h => dRecT_ext x4 a b h) _ _ hrs) k5
  have x5 := x4.trans p5.ext
  have q5 : PStep s s5 := ((q2.trans p3).trans p4).trans p5
  have hmem := members_denote cvTs cvTsP nIdxs groups _
    (mapM_option_ext (fun a b h => decCV_ext (x4.trans p5.ext) h) _ _ hTs)
    (mapM_option_ext (fun a b h => dCtors_ext p5.ext a b h) _ _ hg)
  have hy5 : Store.decodeL (IndCtx.store s5) y = some (resSortOfP cvT0P.type (nPd + nIdxs.headD 0)) :=
    decodeL_ext x5 hy
  have hRlps := denoteCV_lps_bs' hR0
  simp only [shapeTailP]
  cases hlp : cvR0.levelParams with
  | nil =>
    have hlpP : cvR0P.levelParams = [] := by
      rw [hlp] at hRlps; simp [denoteNList] at hRlps; exact hRlps
    rw [hlp] at z5
    simp only [hlpP, largeOfP]
    obtain ⟨anon, sA, kA, zA⟩ := AM.bind_ok z5
    obtain ⟨pA, hanon⟩ := internNAnon_run_bs' p5.ok kA
    obtain ⟨rfl, rfl⟩ := AM.pure_ok zA
    refine ⟨q.trans (q5.trans pA), _, rfl, ?_⟩
    simp only [dShape, mapM_option_ext (fun a b h => dMember_ext pA.ext a b h) _ _ hmem,
      mapM_option_ext (fun a b h => dRec_ext pA.ext a b h) _ _ hR, hanon,
      decodeL_ext pA.ext hy5, he, isProp_match_eqMk, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
  | cons elim relps =>
    rw [hlp] at hRlps
    simp only [denoteNList] at hRlps
    cases helim : Store.decodeN (IndCtx.store s) elim with
    | none => rw [helim] at hRlps; simp at hRlps
    | some elimP =>
    cases hrel : denoteNList (IndCtx.store s) relps with
    | none => rw [helim, hrel] at hRlps; simp at hRlps
    | some relpsP =>
    rw [helim, hrel] at hRlps
    have hlpP : cvR0P.levelParams = elimP :: relpsP := (Option.some.inj hRlps).symm
    have xs5 : Store.Ext (IndCtx.store s) (IndCtx.store s5) := q5.ext
    have g8 : (relps == cvT0.levelParams) = (relpsP == cvT0P.levelParams) :=
      beq_nhandleList_eq_bs' p5.ok.wf (denoteNListE_ext_bs' xs5 _ _ hrel)
        (denoteNListE_ext_bs' xs5 _ _ hlps)
    have g9 : cvT0.levelParams.contains elim = cvT0P.levelParams.contains elimP :=
      denoteNList_contains_bs' p5.ok.wf _ _ (denoteNListE_ext_bs' xs5 _ _ hlps) _ _
        (decodeN_ext xs5 helim)
    rw [hlp] at z5
    dsimp only at z5
    simp only [hlpP, largeOfP]
    rw [g8, g9] at z5
    by_cases hc2 : (relpsP == cvT0P.levelParams && !cvT0P.levelParams.contains elimP) = true
    · rw [ite_eq_left hc2] at z5 ⊢
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z5
      refine ⟨q.trans q5, _, rfl, ?_⟩
      simp only [dShape, hmem, hR, decodeN_ext xs5 helim, hy5, he, isProp_match_eqMk,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    · rw [ite_eq_right hc2] at z5 ⊢
      obtain ⟨anon, sA, kA, zA⟩ := AM.bind_ok z5
      obtain ⟨pA, hanon⟩ := internNAnon_run_bs' p5.ok kA
      obtain ⟨rfl, rfl⟩ := AM.pure_ok zA
      refine ⟨q.trans (q5.trans pA), _, rfl, ?_⟩
      simp only [dShape, mapM_option_ext (fun a b h => dMember_ext pA.ext a b h) _ _ hmem,
        mapM_option_ext (fun a b h => dRec_ext pA.ext a b h) _ _ hR, hanon,
        decodeL_ext pA.ext hy5, he, isProp_match_eqMk, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]

/-- `readBlockShape_run` at `readBlockShapeMk`. -/
theorem readBlockShapeMk_run {env : Env} {fe : EnvV} (nPd : Nat)
    (block : List CInfoH) (blockP : List ConstantInfo) (s₀ s' : σ)
    (r : Except Ind.CheckError Ind.BlockShape) (hc : CheckOK Pf env fe s₀)
    (hb : denoteCIList (IndCtx.store s₀) block = some blockP)
    (hrun : Ind.readBlockShapeMk nPd block s₀ = .ok (r, s')) :
    PStep s₀ s' ∧
      ROp (fun q st p => dShape st p = some q) (ConLeche.readBlockShape nPd blockP).toOption
        (IndCtx.store s') r.toOption := by
  have hok := hc.state
  rw [readBlockShape_eq]
  have hsp := blockSplit_spec (IndCtx.store s₀) block blockP hb
  unfold Ind.readBlockShapeMk at hrun
  cases hA : Ind.blockSplit block with
  | none =>
    rw [hA] at hrun hsp
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨PStep.refl hok, ?_⟩
    simp only [ROp] at hsp ⊢
    rw [hsp]; rfl
  | some a =>
    rw [hA] at hrun hsp
    obtain ⟨q, hq, hrel⟩ := hsp
    rw [hq, Option.bind_some]
    obtain ⟨cvTs, cs, rs⟩ := a
    obtain ⟨cvTsP, csP, rsP⟩ := q
    obtain ⟨hTs, hcs, hrs⟩ := hrel
    dsimp only at hTs hcs hrs hrun ⊢
    rcases cvTs with _ | ⟨cvT0, cvTs'⟩
    · simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hTs
      subst hTs
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨PStep.refl hok, rfl⟩
    rcases rs with _ | ⟨⟨cvR0, mI0, rP0, rules0⟩, rs'⟩
    · simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hrs
      subst hrs
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      refine ⟨PStep.refl hok, ?_⟩
      show _ = none
      rcases cvTsP <;> rfl
    obtain ⟨cvT0P, cvTsP', rfl, hT0, -⟩ := mapM_option_cons_inv hTs
    obtain ⟨r0P, rsP', rfl, hr0, -⟩ := mapM_option_cons_inv hrs
    obtain ⟨hR0, -, -, -⟩ := dRecT_inv hr0
    obtain ⟨cvR0P, mI0P, rP0P, rules0P⟩ := r0P
    dsimp only at hR0 hrun
    simp only [shapeOfSplitP]
    generalize hTsL : cvT0 :: cvTs' = cvTs at hTs hrun
    generalize hrsL : (cvR0, mI0, rP0, rules0) :: rs' = rs at hrs hrun
    generalize hTsP : cvT0P :: cvTsP' = cvTsP at hTs ⊢
    generalize hrsP : (cvR0P, mI0P, rP0P, rules0P) :: rsP' = rsP at hrs ⊢
    have hlenT : cvTs.length = cvTsP.length := (ConLeche.option_mapM_length hTs).symm
    have hlenC : cs.length = csP.length := denoteCtors3_length_bs' hcs
    obtain ⟨cnt, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hcnt⟩ := blockMemberCounts_spec nPd cvTs.length cs.length
      (cvTs.map (·.name)) (cvTsP.map (·.name)) rs rsP 0 cvTs cvTsP s₀ s1 cnt hok
      ⟨cvNames_go hTs, hrs, hTs⟩ k1
    rw [hlenT, hlenC] at hcnt
    cases cnt with
    | error e =>
      dsimp only at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      refine ⟨p1, ?_⟩
      show _ = none
      rw [← hcnt]; rfl
    | ok nIdxs =>
    rw [← hcnt]
    dsimp only [Except.toOption] at z1 ⊢
    have x1 := p1.ext
    have hwf := p1.ok.wf
    have hlps := denoteNListE_ext_bs' x1 _ _ (denoteCV_lps_bs' hT0)
    have E1 : (cvTs.all fun c => c.levelParams == cvT0.levelParams)
        = (cvTsP.all fun c => c.levelParams == cvT0P.levelParams) :=
      all_mapM_eq (fun x y h => beq_nhandleList_eq_bs' hwf (denoteCV_lps_bs' h) hlps)
        cvTs cvTsP (mapM_option_ext (fun a b h => decCV_ext x1 h) _ _ hTs)
    have E2 : (cs.all fun c => c.2.1 == nPd) = (csP.all fun c => c.2.1 == nPd) :=
      all_ctors3_eq (fun cv a b cvP h => rfl) cs csP (denoteCtors3_ext x1 _ _ hcs)
    have E3 : (cs.all fun c => c.1.levelParams == cvT0.levelParams)
        = (csP.all fun c => c.1.levelParams == cvT0P.levelParams) :=
      all_ctors3_eq (fun cv a b cvP h => by
        simp only
        rw [beq_nhandleList_eq_bs' hwf (denoteCV_lps_bs' h) hlps])
        cs csP (denoteCtors3_ext x1 _ _ hcs)
    rw [E1, E2, E3] at z1
    by_cases h1 : (cvTsP.all fun c => c.levelParams == cvT0P.levelParams) = true
    case neg =>
      rw [ite_eq_left (by simpa using h1)] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      refine ⟨p1, ?_⟩
      show _ = none
      simp [h1]
    rw [ite_eq_right (by simpa using h1)] at z1
    by_cases h2 : (csP.all fun c => c.2.1 == nPd) = true
    case neg =>
      rw [ite_eq_left (by simpa using h2)] at z1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
      refine ⟨p1, ?_⟩
      show _ = none
      simp [h2]
    rw [ite_eq_right (by simpa using h2)] at z1
    by_cases h3 : (csP.all fun c => c.1.levelParams == cvT0P.levelParams) = true
    case neg =>
      rw [ite_eq_left (by simpa using h3)] at z1
      split at z1 <;>
        (obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
         refine ⟨p1, ?_⟩
         show _ = none
         simp [h3])
    rw [ite_eq_right (by simpa using h3)] at z1
    simp only [show ((cvTsP.all fun c => c.levelParams == cvT0P.levelParams) &&
        (csP.all fun c => c.2.1 == nPd) &&
        (csP.all fun c => c.1.levelParams == cvT0P.levelParams)) = true by simp [h1, h2, h3],
      ↓reduceIte]
    obtain ⟨o, s3, k3, z3⟩ := AM.bind_ok z1
    obtain ⟨hs3, hbp⟩ := stripPis_run_bs' _ p1.ok (decodeE_ext x1 (denoteCV_type_bs' hT0)) k3
    subst s3
    have hY : ∃ y s4, PStep s1 s4 ∧
        Store.decodeL (IndCtx.store s4) y = some (resSortOfP cvT0P.type (nPd + nIdxs.headD 0)) ∧
        shapeTailMMk nPd cvT0 cvR0 cvTs cs rs nIdxs y s4 = .ok (r, s') := by
      cases o with
      | none =>
        simp only [ROp] at hbp
        obtain ⟨y, s4, k4, z4⟩ := AM.bind_ok z3
        obtain ⟨pz, hz⟩ := zeroLevel_run_bs' p1.ok k4
        exact ⟨y, s4, pz, by simp only [resSortOfP, hbp]; exact hz, z4⟩
      | some qq =>
        obtain ⟨bs, e⟩ := qq
        obtain ⟨⟨xs, x⟩, hsp, -, hx⟩ := hbp
        dsimp only at z3 hx
        obtain ⟨v, s5, k5, z5⟩ := AM.bind_ok z3
        obtain ⟨hs5, hview⟩ := view_run_bs' k5
        subst s5
        cases v
        case sort u =>
          refine ⟨u, s1, PStep.refl p1.ok, ?_, z5⟩
          have hd := decodeE_of_view p1.ok.wf hview
          rw [hx] at hd
          cases hl : (IndCtx.store s1).decodeL u with
          | none => simp [hl] at hd
          | some l =>
            simp only [hl, Option.map_some, Option.some.injEq] at hd
            subst hd
            simp only [resSortOfP, hsp]
        all_goals
          (obtain ⟨y, s4, k4, z4⟩ := AM.bind_ok z5
           obtain ⟨pz, hz⟩ := zeroLevel_run_bs' p1.ok k4
           refine ⟨y, s4, pz, ?_, z4⟩
           simp only [resSortOfP, hsp]
           cases x
           case sort l =>
             exfalso
             obtain ⟨uh, hv', -⟩ := decodeE_sort_inv hx
             rw [hview] at hv'
             simp at hv'
           all_goals exact hz)
    obtain ⟨y, s4, p4, hy, z4⟩ := hY
    have x4 := x1.trans p4.ext
    exact shapeTailMk_run nPd cvT0 cvR0 cvT0P cvR0P cvTs cvTsP cs csP rs rsP nIdxs y hc (p1.trans p4)
      (decCV_ext x4 hT0) (decCV_ext x4 hR0)
      (mapM_option_ext (fun a b h => decCV_ext x4 h) _ _ hTs)
      (denoteCtors3_ext x4 _ _ hcs) (mapM_option_ext (fun a b h => dRecT_ext x4 a b h) _ _ hrs)
      hy z4

open BI

/-- `BlockShape.nestCtx_spec` at `nestCtxMk`. -/
theorem BlockShape.nestCtxMk_spec (p : Ind.BlockShape) (pP : ConLeche.BlockShape)
    (fvs : List Handle) (fvsP : List Expr) (find? : ConLeche.Name → Option ConstantInfo) :
    PSpec σ (fun st => dShape st p = some pP ∧ denoteEList st fvs = some fvsP)
      (Ind.BlockShape.nestCtxMk p fvs)
      (fun st r => dCtx st find? r = some (pP.nestCtx fvsP find?)) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hp, hfvs⟩ := hpre
  have hnames := BlockShape.memberNames_spec hp
  have hlps := BlockShape.lps_spec hp
  have hnI := BlockShape.nIdxs_spec hp
  have hform : p.formers.mapM (Store.decCV (IndCtx.store s₀)) = some pP.formers := by
    obtain ⟨hms, -⟩ := dShape_inv hp
    simp only [Ind.BlockShape.formers, ConLeche.BlockShape.formers]
    clear hrun hnI
    generalize pP.members = ys at hms ⊢
    generalize p.members = xs at hms
    induction xs generalizing ys with
    | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hms
      subst hms; rfl
    | cons x xs ih =>
      obtain ⟨y, ys', rfl, hy, hys⟩ := mapM_option_cons_inv hms
      exact mapM_option_cons (dMember_inv hy).1 (ih ys' hys)
  have hbd := BlockShape.boundedProp_spec hp
  obtain ⟨ms, rs, nP, el, sP, lg, ip, fl⟩ := pP
  obtain ⟨-, -, rfl, -, hsP, rfl, rfl⟩ := dShape_inv hp
  dsimp only at hsP
  simp only [Ind.BlockShape.nestCtxMk] at hrun
  obtain ⟨lv, s₁, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, hlv⟩ := paramLevelsMk_specB p.lps _ s₀ s₁ lv hok hlps k1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
  refine ⟨p1, ?_⟩
  have x := p1.ext
  simp only [dCtx, denoteNListE_ext_bi' x _ _ hnames, denoteNListE_ext_bi' x _ _ hlps,
    denoteEList_ext_bi' x _ _ hfvs, denoteL_ext_bi' hsP x, hlv, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, ite_true, ConLeche.BlockShape.nestCtx, hnI,
    dExt_denoteCV.list x _ _ hform, hbd]
  rfl

/-- `blockNestCtx_spec` at `blockNestCtxMk`. -/
theorem blockNestCtxMk_spec {env : Env} (fe : EnvV) (henv : EnvWF env)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape)
    (hT : ∀ cv ∈ pP.formers, Expr.WScoped 0 cv.type) :
    CSpecF σ Pf env fe
      (fun st => dShape st p = some pP)
      (Ind.blockNestCtxMk p)
      (fun st r v => dCtx st env.find? r.1 = some v.1 ∧ denoteEList st r.2 = some v.2 ∧
        NestCtxOk v.1 ∧ (∀ x ∈ v.2, Expr.WScoped (v.1.hiAt 0) x ∧ ∃ i ty, x = .fvar i ty) ∧
        (∀ x ∈ v.1.params, Expr.WScoped (v.1.hiAt 0) x) ∧ v.1.params.length = v.1.nP ∧
        ConLeche.nestHoles v.1 = some v.2 ∧ v.1.nP = pP.nP ∧ v.1.hiAt 0 ≤ 2 ^ 29)
      (ConLeche.blockNestCtx (m := CheckM) pP env.find?) := by
  intro s₀ s' r hok hp hrun
  have hcvs : p.formers.mapM (Store.decCV (IndCtx.store s₀)) = some pP.formers := by
    obtain ⟨hms, -⟩ := dShape_inv hp
    simp only [Ind.BlockShape.formers, ConLeche.BlockShape.formers]
    clear hrun
    generalize pP.members = ys at hms ⊢
    generalize p.members = xs at hms
    induction xs generalizing ys with
    | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hms
      subst hms; rfl
    | cons x xs ih =>
      obtain ⟨y, ys', rfl, hy, hys⟩ := mapM_option_cons_inv hms
      exact mapM_option_cons (dMember_inv hy).1 (ih ys' hys)
  simp only [Ind.blockNestCtxMk] at hrun
  generalize hfm : p.formers = cvs at hrun hcvs
  generalize hfP : pP.formers = cvsP at hcvs hT
  cases cvs with
  | nil => exact absurd hrun (fun h => AM.fail_ok h)
  | cons cv0 rest =>
  obtain ⟨cv0P, restP, rfl, hcv0, -⟩ := mapM_option_cons_inv hcvs
  have hnP : p.nP = pP.nP := (dShape_inv hp).2.2.1
  dsimp only at hrun
  obtain ⟨o, s₁, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, ho⟩ := openPisAtFvarsF_run_bi' hok.state (denoteCV_type_bi' hcv0) k1
  obtain ⟨pq, s₂, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨rfl, hs2⟩ := unwrapOr_ok k2
  subst s₂
  obtain ⟨fvs, b⟩ := pq
  obtain ⟨xs, x, hpq, hxs, -⟩ := denoteOpen_some_inv_bi' ho
  rw [hnP] at hpq
  obtain ⟨ctx, s₃, k3, z3⟩ := AM.bind_ok z2
  obtain ⟨p3, hctx⟩ := BlockShape.nestCtxMk_spec p pP fvs xs env.find? s₁ s₃ ctx p1.ok
    ⟨dShape_ext p1.ext _ _ hp, hxs⟩ k3
  have p13 := p1.trans p3
  obtain ⟨oh, s₄, k4, z4⟩ := AM.bind_ok z3
  obtain ⟨p4, hoh, hlow⟩ := nestHoles_spec (env := env) ctx _ s₃ s₄ oh p13.ok hctx k4
  obtain ⟨holes, s₅, k5, z5⟩ := AM.bind_ok z4
  obtain ⟨rfl, hs5⟩ := unwrapOr_ok k5
  subst s₅
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z5
  obtain ⟨holesP, hnh, hholes⟩ := hoh
  have hw0 : Expr.WScoped 0 cv0P.type := hT _ List.mem_cons_self
  have hne : (pP.nestCtx xs env.find?).names ≠ [] := by
    intro h0
    have h1 : pP.members = [] := by simpa [ConLeche.BlockShape.nestCtx, ConLeche.BlockShape.memberNames] using h0
    simp [ConLeche.BlockShape.formers, h1] at hfP
  have hctxOk : NestCtxOk (pP.nestCtx xs env.find?) :=
    ⟨fun n ci hf => (henv.consts ci (Env.find?_mem hf)).1, fun cv hcv => by
      have : cv ∈ pP.formers := by
        simpa [ConLeche.BlockShape.nestCtx, ConLeche.BlockShape.formers] using hcv
      rw [hfP] at this
      exact ConLeche.Cached.ws0_hasFvar (hT cv this)⟩
  have hparN : ∀ y ∈ xs, Expr.WScoped pP.nP y := by
    intro y hy
    have := (ConLeche.openPisAtFvars_WScoped pP.nP cv0P.type 0 hpq hw0).1 y hy
    rwa [Nat.zero_add] at this
  have hpar : ∀ y ∈ xs, Expr.WScoped ((pP.nestCtx xs env.find?).hiAt 0) y := fun y hy =>
    Expr.WScoped.mono (by simp [ConLeche.NestCtx.hiAt, ConLeche.BlockShape.nestCtx])
      (hparN y hy)
  refine ⟨(p13.trans p4).toCore hok, (pP.nestCtx xs env.find?, holesP),
    ⟨dCtx_ext _ p4.ext _ _ hctx, by rw [denoteEList_eq_mapM]; exact hholes, hctxOk, ConLeche.nestHoles_ok hctxOk hparN hnh, hpar,
      ConLeche.Verify.openPisAtFvars_length _ hpq, hnh, rfl, hlow rfl hne⟩, ?_⟩
  unfold ConLeche.blockNestCtx
  simp only [hfP, List.head?_cons]
  refine FOk.bind FOk.unwrapOr ?_
  simp only [hpq]
  refine FOk.bind FOk.unwrapOr ?_
  simp only [hnh]
  exact FOk.bind FOk.unwrapOr (FOk.pure _)

end ConLecheX86.Link.Ind

namespace ConLecheX86.Link.Rerun

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind

section StoreOnly

variable {σ : Type} [IndCtx σ]

variable (L : StLaws σ)
include L

/-- `intern_SO` at the alias. -/
theorem internMk_SO (v : Node) : SO (Ind.internMk (σ := σ) v) := by
  unfold Ind.internMk
  refine SO.getStore L (fun st => ?_)
  split
  · exact SO.setStore L _ (SO.pure L _)
  · exact SO.fail L _

/-- `nestCtx_SO` at `nestCtxMk`. -/
theorem nestCtxMk_SO (p : Ind.BlockShape) (fvsP : List Handle) : SO (p.nestCtxMk (σ := σ) fvsP) := by
  unfold Ind.BlockShape.nestCtxMk Ind.paramLevelsMk
  refine SO.bind L (SO.bind L (paramLevels_go_SO L _) (fun us => internMk_SO L _)) (fun _ => ?_)
  exact SO.pure L _

/-- `blockNestCtx_SO` at `blockNestCtxMk`. -/
theorem blockNestCtxMk_SO (p : Ind.BlockShape) : SO (Ind.blockNestCtxMk (σ := σ) p) := by
  unfold Ind.blockNestCtxMk
  split
  · exact SO.fail L _
  · refine SO.bind L (openPisAtFvarsF_SO L _ _ _) (fun o => ?_)
    refine SO.bind L (unwrapOr_SO L o _) (fun pq => ?_)
    refine SO.bind L (nestCtxMk_SO L p pq.1) (fun ctx => ?_)
    refine SO.bind L (by unfold Ind.nestHoles; exact nestHoles_go_SO L ctx _ _ _) (fun o2 => ?_)
    refine SO.bind L (unwrapOr_SO L o2 _) (fun holes => ?_)
    exact SO.pure L _

end StoreOnly

end ConLecheX86.Link.Rerun
