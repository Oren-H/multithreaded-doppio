-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.F2.Models.AliasInd
public import ConLecheX86.M4b.Proof.RecCheck
public import ConLecheX86.M4b.Proof.IotaRead
import all ConLecheX86.M4b.Proof.IotaRead

@[expose] public section

open ConLeche ConLecheX86.Model

namespace ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ]

/-- `blockRecNameSetOk` with the string maker through the alias. -/
def blockRecNameSetOkMk (members : List MemberShape) (recs : List RecShape) : AM σ Bool := do
  let want ← members.mapM fun ms => do internNNode (.str ms.cvT.name (← internSMk "rec"))
  let got := recs.map (·.cvR.name)
  pure (got.length == want.length &&
    want.all (fun n => got.contains n) && got.all (fun n => want.contains n))

open ConLeche in
/-- `annWitness` with the string maker through the alias. -/
def annWitnessMk (fe : EnvV) (D : Handle) : AM σ Bool := do
  if (← tagOf D) == ETag.const then
    match ← viewConst D with
    | none => failDanglingE
    | some (n, us) => do
      match ← viewLsLen us with
      | some 0 => do
        let m ← internNNode (.str n (← internSMk "missing"))
        match ← fe.find? m with
        | some c =>
          if c.toConstantVal.type == D then pure (c.toConstantVal.levelParams.length == 0)
          else pure false
        | none => pure false
      | some _ => pure false
      | none => failDanglingLs
  else pure false

/-- `targetMajorDefault` with the empty level list through the maker form. -/
def targetMajorDefaultMk : AM σ TargetMajor := do
  let anon ← internNNode .anonymous
  let ls ← pinEmptyLevelsMk
  pure { ind := anon, lvls := ls, ds := [], nPc := 0, nIdx := 0, ctors := [],
         member := none, nfs := [], pfvs := [] }

/-- `targetRecPins` with the string maker through the alias (both calls of `ib_target_pins`). -/
def targetRecPinsMk (p : BlockShape) (block : List CInfoH) : AM σ Unit := do
  unless blockRecLpsOk p do
    fail (.invalid "target rec: the recursor's level parameters are not the generated ones")
  unless ← blockRecNamesUnreserved p.recs do
    fail (.invalid "target rec: a recursor is named for a literal guard's slot or a certified \
      Nat operation")
  let own := p.recs.filter fun rc => rc.tgt < p.k
  unless ← blockRecNameSetOkMk p.members own do
    fail (.invalid "target rec: the block's recursor names are not the generated ones \
      (one T.rec per member)")
  let n₀ ← match p.members with
    | [] => internNNode .anonymous
    | ms :: _ => pure ms.cvT.name
  let aux := p.recs.filter fun rc => !(rc.tgt < p.k)
  let wantAux ← (List.range aux.length).mapM fun i => do
    internNNode (.str n₀ (← internSMk s!"rec_{i + 1}"))
  let gotAux := aux.map (·.cvR.name)
  unless gotAux.length == wantAux.length && wantAux.all (gotAux.contains ·) &&
      gotAux.all (wantAux.contains ·) do
    fail (.invalid "target rec: the block's auxiliary recursor names are not the generated \
      ones (T.rec_1 … T.rec_n)")
  unless nameNodup (p.recs.map (·.cvR.name)) do
    fail (.invalid "target rec: two recursors of the block share a name")
  match blockSplit block with
  | some (cvTs, cs, rs) =>
    unless cvTs.length == p.k && rs.length == p.recs.length &&
        p.allCtors.map (·.1.name) == cs.map (·.1.name) do
      fail (.invalid "target rec: the recursor record is not the generated recursor \
        (constructor grouping)")
  | none => fail (.invalid "target rec: the block does not split")

end ConLecheX86.Model.Ind

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}
open scoped Lean.Order

theorem internMk_run_rc'R {s s' : σ} {v : Node} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v)
    (hspec : ∀ {h' : Handle} {st' : Store}, (IndCtx.store s).internMk v = some (h', st') →
      st'.WF ∧ (IndCtx.store s).Ext st')
    (hrun : (Ind.internMk v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).internMk v = some (h, IndCtx.store s') := by
  unfold Ind.internMk at hrun
  obtain ⟨st, s₁, hg, hrun⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hs₁⟩ := getStore_run_rc' hg
  subst s₁
  cases hi : (IndCtx.store s).internMk v with
  | none => rw [hi] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨h', st'⟩ := p
    rw [hi] at hrun
    obtain ⟨u, s₂, hset, hp⟩ := AM.bind_ok hrun
    have hs₂ : s₂ = IndCtx.setStore s st' := AM.modify_ok hset
    subst hs₂
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hp
    have hst := (hI (σ := σ)).store_set s st'
    obtain ⟨hwf', hX⟩ := hspec hi
    refine ⟨⟨⟨by rw [hst]; exact hwf', by rw [hst]; exact hX.ctx.trans hok.ctx⟩, by rw [hst]; exact hX, fun P env V hK =>
      (hI (σ := σ)).grow hK (Kept.internMk_grows hok.wf hk hi) hwf'⟩, by rw [hst]⟩

/-- `internS_run_rc'` at the alias. -/
theorem internSMk_run_rc'R {s s' : σ} {x : String} {h : Handle} (hok : StateOK s)
    (hrun : (Ind.internSMk x : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeS (IndCtx.store s') h = some x := by
  obtain ⟨p, hi⟩ := internMk_run_rc'R (v := .s x) hok trivial
    (fun hi => ⟨(internSMk_spec hok.wf hi).1, (internSMk_spec hok.wf hi).2.1⟩) hrun
  exact ⟨p, (internSMk_spec hok.wf hi).2.2⟩

/-- `internStrN_run_rc'` at the alias. -/
theorem internStrNMk_run_rc'R {s s' : σ} {n h : Handle} {nm : Name} {x : String} (hok : StateOK s)
    (hn : Store.decodeN (IndCtx.store s) n = some nm)
    (hrun : (do Ind.internNNode (.str n (← Ind.internSMk x)) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeN (IndCtx.store s') h = some (nm.str x) := by
  obtain ⟨sh, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, hs⟩ := internSMk_run_rc'R hok h1
  obtain ⟨p2, hd⟩ := internNStr_run_rc' p1.ok (decodeN_ext p1.ext hn) hs h2
  exact ⟨p1.trans p2, hd⟩

/-- `pinEmptyLevels_run_rc'` at the maker form. -/
theorem pinEmptyLevelsMk_run_rc'R {s s' : σ} {h : Handle} (hok : StateOK s)
    (hrun : (Ind.pinEmptyLevelsMk : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeLs (IndCtx.store s') h = some [] := by
  have hk : (IndCtx.store s).KidsOK (.ls []) := fun _ hu => nomatch hu
  obtain ⟨p, hi⟩ := internMk_run_rc'R (v := .ls []) hok hk
    (fun hi => ⟨(internLsMk_spec hok.wf rfl hi).1, (internLsMk_spec hok.wf rfl hi).2.1⟩) hrun
  exact ⟨p, (internLsMk_spec hok.wf rfl hi).2.2⟩

/-- `recNames_run` at the alias (`internStrN_run_bs'` -> `internStrNMk_run_rc'R`, the same statement). -/
theorem recNamesMk_run : ∀ (ms : List Ind.MemberShape) (msP : List ConLeche.MemberShape)
    (s₀ s' : σ) (want : List Handle), StateOK s₀ →
    ms.mapM (dMember (IndCtx.store s₀)) = some msP →
    (ms.mapM (fun m => do internNNode (.str m.cvT.name (← internSMk "rec"))) : AM σ (List Handle))
      s₀ = .ok (want, s') →
    PStep s₀ s' ∧
      denoteNList (IndCtx.store s') want = some (msP.map fun m => m.cvT.name.str "rec") := by
  intro ms
  induction ms with
  | nil =>
    intro msP s₀ s' want hok hms hrun
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hms
    subst hms
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons m ms ih =>
    intro msP s₀ s' want hok hms hrun
    obtain ⟨mP, msP', rfl, hm, hxs⟩ := mapM_option_cons_inv hms
    obtain ⟨hcv, -, -⟩ := dMember_inv hm
    simp only [List.mapM_cons] at hrun
    obtain ⟨n, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, hn⟩ := internStrNMk_run_rc'R hok (denoteCV_name_bs' hcv) h1
    obtain ⟨ns, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨p2, hns⟩ := ih msP' s₁ s₂ ns p1.ok
      (mapM_option_ext (fun x y h => dMember_ext p1.ext x y h) _ _ hxs) h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    refine ⟨p1.trans p2, ?_⟩
    simp only [List.map_cons, denoteNList, decodeN_ext p2.ext hn, hns]

/-- `blockRecNameSetOk_spec` at the alias. -/
theorem blockRecNameSetOkMk_spec (members : List Ind.MemberShape) (recs : List Ind.RecShape)
    (pP : ConLeche.BlockShape) :
    PSpec σ (fun st => members.mapM (dMember st) = some pP.members ∧
        recs.mapM (dRec st) = some pP.recs)
      (Ind.blockRecNameSetOkMk members recs) (RV (ConLeche.blockRecNameSetOk pP)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hms, hrs⟩ := hp
  simp only [Ind.blockRecNameSetOkMk] at hrun
  obtain ⟨want, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, hw⟩ := recNamesMk_run members pP.members s₀ s₁ want hok hms h1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
  refine ⟨p1, ?_⟩
  have hg := recShapeNames_go (mapM_option_ext (fun x y h => dRec_ext p1.ext x y h) _ _ hrs)
  simp only [RV, ConLeche.blockRecNameSetOk]
  rw [denoteNList_length_bs' _ _ hg, denoteNList_length_bs' _ _ hw, all_contains_eq p1.ok.wf hg hw,
    all_contains_eq p1.ok.wf hw hg]

/-- `targetMajorDefault_spec` at the maker form. -/
theorem targetMajorDefaultMk_spec :
    PSpecP σ (fun _ => True) Ind.targetMajorDefaultMk
      (fun st r => dMajor st r = some (default : ConLeche.TargetMajor)) := by
  intro s₀ s' r hok _ hrun
  simp only [Ind.targetMajorDefaultMk] at hrun
  obtain ⟨a, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, ha⟩ := internNAnon_run_rc' hok k1
  obtain ⟨ls, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨p2, hls⟩ := pinEmptyLevelsMk_run_rc'R p1.ok k2
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
  refine ⟨p1.trans p2, ?_⟩
  simp only [dMajor, decodeN_ext p2.ext ha, hls]
  rfl

namespace RC

/-- `RC.recAuxNames_run` at the alias. -/
theorem recAuxNamesMk_run (n₀ : Handle) (n0P : ConLeche.Name) :
    ∀ (is : List Nat) (s₀ s' : σ) (r : List Handle), StateOK s₀ →
      Store.decodeN (IndCtx.store s₀) n₀ = some n0P →
      (is.mapM (fun i => do internNNode (.str n₀ (← internSMk s!"rec_{i + 1}"))) : AM σ (List Handle))
        s₀ = .ok (r, s') →
      PStep s₀ s' ∧ denoteNList (IndCtx.store s') r =
        some (is.map fun i => n0P.str (toString "rec_" ++ toString (i + 1))) := by
  intro is
  induction is with
  | nil =>
    intro s₀ s' r hok _ hrun
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons i is ih =>
    intro s₀ s' r hok hn hrun
    simp only [List.mapM_cons] at hrun
    obtain ⟨x, s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hx⟩ := internStrNMk_run_rc'R hok hn k1
    obtain ⟨xs, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hxs⟩ := ih s1 s2 xs p1.ok (denoteN_ext_rc' hn p1.ext) k2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
    refine ⟨p1.trans p2, ?_⟩
    show denoteNList _ (x :: xs) = _
    simp only [List.map_cons, denoteNList, denoteN_ext_rc' hx p2.ext, hxs]

end RC

/-- `targetRecPins_spec` at the alias. -/
theorem targetRecPinsMk_spec (p : Ind.BlockShape) (pP : ConLeche.BlockShape)
    (block : List CInfoH) (blockP : List ConstantInfo) :
    PSpecP σ (fun st => dShape st p = some pP ∧ denoteCIList st block = some blockP)
      (Ind.targetRecPinsMk p block)
      (fun _ _ => FOk (ConLeche.targetRecPins (m := CheckM) pP blockP) ()) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hsh, hblk⟩ := hpre
  obtain ⟨hmems, hrecs, -⟩ := dShape_inv_rc' hsh
  have hk : p.k = pP.k := BlockShape.k_spec hsh
  simp only [Ind.targetRecPinsMk] at hrun
  by_cases c1 : Ind.blockRecLpsOk p = true
  case neg => rw [ite_eq_right c1] at hrun; exact absurd hrun RC.failBindOk
  rw [ite_eq_left c1] at hrun
  have hL : ConLeche.blockRecLpsOk pP = true := by rw [← blockRecLpsOk_spec hok.wf hsh]; exact c1
  have z1 := hrun
  obtain ⟨u, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨p2, rfl⟩ := blockRecNamesUnreserved_spec pP p.recs _ _ u hok hrecs k2
  by_cases c2 : ConLeche.blockRecNamesUnreserved pP = true
  case neg => rw [ite_eq_right c2] at z2; exact absurd z2 RC.failBindOk
  rw [ite_eq_left c2] at z2
  have hU := c2
  have z3 := z2
  obtain ⟨u3, s4, k4, z4⟩ := AM.bind_ok z3
  have hown := RC.filter_recs (fun t => decide (t < pP.k))
    (mapM_option_ext_rc' (fun x y h => dRec_ext_rc' p2.ext x y h) _ _ hrecs)
  rw [← hk] at hown
  obtain ⟨p4, rfl⟩ := blockRecNameSetOkMk_spec p.members
    (p.recs.filter fun rc => decide (rc.tgt < p.k))
    { pP with recs := pP.recs.filter fun rc => decide (rc.tgt < pP.k) } _ _ u3 p2.ok
    ⟨mapM_option_ext_rc' (fun x y h => dMember_ext_rc' p2.ext x y h) _ _ hmems,
      by rw [hk] at hown ⊢; exact hown⟩ k4
  by_cases c3 : ConLeche.blockRecNameSetOk
      { pP with recs := pP.recs.filter fun rc => decide (rc.tgt < pP.k) } = true
  case neg => rw [ite_eq_right c3] at z4; exact absurd z4 RC.failBindOk
  rw [ite_eq_left c3] at z4
  have hS := c3
  have z5 := z4
  have p24 := p2.trans p4
  clear hown
  cases hm : p.members with
  | nil =>
    rw [hm] at z5
    have hmP : pP.members = [] := by
      rw [hm] at hmems
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hmems
      exact hmems.symm
    obtain ⟨y, s6, k6, z6⟩ := AM.bind_ok z5
    obtain ⟨p6, hy⟩ := internNAnon_run_rc' p24.ok k6
    have hn0 : Store.decodeN (IndCtx.store s6) y =
        some ((pP.memberNames.head?).getD ConLeche.Name.anonymous) := by
      rw [hy]; simp [ConLeche.BlockShape.memberNames, hmP]
    generalize hg0 : (pP.memberNames.head?).getD ConLeche.Name.anonymous = n0P at hn0
    have p06 := p24.trans p6
    obtain ⟨want, sB, kB, zB⟩ := AM.bind_ok z6
    obtain ⟨pB, hwant⟩ := RC.recAuxNamesMk_run y n0P
      (List.range (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs).length) _ sB want
      p06.ok hn0 kB
    have pAB := p06.trans pB
    have hrecsB := mapM_option_ext_rc' (fun x y h => dRec_ext_rc' pAB.ext x y h) _ _ hrecs
    have hgot := recShapeNames_go (RC.filter_recs (fun t => !decide (t < pP.k)) hrecsB)
    rw [← hk] at hgot
    have hlen1 := denoteNList_length_rc' _ _ hgot
    have hlen2 := denoteNList_length_rc' _ _ hwant
    have hlenF : (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs).length =
        (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs).length := by
      have := ConLeche.option_mapM_length (RC.filter_recs (fun t => !decide (t < pP.k)) hrecs)
      rw [← hk] at this ⊢; exact this.symm
    have hA : (((List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).length == want.length &&
          want.all (fun x => (List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).contains x)) &&
          (List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).all
            (fun x => want.contains x)) =
        (((List.map (fun x => x.cvR.name) (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs)).length ==
            (List.map (fun i => n0P.str (toString "rec_" ++ toString (i + 1)))
              (List.range (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs).length)).length &&
          (List.map (fun i => n0P.str (toString "rec_" ++ toString (i + 1)))
              (List.range (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs).length)).all
            (fun x => (List.map (fun x => x.cvR.name)
              (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs)).contains x)) &&
          (List.map (fun x => x.cvR.name) (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs)).all
            (fun x => (List.map (fun i => n0P.str (toString "rec_" ++ toString (i + 1)))
              (List.range (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs).length)).contains x)) := by
      rw [hlen1, hlen2, all_contains_eq pB.ok.wf hgot hwant, all_contains_eq pB.ok.wf hwant hgot,
        hlenF, hk]
    by_cases cA : (((List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).length == want.length &&
          want.all (fun x => (List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).contains x)) &&
          (List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).all
            (fun x => want.contains x)) = true
    case neg => rw [ite_eq_right cA] at zB; exact absurd zB RC.failBindOk
    rw [ite_eq_left cA] at zB
    rw [hA] at cA
    have zC := zB
    have hnames := recShapeNames_go hrecsB
    have hnd := nameNodup_spec_rc' pB.ok.wf _ _ hnames
    by_cases cN : nameNodup (List.map (fun x => x.cvR.name) p.recs) = true
    case neg => rw [ite_eq_right cN] at zC; exact absurd zC RC.failBindOk
    rw [ite_eq_left cN] at zC
    rw [hnd] at cN
    have zD := zC
    have hsp := blockSplit_spec (IndCtx.store sB) block blockP (denoteCIList_mono_rc' pAB.ext _ _ hblk)
    cases hbs : Ind.blockSplit block with
    | none => rw [hbs] at zD; exact absurd zD (fun hc => AM.fail_ok hc)
    | some q =>
    rw [hbs] at zD hsp
    obtain ⟨cvTs, cs, rs⟩ := q
    obtain ⟨⟨cvTsP, csP, rsP⟩, hq, hcv, hcs, hrs⟩ := hsp
    dsimp only at zD
    have hC : (cvTs.length == p.k && rs.length == p.recs.length &&
          List.map (fun x => x.fst.name) p.allCtors == List.map (fun x => x.fst.name) cs) =
        (cvTsP.length == pP.k && rsP.length == pP.recs.length &&
          List.map (fun x => x.fst.name) pP.allCtors == List.map (fun x => x.fst.name) csP) := by
      rw [ConLeche.option_mapM_length hcv, ConLeche.option_mapM_length hrs, hk, ConLeche.option_mapM_length hrecs,
        beq_nhandleList_eq_rc' pB.ok.wf
          (dCtors_names_rc' (dCtors_ext_rc' pAB.ext _ _ (BlockShape.allCtors_spec hsh)))
          (RC.ctors3_names hcs)]
    by_cases cC : (cvTs.length == p.k && rs.length == p.recs.length &&
          List.map (fun x => x.fst.name) p.allCtors == List.map (fun x => x.fst.name) cs) = true
    · rw [ite_eq_left cC] at zD
      obtain ⟨-, rfl⟩ := AM.pure_ok zD
      rw [hC] at cC
      refine ⟨pAB, ?_⟩
      simp only [ConLeche.targetRecPins, hg0]
      rw [ite_eq_left hL, ite_eq_left hU, ite_eq_left hS, ite_eq_left cA, ite_eq_left (of_decide_eq_true (RC.nodup_of cN)), hq]
      dsimp only
      rw [ite_eq_left cC]
      rfl
    · rw [ite_eq_right cC] at zD; exact absurd zD (fun hc => AM.fail_ok hc)
  | cons ms rest =>
    rw [hm] at z5 hmems
    obtain ⟨mP, msP', hmP, hmsP, -⟩ := mapM_option_cons_inv_rc' hmems
    obtain ⟨y, s6, k6, z6⟩ := AM.bind_ok z5
    obtain ⟨rfl, hs6⟩ := AM.pure_ok k6
    subst hs6
    have hn0 : Store.decodeN (IndCtx.store s6) ms.cvT.name =
        some ((pP.memberNames.head?).getD ConLeche.Name.anonymous) := by
      rw [denoteN_ext_rc' (decCV_name_rc' (dMember_inv_rc' hmsP).1) p24.ext]
      simp [ConLeche.BlockShape.memberNames, hmP]
    generalize hg0 : (pP.memberNames.head?).getD ConLeche.Name.anonymous = n0P at hn0
    have p06 := p24
    obtain ⟨want, sB, kB, zB⟩ := AM.bind_ok z6
    obtain ⟨pB, hwant⟩ := RC.recAuxNamesMk_run ms.cvT.name n0P
      (List.range (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs).length) _ sB want
      p06.ok hn0 kB
    have pAB := p06.trans pB
    have hrecsB := mapM_option_ext_rc' (fun x y h => dRec_ext_rc' pAB.ext x y h) _ _ hrecs
    have hgot := recShapeNames_go (RC.filter_recs (fun t => !decide (t < pP.k)) hrecsB)
    rw [← hk] at hgot
    have hlen1 := denoteNList_length_rc' _ _ hgot
    have hlen2 := denoteNList_length_rc' _ _ hwant
    have hlenF : (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs).length =
        (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs).length := by
      have := ConLeche.option_mapM_length (RC.filter_recs (fun t => !decide (t < pP.k)) hrecs)
      rw [← hk] at this ⊢; exact this.symm
    have hA : (((List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).length == want.length &&
          want.all (fun x => (List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).contains x)) &&
          (List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).all
            (fun x => want.contains x)) =
        (((List.map (fun x => x.cvR.name) (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs)).length ==
            (List.map (fun i => n0P.str (toString "rec_" ++ toString (i + 1)))
              (List.range (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs).length)).length &&
          (List.map (fun i => n0P.str (toString "rec_" ++ toString (i + 1)))
              (List.range (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs).length)).all
            (fun x => (List.map (fun x => x.cvR.name)
              (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs)).contains x)) &&
          (List.map (fun x => x.cvR.name) (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs)).all
            (fun x => (List.map (fun i => n0P.str (toString "rec_" ++ toString (i + 1)))
              (List.range (List.filter (fun rc => !decide (rc.tgt < pP.k)) pP.recs).length)).contains x)) := by
      rw [hlen1, hlen2, all_contains_eq pB.ok.wf hgot hwant, all_contains_eq pB.ok.wf hwant hgot,
        hlenF, hk]
    by_cases cA : (((List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).length == want.length &&
          want.all (fun x => (List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).contains x)) &&
          (List.map (fun x => x.cvR.name)
            (List.filter (fun rc => !decide (rc.tgt < p.k)) p.recs)).all
            (fun x => want.contains x)) = true
    case neg => rw [ite_eq_right cA] at zB; exact absurd zB RC.failBindOk
    rw [ite_eq_left cA] at zB
    rw [hA] at cA
    have zC := zB
    have hnames := recShapeNames_go hrecsB
    have hnd := nameNodup_spec_rc' pB.ok.wf _ _ hnames
    by_cases cN : nameNodup (List.map (fun x => x.cvR.name) p.recs) = true
    case neg => rw [ite_eq_right cN] at zC; exact absurd zC RC.failBindOk
    rw [ite_eq_left cN] at zC
    rw [hnd] at cN
    have zD := zC
    have hsp := blockSplit_spec (IndCtx.store sB) block blockP (denoteCIList_mono_rc' pAB.ext _ _ hblk)
    cases hbs : Ind.blockSplit block with
    | none => rw [hbs] at zD; exact absurd zD (fun hc => AM.fail_ok hc)
    | some q =>
    rw [hbs] at zD hsp
    obtain ⟨cvTs, cs, rs⟩ := q
    obtain ⟨⟨cvTsP, csP, rsP⟩, hq, hcv, hcs, hrs⟩ := hsp
    dsimp only at zD
    have hC : (cvTs.length == p.k && rs.length == p.recs.length &&
          List.map (fun x => x.fst.name) p.allCtors == List.map (fun x => x.fst.name) cs) =
        (cvTsP.length == pP.k && rsP.length == pP.recs.length &&
          List.map (fun x => x.fst.name) pP.allCtors == List.map (fun x => x.fst.name) csP) := by
      rw [ConLeche.option_mapM_length hcv, ConLeche.option_mapM_length hrs, hk, ConLeche.option_mapM_length hrecs,
        beq_nhandleList_eq_rc' pB.ok.wf
          (dCtors_names_rc' (dCtors_ext_rc' pAB.ext _ _ (BlockShape.allCtors_spec hsh)))
          (RC.ctors3_names hcs)]
    by_cases cC : (cvTs.length == p.k && rs.length == p.recs.length &&
          List.map (fun x => x.fst.name) p.allCtors == List.map (fun x => x.fst.name) cs) = true
    · rw [ite_eq_left cC] at zD
      obtain ⟨-, rfl⟩ := AM.pure_ok zD
      rw [hC] at cC
      refine ⟨pAB, ?_⟩
      simp only [ConLeche.targetRecPins, hg0]
      rw [ite_eq_left hL, ite_eq_left hU, ite_eq_left hS, ite_eq_left cA, ite_eq_left (of_decide_eq_true (RC.nodup_of cN)), hq]
      dsimp only
      rw [ite_eq_left cC]
      rfl
    · rw [ite_eq_right cC] at zD; exact absurd zD (fun hc => AM.fail_ok hc)

/-! ## A recursor's class, resolved -/

/-- `intern_run_ir'` at the alias (private there and here); the store law from the caller, as
`internMk_run_rc'R`. -/
private theorem internMk_run_ir'R {s s' : σ} {v : Node} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v)
    (hspec : ∀ {h' : Handle} {st' : Store}, (IndCtx.store s).internMk v = some (h', st') → st'.WF)
    (hrun : (Ind.internMk v : AM σ Handle) s = .ok (h, s')) :
    GS_ir' s s' ∧ (IndCtx.store s).internMk v = some (h, IndCtx.store s') := by
  unfold Ind.internMk at hrun
  rw [getStore_bind_ir'] at hrun
  cases hi : (IndCtx.store s).internMk v with
  | none => rw [hi] at hrun; exact absurd hrun (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨h', st'⟩ := p
    rw [hi] at hrun
    obtain ⟨u, s₂, hset, hp⟩ := AM.bind_ok hrun
    have hs₂ : s₂ = IndCtx.setStore s st' := AM.modify_ok hset
    subst hs₂
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hp
    have hst := (hI (σ := σ)).store_set s st'
    refine ⟨GS_ir'.of_grows hok (hspec hi) (Kept.internMk_grows hok.wf hk hi), ?_⟩
    rw [hst]

/-- `internS_run_ir'` at the alias. -/
private theorem internSMk_run_ir'R {s s' : σ} {x : String} {h : Handle} (hok : StateOK s)
    (hrun : (Ind.internSMk x : AM σ Handle) s = .ok (h, s')) :
    GS_ir' s s' ∧ Store.decodeS (IndCtx.store s') h = some x := by
  obtain ⟨p, hi⟩ := internMk_run_ir'R (v := .s x) hok trivial
    (fun hi => (internSMk_spec hok.wf hi).1) hrun
  exact ⟨p, (internSMk_spec hok.wf hi).2.2⟩

variable {eager : Bool} {env : Env} {fe : EnvV}

section Ann

variable {E : Env} {feR : EnvV}

/-- `annWitness_run_ir'` at the alias (private there and here). -/
private theorem annWitnessMk_run_ir' {s s' : σ} {D : Handle} {DP : Expr} {r : Bool}
    (hok : StateOK s) (hE : IFEnvOK E feR s)
    (hD : Store.decodeE (IndCtx.store s) D = some DP)
    (hrun : Ind.annWitnessMk feR D s = .ok (r, s')) :
    GS_ir' s s' ∧ (r = true → ConLeche.annWitness E.find? DP = true) := by
  unfold Ind.annWitnessMk at hrun
  rw [tagOf_bind_ir' hok.wf hD] at hrun
  cases DP
  case const N us =>
    simp only [exprTag, beq_self_eq_true, ↓reduceIte] at hrun
    obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨rfl, n, u, rfl, hn, hu⟩ := viewConst_dec_ir' hD h1
    simp only at h2
    obtain ⟨o2, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨rfl, rfl⟩ := viewLsLen_run_ir' h3
    rw [lsLen_spec hu] at h4
    cases us with
    | cons l ls =>
      simp only [List.length_cons] at h4
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
      exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩
    | nil =>
      simp only [List.length_nil] at h4
      obtain ⟨x, s₃, h5, h6⟩ := AM.bind_ok h4
      obtain ⟨g1, hx⟩ := internSMk_run_ir'R hok h5
      obtain ⟨m, s₄, h7, h8⟩ := AM.bind_ok h6
      obtain ⟨g2, hm⟩ := internNStr_run_ir' g1.ok (decodeN_ext g1.ext hn) hx h7
      have g12 := g1.trans g2
      have hE' := IFEnvOK.mono_ir' hE g12
      obtain ⟨o3, s₅, h9, h10⟩ := AM.bind_ok h8
      obtain ⟨hs, ho3⟩ := find?_run_ir' h9
      subst hs
      cases o3 with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h10
        exact ⟨g12, fun hr => nomatch hr⟩
      | some c =>
        obtain ⟨C, hC, hfind⟩ := findV_find_ir' hE'.view hm ho3.symm
        have hcv := EnvGrow.decCI_cv hC
        obtain ⟨-, hlps, hty⟩ := decCV_parts_ir' hcv
        simp only at h10
        by_cases hb : (c.toConstantVal.type == D) = true
        · rw [ite_eq_left hb] at h10
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h10
          refine ⟨g12, fun hr => ?_⟩
          simp only [CInfoH.toConstantVal] at hb
          simp only [CInfoH.toConstantVal, CValH.levelParams, beq_iff_eq,
            List.length_eq_zero_iff] at hr
          rw [hr] at hlps
          simp only [denoteNList, Option.some.injEq] at hlps
          have hbe : (C.toConstantVal.type == Expr.const N []) = true := by
            rw [beq_decodeE g12.ok.wf hty (decodeE_ext g12.ext hD)]; exact hb
          simp only [ConLeche.annWitness, hfind, hbe, ← hlps, List.isEmpty_nil, Bool.and_self]
        · rw [ite_eq_right hb] at h10
          obtain ⟨rfl, rfl⟩ := AM.pure_ok h10
          exact ⟨g12, fun hr => nomatch hr⟩
  all_goals
    simp only [exprTag] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨GS_ir'.refl hok, fun hr => nomatch hr⟩

/-- `annWitness_run` at the alias. -/
theorem annWitnessMk_run {s s' : σ} {D : Handle} {DP : Expr} {r : Bool}
    (hok : CheckOK Pf env fe s) (hE : IFEnvOK E feR s)
    (hD : Store.decodeE (IndCtx.store s) D = some DP)
    (hrun : Ind.annWitnessMk feR D s = .ok (r, s')) :
    CoreStep Pf env fe s s' ∧ (r = true → ConLeche.annWitness E.find? DP = true) := by
  obtain ⟨g, h⟩ := annWitnessMk_run_ir' hok.state hE hD hrun
  exact ⟨g.toCore hok, h⟩

end Ann

end ConLecheX86.Link.Ind
