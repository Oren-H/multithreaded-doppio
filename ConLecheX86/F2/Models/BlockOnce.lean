-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M4b.Proof.BlockTail
import all ConLecheX86.M4b.Proof.BlockInstall
import all ConLecheX86.M4b.Proof.BlockTail

@[expose] public section

namespace ConLecheX86.Model.Ind

open ConLecheX86.Model

variable {σ : Type} [IndCtx σ]

open ConLeche

def checkBlockPositivityAt (mode : CheckMode) (fe : EnvV) (ctx : NestCtx) (holes : List Handle) (p : BlockShape) :
    AM σ (List (List (List NestFieldKind × Handle)) × NestState) := do
  nestUniform ctx p.memberCtors
  let (outs, ns) ← nestRoot mode fe ctx holes p.memberCtors {} []
  let z ← zeroLevel
  let isProp := (← lvlEq? ctx.sort z) == some true
  checkAbsCtorSortsAll mode fe ctx isProp p.memberCtors outs
  pure (outs, ns)

def checkBlockPassOnce (mode : CheckMode) (fe : EnvV) (p₀ : BlockShape) (isRec : Bool) :
    AM σ BlockPass := do
  let (fe₁, p₁) ← checkBlockInds mode fe p₀ isRec
  flushCaches
  checkBlockCtors mode fe₁ fe₁ p₁ p₁.members
  let (ctx, holes) ← blockNestCtx p₁
  let (rd, ms) ← checkBlockClasses mode fe₁ p₁ ctx.params
  let (outs, pos) ← checkBlockPositivityAt mode fe₁ ctx holes p₁
  let seeds ← classSeeds ctx holes ms
  let ns ← nestSeeds mode fe₁ ctx seeds pos
  pure { env1 := fe₁, p := p₁, kinds := nestOutKinds outs, params := ctx.params,
         rd := rd, cls := ms, tbl := ns.ctorNfs.toList }

end ConLecheX86.Model.Ind

namespace ConLecheX86.Link.Ind

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}

open BT

theorem checkBlockPositivityAt_spec {env : Env} (fe : EnvV)
    (henv : EnvWF env)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape)
    (hct : ∀ ctorsA ∈ pP.memberCtors, ∀ c ∈ ctorsA, Expr.WScoped 0 c.1.type)
    (ctx : Ind.NestCtx) (holes : List Handle) (ctxP : ConLeche.NestCtx) (holesP : List ConLeche.Expr)
    (hctxOk : NestCtxOk ctxP) (hhw : ∀ x ∈ holesP, Expr.WScoped (ctxP.hiAt 0) x ∧ ∃ i ty, x = .fvar i ty)
    (hpar : ∀ x ∈ ctxP.params, Expr.WScoped (ctxP.hiAt 0) x) (hlow : ctxP.hiAt 0 ≤ 2 ^ 29)
    (hnh : ConLeche.nestHoles ctxP = some holesP)
    (fk1 : FOk (ConLeche.blockNestCtx (m := CheckM) pP env.find?) (ctxP, holesP)) :
    CSpecF σ Pf env fe
      (fun st => dShape st p = some pP ∧ dCtx st env.find? ctx = some ctxP ∧ denoteEList st holes = some holesP)
      (Ind.checkBlockPositivityAt .verified fe ctx holes p)
      (fun st r v => dOutss st r.1 = some v.1 ∧ dState st r.2 = some v.2)
      (ConLeche.checkBlockPositivity (pureOps .verified) env env.find? pP) := by
  intro s₀ s' r hok hpre hrun
  obtain ⟨hp, hctx, hholes⟩ := hpre
  have hcas := memberCtors_denote hp
  have hcl : ∀ cs ∈ pP.memberCtors, ∀ c ∈ cs, c.1.type.hasFvar = false :=
    fun cs hcs c hc => ConLeche.Cached.ws0_hasFvar (hct cs hcs c hc)
  simp only [Ind.checkBlockPositivityAt] at hrun
  obtain ⟨u2, s₂, k2, z2⟩ := AM.bind_ok hrun
  obtain ⟨c2, u2v, -, fk2⟩ := nestUniform_spec env.find? ctx ctxP hlow p.memberCtors pP.memberCtors
    s₀ s₂ u2 hok ⟨hctx, hcas⟩ k2
  have x12 := c2.ext
  obtain ⟨t3, s₃, k3, z3⟩ := AM.bind_ok z2
  obtain ⟨c3, ⟨outsP, nsP⟩, ⟨houts, hns, hwN⟩, fk3⟩ := nestRoot_spec henv hctxOk hlow holes holesP
    (fun y hy => (hhw y hy).1) (by rw [ConLeche.nestHoles_length hnh]; exact Nat.le_refl _) hpar
    p.memberCtors pP.memberCtors {} {} [] [] hcl s₂ s₃ t3 c2.ok
    ⟨dCtx_ext _ c2.ext _ _ hctx, denoteEList_ext_bi' c2.ext _ _ hholes,
      dCtors_ext.list x12 _ _ hcas, by simp [dState], by simp [dOutss]⟩ k3
  obtain ⟨outs, ns⟩ := t3
  simp only [List.nil_append] at houts
  dsimp only at houts hns z3
  have x13 := x12.trans c3.ext
  obtain ⟨z, s₄, k4, z4⟩ := AM.bind_ok z3
  obtain ⟨p4, hz⟩ := zeroLevel_run_bi' c3.ok.state k4
  have c4 := p4.toCore c3.ok
  obtain ⟨ov, s₅, k5, z5⟩ := AM.bind_ok z4
  obtain ⟨namesP, lpsP, paramsP, sortP, _, hceq, -, -, -, hsort, -, _⟩ := dCtx_inv hctx
  have hfind : ctxP.find? = env.find? := by rw [hceq]
  have hsort' : Store.decodeL (IndCtx.store s₄) ctx.sort = some ctxP.sort := by
    rw [hceq]; exact denoteL_ext_bi' hsort ((c2.ext.trans c3.ext).trans p4.ext)
  obtain ⟨c5, hov⟩ := lvlEq_crun_bi' c4.ok hsort' hz k5
  have x15 := (x13.trans p4.ext).trans c5.ext
  obtain ⟨u6, s₆, k6, z6⟩ := AM.bind_ok z5
  obtain ⟨c6, u6v, -, fk6⟩ := checkAbsCtorSortsAll_specF fe henv ctx ctxP _
    (by rw [hov]; cases ctxP.sort.isEquiv Level.zero <;> rfl)
    p.memberCtors pP.memberCtors outs outsP hwN s₅ s₆ u6 c5.ok
    ⟨by rw [hfind]; exact dCtx_ext _ (((c2.ext.trans c3.ext).trans p4.ext).trans c5.ext) _ _ hctx,
      dCtors_ext.list x15 _ _ hcas, dOutss_ext (p4.ext.trans c5.ext) _ _ houts⟩ k6
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z6
  refine ⟨(((c2.trans c3).trans c4).trans c5).trans c6, (outsP, nsP),
    ⟨dOutss_ext ((p4.ext.trans c5.ext).trans c6.ext) _ _ houts,
      dState_ext ((p4.ext.trans c5.ext).trans c6.ext) _ _ hns⟩, ?_⟩
  unfold ConLeche.checkBlockPositivity
  exact FOk.bind fk1 (FOk.bind fk2 (FOk.bind fk3 (FOk.bind fk6 (FOk.pure _))))

theorem checkBlockPassOnce_base {mode : CheckMode} {fe : EnvV} {p₀ : Ind.BlockShape} {isRec : Bool}
    {s s' : σ} {q : Ind.BlockPass}
    (h : Ind.checkBlockPassOnce mode fe p₀ isRec s = .ok (q, s')) : q.env1.base = fe.base := by
  simp only [Ind.checkBlockPassOnce] at h
  obtain ⟨⟨fe₁, p₁⟩, s₁, h1, h2⟩ := AM.bind_ok h
  obtain ⟨u, s₂, -, h3⟩ := AM.bind_ok h2
  obtain ⟨u3, s₃, -, h4⟩ := AM.bind_ok h3
  obtain ⟨⟨ctx, holes⟩, s₄, -, h5⟩ := AM.bind_ok h4
  obtain ⟨⟨rd, ms⟩, s₅, -, h6⟩ := AM.bind_ok h5
  obtain ⟨⟨outs, pos⟩, s₆, -, h7⟩ := AM.bind_ok h6
  obtain ⟨seeds, s₇, -, h8⟩ := AM.bind_ok h7
  obtain ⟨ns, s₈, -, h9⟩ := AM.bind_ok h8
  obtain ⟨rfl, -⟩ := AM.pure_ok h9
  exact checkBlockInds_base_bt' h1

theorem checkBlockPassOnce_of {env : Env} {fe : EnvV} {p₀ : Ind.BlockShape} {p₀P : ConLeche.BlockShape}
    {isRec : Bool} {s s' : σ} {q : Ind.BlockPass}
    (henv : EnvWF env) (hck : CheckOK Pf env fe s) (hrel : EnvRel Pf env fe (IndCtx.store s))
    (hp : dShape (IndCtx.store s) p₀ = some p₀P)
    (hdecl : ∀ ms ∈ p₀P.members, MemberDeclaredWF env ms)
    (hdn : ∀ ms ∈ p₀P.members, ms.declared.name = ms.cvT.name)
    (hrun : Ind.checkBlockPassOnce .verified fe p₀ isRec s = .ok (q, s')) :
    ∃ env₁ qP, InstStep s s' ∧ CheckOK Pf env₁ q.env1 s' ∧
      EnvRel Pf env₁ q.env1 (IndCtx.store s') ∧ EnvWF env₁ ∧
      dPass (IndCtx.store s') env₁ q = some qP ∧ (∀ cv ∈ qP.p.formers, Expr.WScoped 0 cv.type) ∧
      EnvWF (ConLeche.consBlockCtors qP.p.nP qP.p.ctorGroups env₁) ∧
      (∀ g ∈ qP.p.ctorGroups, ∀ c ∈ g.2, Pf.find? c.1.name = none) ∧
      (∀ M ∈ qP.cls, ConLeche.Cached.ClassMajScoped qP.p.nP M ∧ M.pfvs.length ≤ 2 ^ 29) ∧
      qP.params.length = qP.p.nP ∧
      FOk (ConLeche.checkBlockPass (pureOps .verified) env p₀P isRec) qP ∧
      fe.ovl.length < q.env1.ovl.length ∧
      (∀ m ∈ p₀P.members, resolves env m.cvT.type = true) ∧
      (∀ m ∈ p₀P.members, ∀ c ∈ m.ctors, resolves env₁ c.1.type = true) ∧
      qP.p.members = p₀P.members ∧ qP.p.recs = p₀P.recs ∧
      ∀ n, (env₁.find? n).isSome = true → (env.find? n).isSome = true ∨ ∃ m ∈ p₀P.members, m.declared.name = n := by
  simp only [Ind.checkBlockPassOnce] at hrun
  obtain ⟨⟨fe₁, p₁⟩, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨c1, ⟨env₁, p₁P⟩, ⟨hrel1, hsh1, hres1, hovl1⟩, hF1⟩ :=
    checkBlockInds_spec_x fe henv p₀ p₀P isRec hdn s s₁ _ hck ⟨hp, hrel⟩ h1
  dsimp only at h2 hrel1 hsh1 hF1 hovl1 hres1
  obtain ⟨env₁K, hrelK, hkokK⟩ :=
    checkBlockInds_kok_x fe henv p₀ p₀P isRec hdn s s₁ _ hck ⟨hp, hrel⟩ h1
  dsimp only at hrelK hkokK
  rw [envOKV_unique_bt' hrelK.ienv hrel1.ienv] at hkokK
  have hF1' := hF1
  obtain ⟨henv₁, hTf⟩ := direct_block_inds_wf henv hdecl hF1'
  have hfor : p₁P.formers = p₀P.formers := by
    show p₁P.members.map _ = p₀P.members.map _
    rw [checkBlockInds_members hF1']
  have hT : ∀ cv ∈ p₁P.formers, Expr.WScoped 0 cv.type := fun cv hcv =>
    Expr.WScoped.of_not_hasFvar (hTf cv (hfor ▸ hcv))
  have hzT : ∀ ms ∈ p₁P.members, Expr.WScoped 0 ms.cvT.type :=
    fun ms hms => hT ms.cvT (List.mem_map_of_mem hms)
  obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨c2, i2, hs2⟩ := ReadOK.flush
    (⟨c1.ok.state, hrel1.ienv, hrel1.ext, hkokK⟩ : ReadOK Pf env₁ fe₁ s₁) h3
  have x2 : Store.Ext (IndCtx.store s₁) (IndCtx.store s₂) := by rw [hs2]; exact Store.Ext.refl _
  obtain ⟨hms1, -⟩ := dShape_inv hsh1
  obtain ⟨u3, s₃, h5, h6⟩ := AM.bind_ok h4
  obtain ⟨c3, _, hres3, hF3⟩ :=
    checkBlockCtors_specF_b fe₁ fe₁ henv₁ p₁ p₁P env₁ rfl p₁.members p₁P.members hzT s₂ s₃ u3 c2
      ⟨dShape_ext x2 _ _ hsh1, dMember_ext.list x2 _ _ hms1, (hI (σ := σ)).view c2.kok⟩ h5
  have x3 := c3.ext
  obtain ⟨⟨ctx, holes⟩, s₄, h7, h8⟩ := AM.bind_ok h6
  obtain ⟨c4, ⟨ctxP, holesP⟩, ⟨hctx, hholes, hctxOk, hhw, hpar, hlen, hnh, hnP, hlow⟩, hF4⟩ :=
    blockNestCtx_spec fe₁ henv₁ p₁ p₁P hT s₃ s₄ _ c3.ok (dShape_ext (x2.trans x3) _ _ hsh1) h7
  dsimp only at h8 hctx hholes hctxOk hhw hpar hlen hnh hnP hlow hF4
  have h29 : ctxP.nP ≤ 2 ^ 29 := by unfold ConLeche.NestCtx.hiAt at hlow; omega
  have hparN := blockNestCtx_params_scoped hT hF4
  dsimp only at hparN
  have x4 := c4.ext
  have x14 : Store.Ext (IndCtx.store s₁) (IndCtx.store s₄) := x2.trans (x3.trans x4)
  obtain ⟨namesP, lpsP, paramsP, sortP, _, hctxEq, -, -, hparams, -, -, _⟩ := dCtx_inv hctx
  obtain ⟨⟨rd, ms⟩, s₅, h9, h10⟩ := AM.bind_ok h8
  obtain ⟨c5, ⟨rdP, msP⟩, ⟨hrd, hmsP, hMsc⟩, hF5⟩ :=
    checkBlockClasses_spec fe₁ henv₁ p₁ p₁P ctx.params ctxP.params (hnP ▸ h29) (by rw [hlen, hnP])
      hparN s₄ s₅ _ c4.ok
      ⟨dShape_ext x14 _ _ hsh1, by rw [hctxEq]; exact hparams⟩ h9
  dsimp only at h10 hrd hmsP hMsc hF5
  have x5 := c5.ext
  have x15 : Store.Ext (IndCtx.store s₁) (IndCtx.store s₅) := x14.trans x5
  obtain ⟨⟨outs, pos⟩, s₆, h11, h12⟩ := AM.bind_ok h10
  obtain ⟨c6, ⟨outsP, posP⟩, ⟨houts, hpos⟩, hF6⟩ :=
    checkBlockPositivityAt_spec fe₁ henv₁ p₁ p₁P (checkBlockCtors_types hF3) ctx holes ctxP holesP
      hctxOk hhw hpar hlow hnh hF4 s₅ s₆ _ c5.ok
      ⟨dShape_ext x15 _ _ hsh1, dCtx_ext _ x5 _ _ hctx, denoteEList_ext_bt' x5 _ _ hholes⟩ h11
  dsimp only at h12 houts hpos hF6
  have x6 := c6.ext
  obtain ⟨seeds, s₇, h13, h14⟩ := AM.bind_ok h12
  obtain ⟨p7, hseeds⟩ := classSeeds_spec env₁.find? ctx ctxP h29 holes holesP ms msP s₆ s₇ seeds
    c6.ok.state
    ⟨dCtx_ext _ (x5.trans x6) _ _ hctx, denoteEList_ext_bt' (x5.trans x6) _ _ hholes,
      dMajor_ext.list x6 _ _ hmsP⟩ h13
  have c7 := p7.toCore c6.ok
  obtain ⟨ns, s₈, h15, h16⟩ := AM.bind_ok h14
  obtain ⟨c8, nsP, hns, hF8⟩ := nestSeeds_spec (env := env₁) (fe := fe₁) henv₁
    hctxOk hlow seeds (ConLeche.classSeeds ctxP holesP msP) pos posP
    (fun k hk x hx => by
      obtain ⟨M, hM, hMn, rfl⟩ := ConLeche.Cached.mem_classSeeds hk
      exact (ConLeche.nestSeedOf_ds hnh hlen (fun y hy => ConLeche.Expr.fvarB_le (by
        rw [hnP]; exact (((hMsc M hM).2.1 hMn).2 y hy).2)) x hx).2 (fun y hy => (hhw y hy).1) hpar)
    s₇ s₈ ns c7.ok
    ⟨dCtx_ext _ (x5.trans (x6.trans c7.ext)) _ _ hctx, hseeds, dState_ext c7.ext _ _ hpos⟩
    h15
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h16
  have x8 := c8.ext
  have x7 := c7.ext
  have x58 : Store.Ext (IndCtx.store s₅) (IndCtx.store s') := x6.trans (x7.trans x8)
  have x18 : Store.Ext (IndCtx.store s₁) (IndCtx.store s') := x15.trans x58
  have hFP : FOk (ConLeche.checkBlockPass (pureOps .verified) env p₀P isRec)
      ⟨env₁, p₁P, ConLeche.nestOutKinds outsP, ctxP.params, rdP, msP, nsP.ctorNfs⟩ := by
    unfold ConLeche.checkBlockPass
    exact FOk.bind hF1 (FOk.seq hF3 (FOk.bind hF4 (FOk.bind hF5 (FOk.bind hF6
      (FOk.bind hF8 (FOk.pure _))))))
  have hF3' := hF3
  obtain ⟨_, hF3r⟩ := ConLeche.checkBlockCtors_inv hF3'
  have hfrC : ∀ g ∈ p₁P.ctorGroups, ∀ c ∈ g.2, Pf.find? c.1.name = none := by
    intro g hg c hc
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hg
    have h0 := ConLeche.checkBlockCtors_fresh hF3r ms.ctors (List.mem_map_of_mem hms) c hc
    cases hP : Pf.find? c.1.name with
    | none => rfl
    | some ci => rw [hrel1.ext.find _ ci hP] at h0; exact nomatch h0
  refine ⟨env₁, _, (c1.toInst.trans i2).trans (c3.toInst.trans (c4.toInst.trans
      (c5.toInst.trans (c6.toInst.trans (c7.toInst.trans c8.toInst))))), c8.ok,
    EnvRel.ofCheck c8.ok, henv₁, ?_, hT,
    direct_block_ctors_wf henv₁ hF3r, hfrC, fun M hM => ⟨hMsc M hM, by rw [(hMsc M hM).2.2, ← hnP]; exact h29⟩, by rw [hlen, hnP], hFP,
    by
      obtain ⟨ovs, hvs, hpos, -⟩ := hovl1
      show fe.ovl.length < fe₁.ovl.length
      rw [hvs, List.length_append]
      omega, hres1, by rw [← checkBlockInds_members hF1']; exact hres3, checkBlockInds_members hF1', ?_, ?_⟩
  rotate_left
  · obtain ⟨_, _, _, _, _, -, hq, -⟩ := ConLeche.checkBlockInds_shape hF1'
    show p₁P.recs = p₀P.recs
    rw [hq]; rfl
  · intro n hn
    obtain ⟨_, _, _, _, _, -, -, he, -⟩ := ConLeche.checkBlockInds_shape hF1'
    rw [he] at hn
    rcases consBlockInds_names_of hn with h | ⟨cv, hcv, h⟩
    · exact .inl h
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hcv
      exact .inr ⟨m, hm, h⟩
  have hkinds := nestOutKinds_denote houts
  rw [← hkinds]
  exact dPass_mk (dShape_ext x18 _ _ hsh1)
    (denoteEList_ext_bt' (x5.trans x58) _ _ (by rw [hctxEq]; exact hparams))
    (dClassRead_ext x58 _ _ hrd) (dMajor_ext.list x58 _ _ hmsP) (dState_ctorNfs hns)

end ConLecheX86.Link.Ind
