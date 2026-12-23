import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockModel
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Blk.IndInstPremises
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Blk.IndRuleCtorSrc

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F11.Drv.CheckBlock
open_if_ns ConLecheX86.F2.Prove.F11.Drv.CheckBlock
open ConLecheX86.Prove.F11.Blk.IndInstPremises (ViewEntry RuleCtorSrc)

namespace ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc
open_if_ns ConLecheX86.Prove.F11.Blk.IndRuleCtorSrc

variable {σ : Type}

/-- **One record against its generated entry**: its rules name constructors of the entry's class. -/
theorem streamRecCheck_post [IndCtx σ] (mode : ConLeche.CheckMode) (fe : EnvV) (rc : RecShape)
    (g : CValH × TargetMajor × List Handle) :
    cbPost (streamRecCheckF2 mode fe rc g : AM σ Unit)
      (fun _ => ∀ r ∈ rc.rules, ∃ c ∈ g.2.1.ctors, r.ctor = c.1.name) := by
  intro s a s' h
  obtain ⟨u, s₁, h1, -⟩ := cb_am_bind_ok (x := streamRulesShape rc.rules g.2.1.ctors) h
  exact streamRulesShape_post rc.rules g.2.1.ctors s u s₁ h1

theorem streamRecsCheck_cons_cons [IndCtx σ] (mode : ConLeche.CheckMode) (fe : EnvV) (rc : RecShape) (rcs : List RecShape)
    (g : CValH × TargetMajor × List Handle) (gs : List (CValH × TargetMajor × List Handle)) :
    (streamRecsCheckF2 mode fe (rc :: rcs) (g :: gs) : AM σ Unit) = (do
      streamRecCheckF2 mode fe rc g
      streamRecsCheckF2 mode fe rcs gs) := rfl

theorem streamRecsCheck_cons_nil [IndCtx σ] (mode : ConLeche.CheckMode) (fe : EnvV) (rc : RecShape) (rcs : List RecShape) :
    (streamRecsCheckF2 mode fe (rc :: rcs) [] : AM σ Unit) =
      fail (.internal "stored recursors: the generated family is not the records'") := rfl

/-- **The block's records against the generated family**, record by record. -/
theorem streamRecsCheck_post [IndCtx σ] (mode : ConLeche.CheckMode) (fe : EnvV) :
    ∀ (recs : List RecShape) (out : List (CValH × TargetMajor × List Handle)),
      cbPost (streamRecsCheckF2 mode fe recs out : AM σ Unit) (fun _ => RulesNamed recs out)
  | [], _ => fun _ _ _ _ rc hrc => nomatch hrc
  | rc :: rcs, [] => by
    rw [ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc.streamRecsCheck_cons_nil]
    exact cbPost_fail _ _
  | rc :: rcs, g :: gs => by
    rw [ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc.streamRecsCheck_cons_cons]
    refine cbPost_bind (ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc.streamRecCheck_post mode fe rc g) fun _ h1 => ?_
    refine cbPost_mono (streamRecsCheck_post mode fe rcs gs) fun _ ih => ?_
    intro rc' hrc'
    rcases List.mem_cons.mp hrc' with rfl | hrc'
    · exact ⟨g, List.mem_cons_self .., h1⟩
    · obtain ⟨g', hg', hr⟩ := ih rc' hrc'
      exact ⟨g', List.mem_cons_of_mem _ hg', hr⟩

/-- **The tail's stream check**: at a successful `checkBlockTailF2`, its `checkBlockRecF2` run answers a generated
family `out` such that every rule of every record of `q.p.recs` names a constructor of the class of some entry of
`out` (at a block whose recursors carry no rules, the records carry none: `ruleOutAll`). -/
theorem checkBlockTail_rules [IndCtx σ] {mode : ConLeche.CheckMode} {block : List CInfoH} {q : BlockPass}
    {Q : List ProjTableH} {s s' : σ} {fe₃ : EnvV} (h : checkBlockTailF2 mode block q Q s = .ok (fe₃, s')) :
    ∃ (s₁ s₂ : σ) (fe₂b : EnvV) (out : List (CValH × TargetMajor × List Handle)),
      checkBlockRecF2 mode (consBlockCtors q.p.nP q.p.ctorGroups q.env1) q.p (blockNestedBit q.p q.kinds) q.params
        q.tbl q.rd q.cls block s₁ = .ok ((fe₂b, out), s₂) ∧
      ∀ rc ∈ q.p.recs, ∀ r ∈ rc.rules, ∃ g ∈ out, ∃ c ∈ g.2.1.ctors, r.ctor = c.1.name := by
  unfold checkBlockTailF2 at h
  dsimp only at h
  obtain ⟨_, s1, -, h⟩ := cb_am_bind_ok h
  obtain ⟨_, s2, -, h⟩ := cb_am_bind_ok h
  obtain ⟨_, s3, -, h⟩ := cb_am_bind_ok h
  obtain ⟨_, _, -, h⟩ := cb_am_bind_ok h
  obtain ⟨_, s4, -, h⟩ := cb_am_bind_ok h
  obtain ⟨⟨fe₂b, out⟩, s5, hR, h⟩ := cb_am_bind_ok h
  dsimp only at h
  obtain ⟨_, s6, -, h⟩ := cb_am_bind_ok h
  obtain ⟨_, _, -, h⟩ := cb_am_bind_ok h
  obtain ⟨_, s7, -, h⟩ := cb_am_bind_ok h
  obtain ⟨_, s8, hS, -⟩ := cb_am_bind_ok h
  refine ⟨s4, s5, fe₂b, out, hR, ?_⟩
  split at hS
  · have hn := rulesNamed_ruleOutAll
      (ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc.streamRecsCheck_post mode _ _ _ s7 _ s8 hS)
    intro rc hrc r hr
    rw [hn rc hrc] at hr
    exact nomatch hr
  · have hn := ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc.streamRecsCheck_post mode _ _ _ s7 _ s8 hS
    intro rc hrc r hr
    obtain ⟨g, hg, hrs⟩ := hn rc hrc
    obtain ⟨c, hc, he⟩ := hrs r hr
    exact ⟨g, hg, c, hc, he⟩

section Layers

variable [IndCtx σ]

/-- **A recursor's major, resolved** (`targetMajorOfF2`): its class's constructors are a member's, or constructor
entries of the view. -/
theorem targetMajorOf_post (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (pfvs fvs : List Handle)
    (mty : Handle) :
    cbPost (targetMajorOfF2 mode fe p pfvs fvs mty : AM σ TargetMajor) (MSrc (CSrc fe p)) := by
  unfold targetMajorOfF2
  refine cbPost_bind (cbPost_any _) fun args _ => ?_
  refine cbPost_bind (cbPost_any _) fun hd _ => ?_
  refine cbPost_bind (cbPost_any _) fun tg _ => ?_
  split
  · refine cbPost_bind (cbPost_any _) fun ov _ => ?_
    cases ov with
    | none => exact cbPost_fail _ _
    | some Ius =>
      obtain ⟨I, us⟩ := Ius
      dsimp only
      split
      · refine cbPost_bind unwrapOr_post fun ms hms => ?_
        refine cbPost_bind (cbPost_any _) fun blvls _ => ?_
        split
        · exact cbPost_pure (fun c hc => Or.inl ⟨ms, List.mem_of_getElem? hms, hc⟩)
        · exact cbPost_fail _ _
      · refine cbPost_bind (cbPost_any _) fun q _ => ?_
        split
        · exact cbPost_fail _ _
        · refine cbPost_bind (targetCtorsOf_post fe I) fun oc hoc => ?_
          cases oc with
          | none => exact cbPost_fail _ _
          | some nc =>
            obtain ⟨nPc, ctors⟩ := nc
            have hct := hoc nPc ctors rfl
            dsimp only
            repeat' (first
              | exact cbPost_fail _ _
              | exact cbPost_fail_bind _ _ _
              | exact cbPost_pure (fun c hc => Or.inr (hct c hc))
              | refine cbPost_bind (cbPost_any _) fun _ _ => ?_
              | split
              | (dsimp only; done)
              | dsimp only)
  · exact cbPost_fail _ _

theorem classMajors_post (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (pfvs : List Handle) :
    ∀ keys : List ClassKey,
      cbPost (classMajorsF2 mode fe p pfvs keys : AM σ (List TargetMajor)) (fun ms => ∀ M ∈ ms, MSrc (CSrc fe p) M)
  | [] => by rw [classMajorsF2]; exact cbPost_pure (fun _ h => nomatch h)
  | k :: keys => by
    rw [classMajorsF2]
    refine cbPost_bind (cbPost_any _) fun _ _ => ?_
    refine cbPost_bind (cbPost_any _) fun _ _ => ?_
    refine cbPost_bind (ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc.targetMajorOf_post mode fe p pfvs pfvs _)
      fun m hm => ?_
    refine cbPost_bind (cbPost_any _) fun _ _ => ?_
    refine cbPost_bind (classMajors_post mode fe p pfvs keys) fun ms hms => cbPost_pure ?_
    intro M hM
    rcases List.mem_cons.1 hM with rfl | hM
    · exact hm
    · exact hms M hM

/-- **The block's classes** (`checkBlockClassesF2`): each from `targetMajorOfF2`. -/
theorem checkBlockClasses_post (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (params : List Handle) :
    cbPost (checkBlockClassesF2 mode fe p params : AM σ (ClassRead × List TargetMajor))
      (fun v => ∀ M ∈ v.2, MSrc (CSrc fe p) M) := by
  unfold checkBlockClassesF2
  refine cbPost_bind (cbPost_any _) fun o _ => ?_
  rcases o with _ | rd
  · exact cbPost_fail _ _
  · refine cbPost_bind (cbPost_any _) fun keys _ => ?_
    refine cbPost_bind (ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc.classMajors_post mode fe p params keys)
      fun ms hms => ?_
    split
    · exact cbPost_pure hms
    · exact cbPost_fail _ _

/-! ## The generated family keeps the classes' constructors -/

theorem targetMajorDefault_post : cbPost (targetMajorDefaultMkF2 : AM σ TargetMajor) (fun M => M.ctors = []) := by
  unfold targetMajorDefaultMkF2
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  exact cbPost_pure rfl

theorem targetMajorAt_post {P : CValH × Nat → Prop} {ms : List TargetMajor} (hms : ∀ M ∈ ms, MSrc P M) (c : Nat) :
    cbPost (targetMajorAtF2 ms c : AM σ TargetMajor) (MSrc P) := by
  unfold targetMajorAtF2
  split
  · rename_i m hm
    exact cbPost_pure (hms m (List.mem_of_getElem? hm))
  · exact cbPost_mono ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc.targetMajorDefault_post
      fun M h x hx => by rw [h] at hx; exact nomatch hx

theorem classRecsRulesOk_post (mode : ConLeche.CheckMode) (feR : EnvV) (pushed : List Handle) (g : ClassGen)
    (recCls : List Nat) (cvGs : List CValH) {P : CValH × Nat → Prop} (hcls : ∀ M ∈ g.cls, MSrc P M) :
    ∀ (cvs : List CValH) (cs : List Nat),
      cbPost (classRecsRulesOkF2 mode feR pushed g recCls cvGs cvs cs : AM σ _) (fun out => ∀ x ∈ out, MSrc P x.2.1)
  | [], cs => by
    rw [classRecsRulesOkF2.eq_2 mode feR pushed g recCls cvGs [] cs (fun _ _ _ _ hh _ => nomatch hh)]
    exact cbPost_pure (fun _ h => nomatch h)
  | cvG :: cvs, [] => by
    rw [classRecsRulesOkF2.eq_2 mode feR pushed g recCls cvGs (cvG :: cvs) [] (fun _ _ _ _ _ hh => nomatch hh)]
    exact cbPost_pure (fun _ h => nomatch h)
  | cvG :: cvs, c :: cs => by
    rw [classRecsRulesOkF2.eq_1]
    try dsimp only
    refine cbPost_bind (cbPost_any _) fun rhss _ => ?_
    refine cbPost_bind (ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc.targetMajorAt_post hcls c) fun m hm => ?_
    refine cbPost_bind (classRecsRulesOk_post mode feR pushed g recCls cvGs hcls cvs cs) fun rest hrest => cbPost_pure ?_
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hm
    · exact hrest x hx

theorem classesNfs_post (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (formerTys : List Handle)
    (tbl : List NestCtorNf) {P : CValH × Nat → Prop} :
    ∀ ms : List TargetMajor, (∀ M ∈ ms, MSrc P M) →
      cbPost (classesNfsF2 mode fe p formerTys tbl ms : AM σ (List TargetMajor)) (fun ms2 => ∀ M ∈ ms2, MSrc P M)
  | [], _ => by
    rw [classesNfsF2]
    exact cbPost_pure (fun _ h => nomatch h)
  | m :: ms, hms => by
    rw [classesNfsF2]
    refine cbPost_bind (cbPost_any _) fun esF2 _ => ?_
    refine cbPost_bind (classesNfs_post mode fe p formerTys tbl ms (fun M hM => hms M (List.mem_cons_of_mem _ hM)))
      fun rest hrest => cbPost_pure ?_
    intro M hM
    rcases List.mem_cons.1 hM with rfl | hM
    · exact hms m (List.mem_cons_self ..)
    · exact hrest M hM

/-- **The generated family** (`genRecCheckF2`): every entry's class keeps the constructors of one of the classes
`ms` it was given (`classesNfsF2` changes only `nfs`; `targetMajorAtF2` answers one of them or the empty default). -/
theorem genRecCheck_src (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (nestedBit : Bool)
    (params : List Handle) (tbl : List NestCtorNf) (rd : ClassRead) (ms : List TargetMajor)
    (block : List CInfoH) {P : CValH × Nat → Prop} (hms : ∀ M ∈ ms, MSrc P M) :
    cbPost (genRecCheckF2 mode fe p nestedBit params tbl rd ms block : AM σ _)
      (fun r => ∀ x ∈ r.2, MSrc P x.2.1) := by
  unfold genRecCheckF2
  dsimp only
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) fun cvRis _ => ?_
  split
  · exact cbPost_fail_bind _ _ _
  split
  focus
    refine cbPost_bind (cbPost_any _) fun _ _ => ?_
    split
    rotate_left
    exact cbPost_fail_bind _ _ _
  all_goals
    refine cbPost_bind (ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc.classesNfs_post mode fe p _ tbl ms hms)
      fun ms2 hms2 => ?_
    refine cbPost_bind (cbPost_any _) fun ctors _ => ?_
    split
    rotate_left
    · exact cbPost_fail_bind _ _ _
    refine cbPost_bind (cbPost_any _) fun formerTysC _ => ?_
    refine cbPost_bind (cbPost_any _) fun elim _ => ?_
    refine cbPost_bind (cbPost_any _) fun opre _ => ?_
    cases opre with
    | none => exact cbPost_fail _ _
    | some pre =>
      dsimp only
      refine cbPost_bind (cbPost_any _) fun cvGs _ => ?_
      generalize classFeR p cvGs rd.recCls fe = r
      obtain ⟨feR, prevs⟩ := r
      dsimp only
      refine cbPost_bind (cbPost_any _) fun _ _ => ?_
      refine cbPost_bind (cbPost_any _) fun _ _ => ?_
      refine cbPost_bind (ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc.classRecsRulesOk_post mode feR _ _ rd.recCls
        cvGs hms2 cvGs rd.recCls) fun out hout => ?_
      refine cbPost_bind (cbPost_any _) fun _ _ => ?_
      refine cbPost_bind (cbPost_any _) fun _ _ => ?_
      exact cbPost_pure hout

theorem withSort_post (p : BlockShape) (s : Handle) :
    cbPost (p.withSortF2 s : AM σ BlockShape) (fun p₁ => p₁.members = p.members ∧ p₁.recs = p.recs) := by
  unfold BlockShape.withSortF2
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  exact cbPost_pure ⟨rfl, rfl⟩

theorem checkBlockInds_src (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool) :
    cbPost (checkBlockIndsF2 mode fe p isRec : AM σ _)
      (fun r => r.2.members = p.members ∧ r.2.recs = p.recs ∧ IndPush fe r.1) := by
  unfold checkBlockIndsF2
  split
  · exact cbPost_fail _ _
  · dsimp only
    refine cbPost_bind (cbPost_any _) ?_
    rintro ⟨cvTa₀, s₀⟩ -
    dsimp only
    refine cbPost_bind (cbPost_any _) fun cvs _ => ?_
    refine cbPost_bind (cbPost_any _) fun _ _ => ?_
    refine cbPost_bind (ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc.withSort_post p s₀) fun p₁ hp₁ => ?_
    refine cbPost_bind (consBlockInds_ind _ _ _ _ _) fun fe₁ h => ?_
    exact cbPost_pure ⟨hp₁.1, hp₁.2, h⟩

/-- **The pass** (the block row's image `checkBlockPassOnceF2`): the shape keeps its members and records, the
formers' view is the caller's with formers consed, and every class's constructors are a member's or entries of
that view. -/
theorem checkBlockPass_src (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool) :
    cbPost (checkBlockPassOnceF2 mode fe p isRec : AM σ BlockPass)
      (fun q => q.p.members = p.members ∧ q.p.recs = p.recs ∧ IndPush fe q.env1 ∧
        ∀ M ∈ q.cls, MSrc (CSrc q.env1 q.p) M) := by
  unfold checkBlockPassOnceF2
  refine cbPost_bind (ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc.checkBlockInds_src mode fe p isRec) ?_
  rintro ⟨fe₁, p₁⟩ h
  dsimp only at h ⊢
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) ?_
  rintro ⟨ctx, holes⟩ -
  dsimp only
  refine cbPost_bind (ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc.checkBlockClasses_post mode fe₁ p₁ ctx.params) ?_
  rintro ⟨rd, ms⟩ hms
  dsimp only at hms ⊢
  refine cbPost_bind (cbPost_any _) ?_
  rintro ⟨outs, pos⟩ -
  dsimp only
  refine cbPost_bind (cbPost_any _) fun seeds _ => ?_
  refine cbPost_bind (cbPost_any _) fun nsF2 _ => ?_
  exact cbPost_pure ⟨h.1, h.2.1, h.2.2, hms⟩

end Layers

/-! ## `checkBlockQ`: the disjunction as a model fact -/

theorem ruleCtorSrc_of_checkBlockQ [I : IndCtx σ] {mode : ConLeche.CheckMode} {fe : EnvV} {block : List CInfoH}
    {p : BlockShape} {s s' : σ} {v : List ProjTableH}
    (hM3 : (ConLecheX86.F2.Prove.F11.Drv.checkBlockQ mode fe block p : AM σ (List ProjTableH)) s = .ok (v, s')) :
    RuleCtorSrc fe p := by
  unfold ConLecheX86.F2.Prove.F11.Drv.checkBlockQ at hM3
  split at hM3
  · exact (cbPost_fail _ (fun _ => False) _ _ _ hM3).elim
  obtain ⟨bt, s1, -, h⟩ := cb_am_bind_ok hM3
  obtain ⟨bf, s2, -, h⟩ := cb_am_bind_ok h
  split at h
  · exact (cbPost_fail _ (fun _ => False) _ _ _ h).elim
  obtain ⟨ms, s3, hr, h⟩ := cb_am_bind_ok h
  obtain ⟨_, s4, -, h⟩ := cb_am_bind_ok h
  obtain ⟨isRec, s5, -, h⟩ := cb_am_bind_ok h
  obtain ⟨q, s6, hp, h⟩ := cb_am_bind_ok h
  obtain ⟨oQ, s7, -, h⟩ := cb_am_bind_ok h
  obtain ⟨Q, s8, -, h⟩ := cb_am_bind_ok h
  obtain ⟨fe₃, s9, ht, -⟩ := cb_am_bind_ok h
  obtain ⟨hmem, hrecs, hpush, hcls⟩ :=
    ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc.checkBlockPass_src mode fe _ isRec s5 q s6 hp
  obtain ⟨s₁, s₂, fe₂b, out, hR, hrules⟩ := ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc.checkBlockTail_rules ht
  have hout := ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc.genRecCheck_src mode
    (consBlockCtors q.p.nP q.p.ctorGroups q.env1) q.p (blockNestedBit q.p q.kinds)
    q.params q.tbl q.rd q.cls block hcls s₁ (fe₂b, out) s₂ hR
  have hshape := cbForall₂_mem_right (ConLecheX86.F2.Prove.F11.Drv.CheckBlock.reduceMembers_shape hr)
  intro rc hrc rl hrl
  have hrc' : rc ∈ q.p.recs := by rw [hrecs]; exact hrc
  obtain ⟨g, hg, c, hc, he⟩ := hrules rc hrc' rl hrl
  rcases hout g hg c hc with ⟨ms', hms', hcm⟩ | ⟨nPc, nF, T, hv⟩
  · rw [hmem] at hms'
    obtain ⟨m, hm, ty, rfl⟩ := hshape ms' hms'
    exact Or.inl ⟨m, hm, c, hcm, he⟩
  · exact Or.inr ⟨c.1, nPc, nF, T, viewEntry_of_indPush hpush hv, he⟩

end ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc
