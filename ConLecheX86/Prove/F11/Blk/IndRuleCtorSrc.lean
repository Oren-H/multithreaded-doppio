import ConLecheX86.Prove.F11.Drv.CheckBlockModel
import ConLecheX86.Prove.F11.Blk.IndInstPremises

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11.Drv.CheckBlock
open ConLecheX86.Prove.F11.Blk.IndInstPremises (ViewEntry RuleCtorSrc)
open ConLecheX86.Prove.F11.Drv (checkBlockQ)

namespace ConLecheX86.Prove.F11.Blk.IndRuleCtorSrc

variable {σ : Type}

/-- `if c then pure () else fail e` answers only when `c`. -/
theorem cbPost_ite_fail {c : Prop} [Decidable c] {e : CheckError} :
    cbPost ((if c then pure () else fail e) : AM σ Unit) (fun _ => c) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact cbPost_pure h
  · rw [ite_eq_right h]; exact cbPost_fail e _

theorem streamRulesShape_nil_nil : (streamRulesShape [] [] : AM σ Unit) = pure () := rfl

theorem streamRulesShape_cons_cons' (r : RecRuleH) (rs : List RecRuleH) (c : CValH × Nat)
    (cs : List (CValH × Nat)) :
    (streamRulesShape (r :: rs) (c :: cs) : AM σ Unit) =
      if (r.ctor == c.1.name && r.nfields == c.2) = true then streamRulesShape rs cs
      else ((fail (.invalid "the recursor 's rule for  is not the generated one's (constructor ,  fields)") :
          AM σ Unit) >>=
        fun _ => streamRulesShape rs cs) := rfl

theorem streamRulesShape_nil_cons (c : CValH × Nat) (cs : List (CValH × Nat)) :
    (streamRulesShape [] (c :: cs) : AM σ Unit) =
      fail (.invalid "the recursor  carries  more or fewer rules than the generated one ( unmatched)") := rfl

theorem streamRulesShape_cons_nil (r : RecRuleH) (rs : List RecRuleH) :
    (streamRulesShape (r :: rs) [] : AM σ Unit) =
      fail (.invalid "the recursor  carries  more or fewer rules than the generated one ( unmatched)") := rfl

/-- **The rules' shape**: every rule's constructor is the name of an entry of the class. -/
theorem streamRulesShape_post :
    ∀ (rs : List RecRuleH) (cs : List (CValH × Nat)),
      cbPost (streamRulesShape rs cs : AM σ Unit) (fun _ => ∀ r ∈ rs, ∃ c ∈ cs, r.ctor = c.1.name)
  | [], [] => by
    rw [streamRulesShape_nil_nil]
    exact cbPost_pure (fun r hr => nomatch hr)
  | [], c :: cs => by
    rw [streamRulesShape_nil_cons]
    exact cbPost_fail _ _
  | r :: rs, [] => by
    rw [streamRulesShape_cons_nil]
    exact cbPost_fail _ _
  | r :: rs, c :: cs => by
    rw [streamRulesShape_cons_cons']
    by_cases hb : (r.ctor == c.1.name && r.nfields == c.2) = true
    · rw [ite_eq_left hb]
      refine cbPost_mono (streamRulesShape_post rs cs) fun _ ih => ?_
      intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · simp only [Bool.and_eq_true, beq_iff_eq] at hb
        exact ⟨c, List.mem_cons_self .., hb.1⟩
      · obtain ⟨c', hc', he⟩ := ih r' hr'
        exact ⟨c', List.mem_cons_of_mem _ hc', he⟩
    · rw [ite_eq_right hb]
      exact cbPost_fail_bind _ _ _

/-- **One record against its generated entry**: its rules name constructors of the entry's class. -/
theorem streamRecCheck_post [IndCtx σ] (mode : ConLeche.CheckMode) (fe : EnvV) (rc : RecShape)
    (g : CValH × TargetMajor × List Handle) :
    cbPost (streamRecCheck mode fe rc g : AM σ Unit)
      (fun _ => ∀ r ∈ rc.rules, ∃ c ∈ g.2.1.ctors, r.ctor = c.1.name) := by
  intro s a s' h
  obtain ⟨u, s₁, h1, -⟩ := cb_am_bind_ok (x := streamRulesShape rc.rules g.2.1.ctors) h
  exact streamRulesShape_post rc.rules g.2.1.ctors s u s₁ h1

theorem streamRecsCheck_cons_cons [IndCtx σ] (mode : ConLeche.CheckMode) (fe : EnvV) (rc : RecShape) (rcs : List RecShape)
    (g : CValH × TargetMajor × List Handle) (gs : List (CValH × TargetMajor × List Handle)) :
    (streamRecsCheck mode fe (rc :: rcs) (g :: gs) : AM σ Unit) = (do
      streamRecCheck mode fe rc g
      streamRecsCheck mode fe rcs gs) := rfl

theorem streamRecsCheck_cons_nil [IndCtx σ] (mode : ConLeche.CheckMode) (fe : EnvV) (rc : RecShape) (rcs : List RecShape) :
    (streamRecsCheck mode fe (rc :: rcs) [] : AM σ Unit) =
      fail (.internal "stored recursors: the generated family is not the records'") := rfl

/-- The property every record of `recs` gets from the stream check against `out`. -/
def RulesNamed (recs : List RecShape) (out : List (CValH × TargetMajor × List Handle)) : Prop :=
  ∀ rc ∈ recs, ∃ g ∈ out, ∀ r ∈ rc.rules, ∃ c ∈ g.2.1.ctors, r.ctor = c.1.name

/-- **The block's records against the generated family**, record by record. -/
theorem streamRecsCheck_post [IndCtx σ] (mode : ConLeche.CheckMode) (fe : EnvV) :
    ∀ (recs : List RecShape) (out : List (CValH × TargetMajor × List Handle)),
      cbPost (streamRecsCheck mode fe recs out : AM σ Unit) (fun _ => RulesNamed recs out)
  | [], _ => fun _ _ _ _ rc hrc => nomatch hrc
  | rc :: rcs, [] => by
    rw [streamRecsCheck_cons_nil]
    exact cbPost_fail _ _
  | rc :: rcs, g :: gs => by
    rw [streamRecsCheck_cons_cons]
    refine cbPost_bind (streamRecCheck_post mode fe rc g) fun _ h1 => ?_
    refine cbPost_mono (streamRecsCheck_post mode fe rcs gs) fun _ ih => ?_
    intro rc' hrc'
    rcases List.mem_cons.mp hrc' with rfl | hrc'
    · exact ⟨g, List.mem_cons_self .., h1⟩
    · obtain ⟨g', hg', hr⟩ := ih rc' hrc'
      exact ⟨g', List.mem_cons_of_mem _ hg', hr⟩

/-- Against `ruleOutAll out` (no constructor in any class): the records carry no rule. -/
theorem rulesNamed_ruleOutAll {recs : List RecShape} {out : List (CValH × TargetMajor × List Handle)}
    (h : RulesNamed recs (ruleOutAll out)) : ∀ rc ∈ recs, rc.rules = [] := by
  intro rc hrc
  obtain ⟨g, hg, hr⟩ := h rc hrc
  simp only [ruleOutAll, List.mem_map] at hg
  obtain ⟨g0, -, rfl⟩ := hg
  cases hrl : rc.rules with
  | nil => rfl
  | cons r rs =>
    obtain ⟨c, hc, -⟩ := hr r (by rw [hrl]; exact List.mem_cons_self ..)
    exact nomatch hc

/-- **The tail's stream check**: at a successful `checkBlockTail`, its `checkBlockRec` run answers a generated
family `out` such that every rule of every record of `q.p.recs` names a constructor of the class of some entry of
`out` (at a block whose recursors carry no rules, the records carry none: `ruleOutAll`). -/
theorem checkBlockTail_rules [IndCtx σ] {mode : ConLeche.CheckMode} {block : List CInfoH} {q : BlockPass}
    {Q : List ProjTableH} {s s' : σ} {fe₃ : EnvV} (h : checkBlockTail mode block q Q s = .ok (fe₃, s')) :
    ∃ (s₁ s₂ : σ) (fe₂b : EnvV) (out : List (CValH × TargetMajor × List Handle)),
      checkBlockRec mode (consBlockCtors q.p.nP q.p.ctorGroups q.env1) q.p (blockNestedBit q.p q.kinds) q.params
        q.tbl q.rd q.cls block s₁ = .ok ((fe₂b, out), s₂) ∧
      ∀ rc ∈ q.p.recs, ∀ r ∈ rc.rules, ∃ g ∈ out, ∃ c ∈ g.2.1.ctors, r.ctor = c.1.name := by
  unfold checkBlockTail at h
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
  · have hn := rulesNamed_ruleOutAll (streamRecsCheck_post mode _ _ _ s7 _ s8 hS)
    intro rc hrc r hr
    rw [hn rc hrc] at hr
    exact nomatch hr
  · have hn := streamRecsCheck_post mode _ _ _ s7 _ s8 hS
    intro rc hrc r hr
    obtain ⟨g, hg, hrs⟩ := hn rc hrc
    obtain ⟨c, hc, he⟩ := hrs r hr
    exact ⟨g, hg, c, hc, he⟩

/-! ## Where a class's constructors come from -/

/-- **A class's constructor entry, its source**: in the constructor list of a member of `p`, or a constructor
entry of the view `fe` (an outside inductive's, `nestContainer`). -/
def CSrc (fe : EnvV) (p : BlockShape) (c : CValH × Nat) : Prop :=
  (∃ ms ∈ p.members, c ∈ ms.ctors) ∨ ∃ nPc nF T, ViewEntry fe (.ctorInfo c.1 nPc nF T)

/-- Every constructor entry of the class `M` satisfies `P`. -/
def MSrc (P : CValH × Nat → Prop) (M : TargetMajor) : Prop := ∀ c ∈ M.ctors, P c

section Layers

variable [IndCtx σ]

omit [IndCtx σ] in
theorem unwrapOr_post {α : Type} {o : Option α} {e : CheckError} :
    cbPost (unwrapOr o e : AM σ α) (fun a => o = some a) := by
  cases o with
  | some a => exact cbPost_pure rfl
  | none => exact cbPost_fail e _

/-- A lookup of the view answers an entry of the view (at every store). -/
theorem findV_viewEntry {st : Store} {fe : EnvV} {n : Handle} {ci : CInfoH} (h : fe.findV st n = some ci) :
    ViewEntry fe ci := by
  have e1 : fe.findV st n = match fe.ovl.find? (fun c => c.cv.name == n) with
      | some c => some c
      | none => fe.base.findH st n := rfl
  rw [e1] at h
  cases ho : fe.ovl.find? (fun c => c.cv.name == n) with
  | some c =>
    rw [ho] at h
    cases h
    exact Or.inl (List.mem_of_find?_eq_some ho)
  | none =>
    rw [ho] at h
    have e2 : fe.base.findH st n = match st.declOf n with
        | i + 1 => fe.base.consts[i]?
        | 0 => none := rfl
    rw [e2] at h
    cases hd : st.declOf n with
    | zero => rw [hd] at h; exact nomatch h
    | succ i => rw [hd] at h; exact Or.inr ⟨i, h⟩

theorem find?_post (fe : EnvV) (n : Handle) :
    cbPost (fe.find? n : AM σ (Option CInfoH)) (fun o => ∀ ci, o = some ci → ViewEntry fe ci) := by
  intro s o s' h
  have e : (fe.find? n : AM σ (Option CInfoH)) s = .ok (fe.findV (IndCtx.store s) n, s) := rfl
  rw [e] at h
  cases h
  intro ci hci
  exact findV_viewEntry hci

omit [IndCtx σ] in
theorem filterMapM_post {α β : Type} (f : α → AM σ (Option β)) (P : β → Prop)
    (hf : ∀ a, cbPost (f a) (fun o => ∀ b, o = some b → P b)) :
    ∀ l : List α, cbPost (l.filterMapM f) (fun bs => ∀ b ∈ bs, P b)
  | [] => by rw [List.filterMapM_nil]; exact cbPost_pure (fun _ h => nomatch h)
  | a :: l => by
    rw [List.filterMapM_cons]
    refine cbPost_bind (hf a) fun o ho => ?_
    split
    · exact filterMapM_post f P hf l
    · rename_i b
      refine cbPost_bind (filterMapM_post f P hf l) fun bs hbs => cbPost_pure ?_
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ho _ rfl
      · exact hbs x hx

theorem nestCtorEntry_post (C : Handle) (ci : CInfoH) :
    cbPost (nestCtorEntry C ci : AM σ (Option (CValH × Nat × Nat)))
      (fun o => ∀ y, o = some y → ∃ T, ci = .ctorInfo y.1 y.2.1 y.2.2 T) := by
  unfold nestCtorEntry
  split
  · rename_i cv nPc nF T
    refine cbPost_bind (cbPost_any _) fun oq _ => ?_
    cases oq with
    | none => exact cbPost_pure (fun _ h => nomatch h)
    | some q =>
      dsimp only
      refine cbPost_bind (cbPost_any _) fun hd _ => ?_
      refine cbPost_bind (cbPost_any _) fun tg _ => ?_
      split
      · refine cbPost_bind (cbPost_any _) fun ov _ => ?_
        cases ov with
        | none => exact cbPost_fail _ _
        | some nu =>
          dsimp only
          split
          · exact cbPost_pure (fun y hy => by cases hy; exact ⟨T, rfl⟩)
          · exact cbPost_pure (fun _ h => nomatch h)
      · exact cbPost_pure (fun _ h => nomatch h)
  · exact cbPost_pure (fun _ h => nomatch h)

/-- **An outside inductive's constructors** (`nestContainer`, `targetCtorsOf`): constructor entries of the view. -/
theorem nestContainer_post (fe : EnvV) (C : Handle) :
    cbPost (nestContainer fe C : AM σ (Option (Nat × List (CValH × Nat))))
      (fun o => ∀ nPc ctors, o = some (nPc, ctors) → ∀ c ∈ ctors, ∃ nPc' nF T, ViewEntry fe (.ctorInfo c.1 nPc' nF T)) := by
  unfold nestContainer
  refine cbPost_bind (find?_post fe C) fun o _ => ?_
  split
  · rename_i cvI caps _
    refine cbPost_bind (filterMapM_post _ (fun y : CValH × Nat × Nat => ∃ nPc' nF T, ViewEntry fe (.ctorInfo y.1 nPc' nF T))
      ?_ caps.ctors) fun cs hcs => ?_
    · intro n
      refine cbPost_bind (find?_post fe n) fun oc hoc => ?_
      split
      · rename_i ci
        refine cbPost_mono (nestCtorEntry_post C ci) fun o ho y hy => ?_
        obtain ⟨T, rfl⟩ := ho y hy
        exact ⟨y.2.1, y.2.2, T, hoc _ rfl⟩
      · exact cbPost_pure (fun _ h => nomatch h)
    · split
      · exact cbPost_pure (fun nPc ctors h c hc => by cases h; exact nomatch hc)
      · refine cbPost_pure (fun nPc ctors h c hc => ?_)
        cases h
        simp only [List.mem_map] at hc
        obtain ⟨y, hy, rfl⟩ := hc
        exact hcs y hy
  · exact cbPost_pure (fun _ _ h => nomatch h)

theorem targetCtorsOf_post (fe : EnvV) (I : Handle) :
    cbPost (targetCtorsOf fe I : AM σ (Option (Nat × List (CValH × Nat))))
      (fun o => ∀ nPc ctors, o = some (nPc, ctors) → ∀ c ∈ ctors, ∃ nPc' nF T, ViewEntry fe (.ctorInfo c.1 nPc' nF T)) :=
  nestContainer_post fe I

/-- **A recursor's major, resolved** (`targetMajorOf`): its class's constructors are a member's, or constructor
entries of the view. -/
theorem targetMajorOf_post (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (pfvs fvs : List Handle)
    (mty : Handle) :
    cbPost (targetMajorOf mode fe p pfvs fvs mty : AM σ TargetMajor) (MSrc (CSrc fe p)) := by
  unfold targetMajorOf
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
      cbPost (classMajors mode fe p pfvs keys : AM σ (List TargetMajor)) (fun ms => ∀ M ∈ ms, MSrc (CSrc fe p) M)
  | [] => by unfold classMajors; exact cbPost_pure (fun _ h => nomatch h)
  | k :: keys => by
    unfold classMajors
    refine cbPost_bind (cbPost_any _) fun _ _ => ?_
    refine cbPost_bind (cbPost_any _) fun _ _ => ?_
    refine cbPost_bind (targetMajorOf_post mode fe p pfvs pfvs _) fun m hm => ?_
    refine cbPost_bind (cbPost_any _) fun _ _ => ?_
    refine cbPost_bind (classMajors_post mode fe p pfvs keys) fun ms hms => cbPost_pure ?_
    intro M hM
    rcases List.mem_cons.1 hM with rfl | hM
    · exact hm
    · exact hms M hM

/-- **The block's classes** (`checkBlockClasses`): each from `targetMajorOf`. -/
theorem checkBlockClasses_post (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (params : List Handle) :
    cbPost (checkBlockClasses mode fe p params : AM σ (ClassRead × List TargetMajor))
      (fun v => ∀ M ∈ v.2, MSrc (CSrc fe p) M) := by
  unfold checkBlockClasses
  refine cbPost_bind (cbPost_any _) fun o _ => ?_
  rcases o with _ | rd
  · exact cbPost_fail _ _
  · refine cbPost_bind (cbPost_any _) fun keys _ => ?_
    refine cbPost_bind (classMajors_post mode fe p params keys) fun ms hms => ?_
    split
    · exact cbPost_pure hms
    · exact cbPost_fail _ _

/-! ## The generated family keeps the classes' constructors -/

theorem targetMajorDefault_post : cbPost (targetMajorDefault : AM σ TargetMajor) (fun M => M.ctors = []) := by
  unfold targetMajorDefault
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  exact cbPost_pure rfl

theorem targetMajorAt_post {P : CValH × Nat → Prop} {ms : List TargetMajor} (hms : ∀ M ∈ ms, MSrc P M) (c : Nat) :
    cbPost (targetMajorAt ms c : AM σ TargetMajor) (MSrc P) := by
  unfold targetMajorAt
  split
  · rename_i m hm
    exact cbPost_pure (hms m (List.mem_of_getElem? hm))
  · exact cbPost_mono targetMajorDefault_post fun M h x hx => by rw [h] at hx; exact nomatch hx

theorem classRecsRulesOk_post (mode : ConLeche.CheckMode) (feR : EnvV) (pushed : List Handle) (g : ClassGen)
    (recCls : List Nat) (cvGs : List CValH) {P : CValH × Nat → Prop} (hcls : ∀ M ∈ g.cls, MSrc P M) :
    ∀ (cvs : List CValH) (cs : List Nat),
      cbPost (classRecsRulesOk mode feR pushed g recCls cvGs cvs cs : AM σ _) (fun out => ∀ x ∈ out, MSrc P x.2.1)
  | [], _ => by
    unfold classRecsRulesOk
    exact cbPost_pure (fun _ h => nomatch h)
  | _ :: _, [] => by
    unfold classRecsRulesOk
    exact cbPost_pure (fun _ h => nomatch h)
  | cvG :: cvs, c :: cs => by
    unfold classRecsRulesOk
    dsimp only
    refine cbPost_bind (cbPost_any _) fun rhss _ => ?_
    refine cbPost_bind (targetMajorAt_post hcls c) fun m hm => ?_
    refine cbPost_bind (classRecsRulesOk_post mode feR pushed g recCls cvGs hcls cvs cs) fun rest hrest => cbPost_pure ?_
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hm
    · exact hrest x hx

theorem classesNfs_post (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (formerTys : List Handle)
    (tbl : List NestCtorNf) {P : CValH × Nat → Prop} :
    ∀ ms : List TargetMajor, (∀ M ∈ ms, MSrc P M) →
      cbPost (classesNfs mode fe p formerTys tbl ms : AM σ (List TargetMajor)) (fun ms2 => ∀ M ∈ ms2, MSrc P M)
  | [], _ => by
    unfold classesNfs
    exact cbPost_pure (fun _ h => nomatch h)
  | m :: ms, hms => by
    unfold classesNfs
    refine cbPost_bind (cbPost_any _) fun es _ => ?_
    refine cbPost_bind (classesNfs_post mode fe p formerTys tbl ms (fun M hM => hms M (List.mem_cons_of_mem _ hM)))
      fun rest hrest => cbPost_pure ?_
    intro M hM
    rcases List.mem_cons.1 hM with rfl | hM
    · exact hms m (List.mem_cons_self ..)
    · exact hrest M hM

/-- **The generated family** (`genRecCheck`): every entry's class keeps the constructors of one of the classes
`ms` it was given (`classesNfs` changes only `nfs`; `targetMajorAt` answers one of them or the empty default). -/
theorem genRecCheck_src (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (nestedBit : Bool)
    (params : List Handle) (tbl : List NestCtorNf) (rd : ClassRead) (ms : List TargetMajor)
    (block : List CInfoH) {P : CValH × Nat → Prop} (hms : ∀ M ∈ ms, MSrc P M) :
    cbPost (genRecCheck mode fe p nestedBit params tbl rd ms block : AM σ _)
      (fun r => ∀ x ∈ r.2, MSrc P x.2.1) := by
  unfold genRecCheck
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
    refine cbPost_bind (classesNfs_post mode fe p _ tbl ms hms) fun ms2 hms2 => ?_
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
      refine cbPost_bind (classRecsRulesOk_post mode feR _ _ rd.recCls cvGs hms2 cvGs rd.recCls) fun out hout => ?_
      refine cbPost_bind (cbPost_any _) fun _ _ => ?_
      refine cbPost_bind (cbPost_any _) fun _ _ => ?_
      exact cbPost_pure hout

/-! ## The pass -/

/-- `fe'` is `fe` with type formers (and nothing else) consed in front of its overlay. -/
def IndPush (fe fe' : EnvV) : Prop :=
  ∃ o : List CInfoH, (∀ c ∈ o, ∃ cv caps, c = .indInfo cv caps) ∧ fe' = { fe with ovl := o ++ fe.ovl }

theorem IndPush.refl (fe : EnvV) : IndPush fe fe := ⟨[], (fun _ h => nomatch h), by cases fe; rfl⟩

theorem IndPush.trans {a b c : EnvV} (h1 : IndPush a b) (h2 : IndPush b c) : IndPush a c := by
  obtain ⟨o1, h1o, rfl⟩ := h1
  obtain ⟨o2, h2o, rfl⟩ := h2
  refine ⟨o2 ++ o1, fun x hx => ?_, by simp only [List.append_assoc]⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact h2o x hx
  · exact h1o x hx

theorem consBlockInds_ind (p₁ : BlockShape) (isRec : Bool) :
    ∀ (cvs : List CValH) (i : Nat) (fe : EnvV), cbPost (consBlockInds p₁ isRec cvs i fe : AM σ EnvV) (IndPush fe)
  | [], i, fe => by
    rw [consBlockInds]
    exact cbPost_pure (IndPush.refl fe)
  | cv :: rest, i, fe => by
    rw [consBlockInds]
    refine cbPost_bind (cbPost_any _) fun caps _ => ?_
    refine cbPost_bind (cbPost_any _) fun _ _ => ?_
    refine cbPost_mono (consBlockInds_ind p₁ isRec rest (i + 1) _) fun fe' h => ?_
    refine IndPush.trans ⟨[.indInfo cv caps], (fun x hx => ?_), rfl⟩ h
    rcases List.mem_singleton.1 hx with rfl
    exact ⟨cv, caps, rfl⟩

theorem withSort_post (p : BlockShape) (s : Handle) :
    cbPost (p.withSort s : AM σ BlockShape) (fun p₁ => p₁.members = p.members ∧ p₁.recs = p.recs) := by
  unfold BlockShape.withSort
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  exact cbPost_pure ⟨rfl, rfl⟩

theorem checkBlockInds_src (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool) :
    cbPost (checkBlockInds mode fe p isRec : AM σ _)
      (fun r => r.2.members = p.members ∧ r.2.recs = p.recs ∧ IndPush fe r.1) := by
  unfold checkBlockInds
  split
  · exact cbPost_fail _ _
  · dsimp only
    refine cbPost_bind (cbPost_any _) ?_
    rintro ⟨cvTa₀, s₀⟩ -
    dsimp only
    refine cbPost_bind (cbPost_any _) fun cvs _ => ?_
    refine cbPost_bind (cbPost_any _) fun _ _ => ?_
    refine cbPost_bind (withSort_post p s₀) fun p₁ hp₁ => ?_
    refine cbPost_bind (consBlockInds_ind _ _ _ _ _) fun fe₁ h => ?_
    exact cbPost_pure ⟨hp₁.1, hp₁.2, h⟩

/-- **The pass** (`checkBlockPass`): the shape keeps its members and records, the formers' view is the caller's
with formers consed, and every class's constructors are a member's or entries of that view. -/
theorem checkBlockPass_src (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool) :
    cbPost (checkBlockPass mode fe p isRec : AM σ BlockPass)
      (fun q => q.p.members = p.members ∧ q.p.recs = p.recs ∧ IndPush fe q.env1 ∧
        ∀ M ∈ q.cls, MSrc (CSrc q.env1 q.p) M) := by
  unfold checkBlockPass
  refine cbPost_bind (checkBlockInds_src mode fe p isRec) ?_
  rintro ⟨fe₁, p₁⟩ h
  dsimp only at h ⊢
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) ?_
  rintro ⟨ctx, holes⟩ -
  dsimp only
  refine cbPost_bind (checkBlockClasses_post mode fe₁ p₁ ctx.params) ?_
  rintro ⟨rd, ms⟩ hms
  dsimp only at hms ⊢
  refine cbPost_bind (cbPost_any _) ?_
  rintro ⟨outs, pos⟩ -
  dsimp only
  refine cbPost_bind (cbPost_any _) fun seeds _ => ?_
  refine cbPost_bind (cbPost_any _) fun ns _ => ?_
  exact cbPost_pure ⟨h.1, h.2.1, h.2.2, hms⟩

end Layers

/-! ## `checkBlockQ`: the disjunction as a model fact -/

theorem cbForall₂_mem_right {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : cbForall₂ R as bs) :
    ∀ b ∈ bs, ∃ a ∈ as, R a b := by
  induction h with
  | nil => intro b hb; exact nomatch hb
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, hr⟩ := ih b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- A constructor entry of a view with formers consed is an entry of the view before. -/
theorem viewEntry_of_indPush {fe fe' : EnvV} (h : IndPush fe fe') {cv : CValH} {nPc nF : Nat} {T : Handle}
    (hv : ViewEntry fe' (.ctorInfo cv nPc nF T)) : ViewEntry fe (.ctorInfo cv nPc nF T) := by
  obtain ⟨o, ho, rfl⟩ := h
  rcases hv with hm | hk
  · rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨_, _, he⟩ := ho _ hm
      cases he
    · exact Or.inl hm
  · exact Or.inr hk

/-- **`RuleCtorSrc` from `ib_check_block`'s model answer**: at a successful `checkBlockQ mode fe block p`, every
rule of every recursor record of `p` names a constructor of a member of `p`, or a constructor entry of the view
`fe` (the stream check's `streamRulesShape` against the generated family, whose classes are `targetMajorOf`'s). -/
theorem ruleCtorSrc_of_checkBlockQ [I : IndCtx σ] {mode : ConLeche.CheckMode} {fe : EnvV} {block : List CInfoH}
    {p : BlockShape} {s s' : σ} {v : List ProjTableH} (hM3 : checkBlockQ mode fe block p s = .ok (v, s')) :
    RuleCtorSrc fe p := by
  unfold checkBlockQ at hM3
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
  obtain ⟨hmem, hrecs, hpush, hcls⟩ := checkBlockPass_src mode fe _ isRec s5 q s6 hp
  obtain ⟨s₁, s₂, fe₂b, out, hR, hrules⟩ := checkBlockTail_rules ht
  have hout := genRecCheck_src mode (consBlockCtors q.p.nP q.p.ctorGroups q.env1) q.p (blockNestedBit q.p q.kinds)
    q.params q.tbl q.rd q.cls block hcls s₁ (fe₂b, out) s₂ hR
  have hshape := cbForall₂_mem_right (reduceMembers_shape hr)
  intro rc hrc rl hrl
  have hrc' : rc ∈ q.p.recs := by rw [hrecs]; exact hrc
  obtain ⟨g, hg, c, hc, he⟩ := hrules rc hrc' rl hrl
  rcases hout g hg c hc with ⟨ms', hms', hcm⟩ | ⟨nPc, nF, T, hv⟩
  · rw [hmem] at hms'
    obtain ⟨m, hm, ty, rfl⟩ := hshape ms' hms'
    exact Or.inl ⟨m, hm, c, hcm, he⟩
  · exact Or.inr ⟨c.1, nPc, nF, T, viewEntry_of_indPush hpush hv, he⟩

end ConLecheX86.Prove.F11.Blk.IndRuleCtorSrc
