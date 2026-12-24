import ConLecheX86.Prove.F11.Drv.CheckBlockModel
import ConLecheX86.Prove.F11.Blk.IndInstPremises

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11.Drv.CheckBlock
open ConLecheX86.Prove.F11.Blk.IndInstPremises (ViewEntry RuleCtorSrc)
open ConLecheX86.Prove.F11.Drv (checkBlockQ)

namespace ConLecheX86.Prove.F11.Blk.IndRuleCtorSrc

variable {σ : Type}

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

/-- The property every record of `recs` gets from the stream check against `out`. -/
def RulesNamed (recs : List RecShape) (out : List (CValH × TargetMajor × List Handle)) : Prop :=
  ∀ rc ∈ recs, ∃ g ∈ out, ∀ r ∈ rc.rules, ∃ c ∈ g.2.1.ctors, r.ctor = c.1.name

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

/-! ## The generated family keeps the classes' constructors -/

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

end ConLecheX86.Prove.F11.Blk.IndRuleCtorSrc
