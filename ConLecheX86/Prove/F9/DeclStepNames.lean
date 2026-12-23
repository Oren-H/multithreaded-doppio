-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.M4a.Real
import ConLecheX86.Prove.F9.IfaceWhole
import ConLecheX86.Prove.F11.Drv.BlockConstNames
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.Prove.F11.Blk.RecsCv202

open Kraken.X64

namespace ConLecheX86.Prove.Cap16.Names

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.Blk.ReadBlockLps (bind_ok pure_ok pure_err_ne)

/-! ## The relation: a step adds no name outside `ns` -/

section Rel

variable {C : CoreI}

/-- **What a step may add**: every record of the new table is a record of the old table at the same place, or
its name is one of `ns`. -/
def NamesIn (ns : List Handle) (σ σ' : DS C) : Prop :=
  ∀ (k : Nat) (c : CInfoH), σ'.env.consts[k]? = some c → σ.env.consts[k]? = some c ∨ c.cv.name ∈ ns

theorem NamesIn.of_consts_eq {ns : List Handle} {σ σ' : DS C} (h : σ'.env.consts = σ.env.consts) :
    NamesIn ns σ σ' := fun _ c hc => Or.inl (by rw [← h]; exact hc)

theorem NamesIn.of_env_eq {ns : List Handle} {σ σ' : DS C} (h : σ'.env = σ.env) : NamesIn ns σ σ' :=
  NamesIn.of_consts_eq (by rw [h])

theorem NamesIn.trans {ns : List Handle} {σ σ₁ σ₂ : DS C} (h1 : NamesIn ns σ σ₁) (h2 : NamesIn ns σ₁ σ₂) :
    NamesIn ns σ σ₂ := by
  intro k c hc
  rcases h2 k c hc with hk | hn
  · exact h1 k c hk
  · exact Or.inr hn

theorem NamesIn.mono {ns ms : List Handle} {σ σ' : DS C} (h : NamesIn ns σ σ')
    (hsub : ∀ n ∈ ns, n ∈ ms) : NamesIn ms σ σ' := by
  intro k c hc
  rcases h k c hc with hk | hn
  · exact Or.inl hk
  · exact Or.inr (hsub _ hn)

end Rel

/-! ## The writers of the table -/

section Writers

variable {C : CoreI} {K : ColdI C}

theorem liftC_env {α : Type} {m : WM C.CS α} {σ σ' : DS C} {a : α} (h : liftC C m σ = .ok (a, σ')) :
    σ'.env = σ.env := by
  unfold liftC at h
  split at h
  · cases h; rfl
  · cases h

theorem pinC_env {m : WM C.CS Pins.PinSt} {σ σ' : DS C} (h : pinC C m σ = .ok ((), σ')) :
    σ'.env = σ.env := by
  unfold pinC at h
  split at h
  · cases h; rfl
  · cases h

/-- **One install**: the table grows by exactly that record. -/
theorem installH_consts {c : CInfoH} {σ σ' : DS C} (h : installH C c σ = .ok ((), σ')) :
    σ'.env.consts = σ.env.consts.push c := by
  simp only [installH, Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  rfl

theorem installH_names {c : CInfoH} {ns : List Handle} {σ σ' : DS C} (h : installH C c σ = .ok ((), σ'))
    (hn : c.cv.name ∈ ns) : NamesIn ns σ σ' := by
  intro k c0 hc0
  rw [installH_consts h, Array.getElem?_push] at hc0
  split at hc0
  · obtain rfl := Option.some.inj hc0
    exact Or.inr hn
  · exact Or.inl hc0

theorem installBasisH_names {c : CInfoH} {ns : List Handle} {σ σ' : DS C}
    (h : installBasisH C c σ = .ok ((), σ')) (hn : c.cv.name ∈ ns) : NamesIn ns σ σ' := by
  unfold installBasisH at h
  split at h
  · cases h
  · exact installH_names h hn

theorem checkConstantValM_env {cv : CValH} {a b c : Bool} {σ σ' : DS C}
    (h : checkConstantValM C K cv a b c σ = .ok ((), σ')) : σ'.env = σ.env := by
  unfold checkConstantValM at h
  exact liftC_env h

theorem valueM_env {cv : CValH} {v : Handle} {σ σ' : DS C} (h : valueM C K cv v σ = .ok ((), σ')) :
    σ'.env = σ.env := by
  unfold valueM at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

theorem propM_env {cv : CValH} {σ σ' : DS C} (h : propM C cv σ = .ok ((), σ')) : σ'.env = σ.env := by
  unfold propM at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

end Writers

section Quot

/-- `ConstantVal.atLps` renames the level parameters only. -/
theorem atLpsV_name (v : ConstantVal) (ps : List Name) : (v.atLps ps).name = v.name := rfl

/-- `ConstantInfo.atLps` renames the level parameters only. -/
theorem atLpsI_name (ci : ConstantInfo) (ps : List Name) : (ci.atLps ps).name = ci.name := by
  cases ci <;> rfl

theorem quotAtH_name {st st1 : Store} {q : QuotKind} {cv : CValH} {c : CInfoH} (hw : st.WF)
    (hhit : quotPinHitH st q cv = some true) (hq : quotAtH st q cv = some (c, st1)) :
    c.cv.name = cv.name := by
  simp only [quotAtH, ConLecheX86.Link.obind_eq_some] at hq
  obtain ⟨b, hb, ps, -, hi⟩ := hq
  obtain ⟨hw1, hx, hdec⟩ := ConLecheX86.Link.internCIT_spec hw hi
  have hd : st1.decodeN c.cv.name = some (quotPinOf b q).name := by
    have hn0 := ConLecheX86.Link.NatPins.decCI_name hdec
    rwa [atLpsI_name] at hn0
  simp only [quotPinHitH, quotPinHitAtH, ConLecheX86.Link.obind_eq_some] at hhit
  obtain ⟨b', hb', n, hn, ps', -, hpure⟩ := hhit
  have hbb : b' = b := Option.some.inj (hb'.symm.trans hb)
  subst hbb
  have hbe : beqPH st n ps' cv.type ((quotPinOf b' q).toConstantVal.atLps ps') = true := by
    simp only [Option.pure_def, Option.some.injEq, Bool.and_eq_true] at hpure
    exact hpure.2
  have hnm : n = (quotPinOf b' q).name := by
    simp only [beqPH, Bool.and_eq_true, beq_iff_eq, atLpsV_name] at hbe
    exact hbe.1.1
  have hd2 : st1.decodeN cv.name = some (quotPinOf b' q).name := by
    rw [← hnm]
    exact ConLecheX86.Link.decodeN_ext hx hn
  exact ConLecheX86.Link.decodeN_inj hw1 hd hd2

end Quot

/-! ## The split is read off the block's own records -/

section Split

/-- Every closing recursor tuple carries a record of the list. -/
theorem splitRecs_cv : ∀ (l : List CInfoH) {rs : List (CValH × Nat × Nat × Bool × List RecRuleH)},
    Ind.blockSplitRecs l = some rs → ∀ r ∈ rs, ∃ c ∈ l, c.cv = r.1 := by
  intro l
  induction l with
  | nil =>
    intro rs h r hr
    simp only [Ind.blockSplitRecs, Option.some.injEq] at h
    subst h
    simp at hr
  | cons c rest ih =>
    intro rs h r hr
    cases c with
    | recInfo cvR mI rP isK rules =>
      rcases hrest : Ind.blockSplitRecs rest with _ | rs'
      · simp [Ind.blockSplitRecs, hrest] at h
      · simp only [Ind.blockSplitRecs, hrest, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.1 hr with rfl | hr'
        · exact ⟨.recInfo cvR mI rP isK rules, by simp, rfl⟩
        · obtain ⟨c', hc', hcv⟩ := ih hrest r hr'
          exact ⟨c', by simp [hc'], hcv⟩
    | axiomInfo v => simp [Ind.blockSplitRecs] at h
    | defnInfo v val hint => simp [Ind.blockSplitRecs] at h
    | thmInfo v => simp [Ind.blockSplitRecs] at h
    | indInfo v caps => simp [Ind.blockSplitRecs] at h
    | ctorInfo v nP nF T => simp [Ind.blockSplitRecs] at h

/-- Every constructor and recursor tuple carries a record of the list. -/
theorem splitCtors_cv : ∀ (l : List CInfoH) {cs : List (CValH × Nat × Nat)}
    {rs : List (CValH × Nat × Nat × Bool × List RecRuleH)},
    Ind.blockSplitCtors l = some (cs, rs) →
      (∀ c0 ∈ cs, ∃ c ∈ l, c.cv = c0.1) ∧ (∀ r ∈ rs, ∃ c ∈ l, c.cv = r.1) := by
  intro l
  induction l with
  | nil =>
    intro cs rs h
    simp only [Ind.blockSplitCtors, Ind.blockSplitRecs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, by simp⟩
  | cons c rest ih =>
    intro cs rs h
    cases c with
    | ctorInfo v nP nF T =>
      rcases hrest : Ind.blockSplitCtors rest with _ | ⟨q1, q2⟩
      · simp [Ind.blockSplitCtors, hrest] at h
      · simp only [Ind.blockSplitCtors, hrest, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hc, hr⟩ := ih hrest
        refine ⟨?_, ?_⟩
        · intro c0 hc0
          rcases List.mem_cons.1 hc0 with rfl | hc0'
          · exact ⟨.ctorInfo v nP nF T, by simp, rfl⟩
          · obtain ⟨c', hc', hcv⟩ := hc c0 hc0'
            exact ⟨c', by simp [hc'], hcv⟩
        · intro r hr0
          obtain ⟨c', hc', hcv⟩ := hr r hr0
          exact ⟨c', by simp [hc'], hcv⟩
    | axiomInfo v =>
      rcases hrec : Ind.blockSplitRecs (CInfoH.axiomInfo v :: rest) with _ | rs'
      · simp [Ind.blockSplitCtors, hrec] at h
      · simp only [Ind.blockSplitCtors, hrec, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp, splitRecs_cv _ hrec⟩
    | defnInfo v val hint =>
      rcases hrec : Ind.blockSplitRecs (CInfoH.defnInfo v val hint :: rest) with _ | rs'
      · simp [Ind.blockSplitCtors, hrec] at h
      · simp only [Ind.blockSplitCtors, hrec, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp, splitRecs_cv _ hrec⟩
    | thmInfo v =>
      rcases hrec : Ind.blockSplitRecs (CInfoH.thmInfo v :: rest) with _ | rs'
      · simp [Ind.blockSplitCtors, hrec] at h
      · simp only [Ind.blockSplitCtors, hrec, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp, splitRecs_cv _ hrec⟩
    | indInfo v caps =>
      rcases hrec : Ind.blockSplitRecs (CInfoH.indInfo v caps :: rest) with _ | rs'
      · simp [Ind.blockSplitCtors, hrec] at h
      · simp only [Ind.blockSplitCtors, hrec, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp, splitRecs_cv _ hrec⟩
    | recInfo cvR mI rP isK rules =>
      rcases hrec : Ind.blockSplitRecs (CInfoH.recInfo cvR mI rP isK rules :: rest) with _ | rs'
      · simp [Ind.blockSplitCtors, hrec] at h
      · simp only [Ind.blockSplitCtors, hrec, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp, splitRecs_cv _ hrec⟩

/-- **The recognition reads the block's own records**: every former, constructor and recursor of
`blockSplit l` is the common data of a record of `l`. -/
theorem split_cv : ∀ (l : List CInfoH) {cvTs : List CValH} {cs : List (CValH × Nat × Nat)}
    {rs : List (CValH × Nat × Nat × Bool × List RecRuleH)},
    Ind.blockSplit l = some (cvTs, cs, rs) →
      (∀ cv ∈ cvTs, ∃ c ∈ l, c.cv = cv) ∧ (∀ c0 ∈ cs, ∃ c ∈ l, c.cv = c0.1) ∧
        (∀ r ∈ rs, ∃ c ∈ l, c.cv = r.1) := by
  intro l
  induction l with
  | nil =>
    intro cvTs cs rs h
    simp only [Ind.blockSplit, Ind.blockSplitCtors, Ind.blockSplitRecs, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp, by simp, by simp⟩
  | cons c rest ih =>
    intro cvTs cs rs h
    cases c with
    | indInfo v caps =>
      rcases hrest : Ind.blockSplit rest with _ | ⟨q1, q2, q3⟩
      · simp [Ind.blockSplit, hrest] at h
      · simp only [Ind.blockSplit, hrest, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hT, hC, hR⟩ := ih hrest
        refine ⟨?_, ?_, ?_⟩
        · intro cv hcv
          rcases List.mem_cons.1 hcv with rfl | hcv'
          · exact ⟨.indInfo cv caps, by simp, rfl⟩
          · obtain ⟨c', hc', hcv2⟩ := hT cv hcv'
            exact ⟨c', by simp [hc'], hcv2⟩
        · intro c0 hc0
          obtain ⟨c', hc', hcv2⟩ := hC c0 hc0
          exact ⟨c', by simp [hc'], hcv2⟩
        · intro r hr
          obtain ⟨c', hc', hcv2⟩ := hR r hr
          exact ⟨c', by simp [hc'], hcv2⟩
    | axiomInfo v =>
      rcases hc : Ind.blockSplitCtors (CInfoH.axiomInfo v :: rest) with _ | ⟨q1, q2⟩
      · simp [Ind.blockSplit, hc] at h
      · simp only [Ind.blockSplit, hc, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨by simp, (splitCtors_cv _ hc).1, (splitCtors_cv _ hc).2⟩
    | defnInfo v val hint =>
      rcases hc : Ind.blockSplitCtors (CInfoH.defnInfo v val hint :: rest) with _ | ⟨q1, q2⟩
      · simp [Ind.blockSplit, hc] at h
      · simp only [Ind.blockSplit, hc, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨by simp, (splitCtors_cv _ hc).1, (splitCtors_cv _ hc).2⟩
    | thmInfo v =>
      rcases hc : Ind.blockSplitCtors (CInfoH.thmInfo v :: rest) with _ | ⟨q1, q2⟩
      · simp [Ind.blockSplit, hc] at h
      · simp only [Ind.blockSplit, hc, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨by simp, (splitCtors_cv _ hc).1, (splitCtors_cv _ hc).2⟩
    | ctorInfo v nP nF T =>
      rcases hc : Ind.blockSplitCtors (CInfoH.ctorInfo v nP nF T :: rest) with _ | ⟨q1, q2⟩
      · simp [Ind.blockSplit, hc] at h
      · simp only [Ind.blockSplit, hc, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨by simp, (splitCtors_cv _ hc).1, (splitCtors_cv _ hc).2⟩
    | recInfo cvR mI rP isK rules =>
      rcases hc : Ind.blockSplitCtors (CInfoH.recInfo cvR mI rP isK rules :: rest) with _ | ⟨q1, q2⟩
      · simp [Ind.blockSplit, hc] at h
      · simp only [Ind.blockSplit, hc, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨by simp, (splitCtors_cv _ hc).1, (splitCtors_cv _ hc).2⟩

end Split

/-! ## The reader's groups are constructors of the split -/

section Groups

variable {σ : Type}

/-- A monadic filter answers a sublist: every element it keeps was in the list (or in the accumulator). -/
theorem filterAuxM_mem {α : Type} {f : α → Ind.AM σ Bool} :
    ∀ (l acc : List α) {l' : List α} {s s' : σ},
      (List.filterAuxM f l acc : Ind.AM σ (List α)) s = .ok (l', s') → ∀ x ∈ l', x ∈ l ∨ x ∈ acc := by
  intro l
  induction l with
  | nil =>
    intro acc l' s s' h x hx
    rw [List.filterAuxM] at h
    obtain ⟨rfl, -⟩ := pure_ok h
    exact Or.inr hx
  | cons a rest ih =>
    intro acc l' s s' h x hx
    rw [List.filterAuxM] at h
    obtain ⟨b, s1, -, h⟩ := bind_ok h
    rcases ih _ h x hx with hr | hacc
    · exact Or.inl (List.mem_cons.2 (Or.inr hr))
    · cases b with
      | true =>
        simp only [Bool.cond_true] at hacc
        rcases List.mem_cons.1 hacc with rfl | hacc'
        · exact Or.inl (List.mem_cons.2 (Or.inl rfl))
        · exact Or.inr hacc'
      | false =>
        simp only [Bool.cond_false] at hacc
        exact Or.inr hacc

theorem filterM_mem {α : Type} {f : α → Ind.AM σ Bool} {l l' : List α} {s s' : σ}
    (h : (l.filterM f : Ind.AM σ (List α)) s = .ok (l', s')) : ∀ x ∈ l', x ∈ l := by
  intro x hx
  rw [List.filterM] at h
  obtain ⟨r, s1, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, -⟩ := pure_ok h2
  rcases filterAuxM_mem l [] h1 x (List.mem_reverse.1 hx) with hr | hacc
  · exact hr
  · simp at hacc

/-- A `mapM` whose function satisfies `P` on each pair: every answer has a source in the list. -/
theorem mapM_mem_of {α β : Type} {f : α → Ind.AM σ β} {P : α → β → Prop}
    (hf : ∀ (a : α) (b : β) (s s' : σ), f a s = .ok (b, s') → P a b) :
    ∀ (l : List α) {l' : List β} {s s' : σ},
      (l.mapM f : Ind.AM σ (List β)) s = .ok (l', s') → ∀ b ∈ l', ∃ a ∈ l, P a b := by
  intro l
  induction l with
  | nil =>
    intro l' s s' h b hb
    rw [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := pure_ok h
    simp at hb
  | cons a rest ih =>
    intro l' s s' h b hb
    rw [List.mapM_cons] at h
    obtain ⟨b0, s1, h1, h⟩ := bind_ok h
    obtain ⟨bs, s2, h2, h⟩ := bind_ok h
    obtain ⟨rfl, -⟩ := pure_ok h
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact ⟨a, by simp, hf a _ _ _ h1⟩
    · obtain ⟨a', ha', hP⟩ := ih h2 b hb'
      exact ⟨a', by simp [ha'], hP⟩

variable [Ind.IndCtx σ]

/-- **The groups are constructors of the list the reader was given.** -/
theorem blockGroups_mem {names : List Handle} {lvls : Handle} {nP k : Nat} {cs : List (CValH × Nat)}
    {groups : List (List (CValH × Nat))} {s s' : σ}
    (h : (Ind.blockGroups names lvls nP k cs : Ind.AM σ _) s = .ok (groups, s')) :
    ∀ g ∈ groups, ∀ c ∈ g, c ∈ cs := by
  unfold Ind.blockGroups at h
  split at h
  · obtain ⟨rfl, -⟩ := pure_ok h
    intro g hg c hc
    rcases List.mem_cons.1 hg with rfl | hg'
    · exact hc
    · simp at hg'
  · intro g hg c hc
    obtain ⟨m, -, hP⟩ := mapM_mem_of
      (P := fun (_ : Nat) (g : List (CValH × Nat)) => ∀ c ∈ g, c ∈ cs)
      (fun _ _ _ _ hfm => filterM_mem hfm) _ h g hg
    exact hP c hc

end Groups

/-! ## The shape's names are names of the block -/

section Shape

variable {σ : Type} [Ind.IndCtx σ]

theorem readBlockShape_decl_ctor {nPd : Nat} {block : List CInfoH} {s s' : σ} {p : Ind.BlockShape}
    (h : Ind.readBlockShape nPd block s = .ok (.ok p, s')) :
    (∀ ms ∈ p.members, ∃ c ∈ block, c.cv = ms.declared) ∧
      (∀ ct ∈ p.allCtors, ∃ c ∈ block, c.cv = ct.1) := by
  unfold Ind.readBlockShape at h
  rcases hb : Ind.blockSplit block with _ | ⟨cvTs, cs, rs⟩
  · rw [hb] at h; exact (pure_err_ne h).elim
  rw [hb] at h
  rcases cvTs with _ | ⟨cvT0, cvTs'⟩
  · exact (pure_err_ne h).elim
  rcases rs with _ | ⟨⟨cvR0, a1, a2, a3, a4⟩, rs'⟩
  · exact (pure_err_ne h).elim
  dsimp only at h
  obtain ⟨r0, s1, -, h⟩ := bind_ok h
  rcases r0 with e | ns
  · exact (pure_err_ne h).elim
  dsimp only at h
  cases htl : (cvT0 :: cvTs').all (fun c => c.levelParams == cvT0.levelParams)
  · simp only [htl, Bool.not_false, ite_true] at h
    exact (pure_err_ne h).elim
  simp only [htl, Bool.not_true, Bool.false_eq_true, ite_false] at h
  cases hcp : cs.all (fun c => c.2.1 == nPd)
  · simp only [hcp, Bool.not_false, ite_true] at h
    exact (pure_err_ne h).elim
  simp only [hcp, Bool.not_true, Bool.false_eq_true, ite_false] at h
  cases hcl : cs.all (fun c => c.1.levelParams == cvT0.levelParams)
  · simp only [hcl, Bool.not_false, ite_true] at h
    split at h <;> exact (pure_err_ne h).elim
  simp only [hcl, Bool.not_true, Bool.false_eq_true, ite_false] at h
  have fin : ∀ (groups : List (List (CValH × Nat))),
      (∀ g ∈ groups, ∀ ct ∈ g, ct ∈ cs.map fun c => (c.1, c.2.2)) →
      p.members = ((((cvT0 :: cvTs').zip ns).zip groups).map fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩) →
      (∀ ms ∈ p.members, ∃ c ∈ block, c.cv = ms.declared) ∧
        (∀ ct ∈ p.allCtors, ∃ c ∈ block, c.cv = ct.1) := by
    intro groups hgm hm
    obtain ⟨hT, hC, -⟩ := split_cv block hb
    constructor
    · intro ms hms
      rw [hm] at hms
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hms
      obtain ⟨⟨cvX, nX⟩, g⟩ := a
      exact hT cvX (List.of_mem_zip (List.of_mem_zip ha).1).1
    · intro ct hct
      simp only [Ind.BlockShape.allCtors, hm, List.mem_flatten, List.mem_map] at hct
      obtain ⟨g, ⟨ms, hms, rfl⟩, hin⟩ := hct
      obtain ⟨a, ha, rfl⟩ := hms
      obtain ⟨⟨cvX, nX⟩, gX⟩ := a
      have hgX : gX ∈ groups := (List.of_mem_zip ha).2
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 (hgm gX hgX ct hin)
      exact hC c0 hc0
  obtain ⟨sv, s2, -, h⟩ := bind_ok h
  rcases sv with _ | q
  · dsimp only at h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨groups, s7, hg, h⟩ := bind_ok h
    obtain ⟨recsL, s8, -, h⟩ := bind_ok h
    refine fin groups (blockGroups_mem hg) ?_
    rcases hlp : cvR0.levelParams with _ | ⟨el0, relps⟩
    · simp only [hlp] at h
      obtain ⟨anon, s9, -, h⟩ := bind_ok h
      obtain ⟨hp, -⟩ := pure_ok h
      cases hp
      rfl
    · simp only [hlp] at h
      cases hc : relps == cvT0.levelParams && !cvT0.levelParams.contains el0
      · simp only [hc, Bool.false_eq_true, ite_false, reduceIte] at h
        obtain ⟨anon, s9, -, h⟩ := bind_ok h
        obtain ⟨hp, -⟩ := pure_ok h
        cases hp
        rfl
      · simp only [hc, ite_true, reduceIte] at h
        obtain ⟨hp, -⟩ := pure_ok h
        cases hp
        rfl
  · dsimp only at h
    obtain ⟨d, s3, -, h⟩ := bind_ok h
    cases d <;> (try dsimp only at h) <;>
    · obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨groups, s7, hg, h⟩ := bind_ok h
      obtain ⟨recsL, s8, -, h⟩ := bind_ok h
      refine fin groups (blockGroups_mem hg) ?_
      rcases hlp : cvR0.levelParams with _ | ⟨el0, relps⟩
      · simp only [hlp] at h
        obtain ⟨anon, s9, -, h⟩ := bind_ok h
        obtain ⟨hp, -⟩ := pure_ok h
        cases hp
        rfl
      · simp only [hlp] at h
        cases hc : relps == cvT0.levelParams && !cvT0.levelParams.contains el0
        · simp only [hc, Bool.false_eq_true, ite_false, reduceIte] at h
          obtain ⟨anon, s9, -, h⟩ := bind_ok h
          obtain ⟨hp, -⟩ := pure_ok h
          cases hp
          rfl
        · simp only [hc, ite_true, reduceIte] at h
          obtain ⟨hp, -⟩ := pure_ok h
          cases hp
          rfl

/-- **`readBlock`'s answer**: the same, through the flags step. -/
theorem readBlock_decl_ctor {nPd : Nat} {block : List CInfoH} {s s' : σ} {p : Ind.BlockShape}
    (h : Ind.readBlock nPd block s = .ok (.ok p, s')) :
    (∀ ms ∈ p.members, ∃ c ∈ block, c.cv = ms.declared) ∧
      (∀ ct ∈ p.allCtors, ∃ c ∈ block, c.cv = ct.1) := by
  unfold Ind.readBlock at h
  obtain ⟨r, s1, h1, h⟩ := bind_ok h
  rcases r with e | p0
  · exact (pure_err_ne h).elim
  obtain ⟨hp, -⟩ := pure_ok h
  cases hp
  exact readBlockShape_decl_ctor (p := p0) h1

/-- **Every name of the shape's three groups is a name of the block.** -/
theorem readBlock_names {nPd : Nat} {block : List CInfoH} {s s' : σ} {p : Ind.BlockShape}
    (h : Ind.readBlock nPd block s = .ok (.ok p, s')) :
    ∀ n ∈ p.members.map (·.declared.name) ++ p.allCtors.map (·.1.name) ++ p.recs.map (·.cvR.name),
      n ∈ block.map (·.cv.name) := by
  obtain ⟨hM, hC⟩ := readBlock_decl_ctor h
  have hR := ConLecheX86.Prove.F11.Blk.PartRecs.readBlock_recs_cv h
  intro n hn
  rcases List.mem_append.1 hn with hn | hn
  · rcases List.mem_append.1 hn with hn | hn
    · obtain ⟨ms, hms, rfl⟩ := List.mem_map.1 hn
      obtain ⟨c, hc, hcv⟩ := hM ms hms
      exact List.mem_map.2 ⟨c, hc, by rw [hcv]⟩
    · obtain ⟨ct, hct, rfl⟩ := List.mem_map.1 hn
      obtain ⟨c, hc, hcv⟩ := hC ct hct
      exact List.mem_map.2 ⟨c, hc, by rw [hcv]⟩
  · obtain ⟨rc, hrc, rfl⟩ := List.mem_map.1 hn
    obtain ⟨c, hc, hcv⟩ := hR rc hrc
    exact List.mem_map.2 ⟨c, hc, by rw [hcv]⟩

end Shape

/-! ## The inductive arm -/

section Ind

variable {C : CoreI} {K : ColdI C}

/-- **The constants the route installs are named by the block**: `checkIndDelta` answers `blockConstants p`
of the shape `readBlock` read, and both steps stay inside the block's records. -/
theorem checkIndDelta_names {fe : EnvV} {block : List CInfoH} {nP : Nat} {L : List CInfoH}
    {Q : List ProjTableH} {s s' : C.CS}
    (h : (@Ind.checkIndDelta C.CS (indCtx C K) fe block nP) s = .ok ((L, Q), s')) :
    ∀ c ∈ L, c.cv.name ∈ block.map (·.cv.name) := by
  letI : Ind.IndCtx C.CS := indCtx C K
  unfold Ind.checkIndDelta at h
  obtain ⟨ok0, s1, -, h⟩ := bind_ok h
  cases ok0 with
  | false =>
    simp only [Bool.not_false, ite_true] at h
    cases h
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    obtain ⟨rb, s2, hrb, h⟩ := bind_ok h
    cases rb with
    | error e =>
      dsimp only at h
      cases h
    | ok p =>
      dsimp only at h
      rw [@ConLecheX86.Prove.F11.Drv.checkBlockDelta_eq C.CS (indCtx C K) .verified fe block p] at h
      obtain ⟨pair, s3, hpair, h⟩ := bind_ok h
      obtain ⟨Q0, s4, -, hpair⟩ := bind_ok hpair
      obtain ⟨cs, s5, hcs, hpair⟩ := bind_ok hpair
      obtain ⟨hp2, -⟩ := pure_ok hpair
      subst hp2
      dsimp only at h
      obtain ⟨recs, s6, -, h⟩ := bind_ok h
      obtain ⟨_, s7, -, h⟩ := bind_ok h
      obtain ⟨rr, s8, -, h⟩ := bind_ok h
      cases rr with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        cases h
      | true =>
        simp only [ite_true] at h
        obtain ⟨_, s9, -, h⟩ := bind_ok h
        obtain ⟨hpq, -⟩ := pure_ok h
        rw [Prod.mk.injEq] at hpq
        obtain ⟨rfl, -⟩ := hpq
        intro c hc
        exact readBlock_names hrb _
          (ConLecheX86.Prove.F11.Drv.BlockConstNames.blockConstants_names hcs c hc)

/-- The inductive arm's fold of installs adds only names of its list. -/
theorem foldInstall_names :
    ∀ (L : List CInfoH) (ns : List Handle) (s s2 : DS C),
      (∀ c ∈ L, c.cv.name ∈ ns) →
      L.foldlM (m := Except Exit) (fun (s : DS C) c =>
        match installH C c s with
        | .ok ((), s') => Except.ok s'
        | .error e => Except.error e) s = .ok s2 → NamesIn ns s s2
  | [], ns, s, s2, _, h => by
    simp only [List.foldlM_nil] at h
    cases h
    exact NamesIn.of_consts_eq rfl
  | c :: L, ns, s, s2, hns, h => by
    rw [List.foldlM_cons] at h
    cases hc : installH C c s with
    | error e =>
      rw [hc] at h
      cases h
    | ok q =>
      obtain ⟨⟨⟩, s1⟩ := q
      rw [hc] at h
      exact NamesIn.trans (installH_names hc (hns c (by simp)))
        (foldInstall_names L ns s1 s2 (fun c0 hc0 => hns c0 (by simp [hc0])) h)

theorem indArmH_names {b : List CInfoH} {nP : Nat} {σ σ' : DS C}
    (h : indArmH C K b nP σ = .ok ((), σ')) : NamesIn (b.map (·.cv.name)) σ σ' := by
  unfold indArmH at h
  split at h
  next => cases h
  next L Q c' hdel =>
    dsimp only at h
    split at h
    next => cases h
    next σ₂ h2 =>
      cases h
      have hfold := foldInstall_names L (b.map (·.cv.name)) _ σ₂
        (fun c hc => checkIndDelta_names hdel c hc) h2
      intro k c0 hc0
      exact hfold k c0 hc0

end Ind

section Step

variable {C : CoreI} {K : ColdI C}

def QuotNamesOK (K : ColdI C) : Prop :=
  ∀ (st st1 : Store) (q : QuotKind) (cv : CValH) (c : CInfoH), st.WF →
    K.quotPinHitH st q cv = some true → K.quotAtH st q cv = some (c, st1) → c.cv.name = cv.name

def GateQuotOK (K : ColdI C) : Prop :=
  ∀ (pins : List NatOpPinSet) (pst p : Pins.PinSt) (inl : Handle × Handle) (wk : Wk) (V : EnvV) (r : DeclH)
    (s s' : C.CS) (cv : CValH), (r = .axiomDecl cv ∨ ∃ k, r = .quotDecl k cv) → (C.store s).WF →
    K.strGateBeforeH pins pst inl wk V r s = .ok (p, s') →
    (C.store s').WF ∨ ∀ q, K.quotPinHitH (C.store s') q cv ≠ some true

theorem quotM_names (hq : QuotNamesOK K) {k : QuotKind} {cv : CValH} {σ σ' : DS C}
    (hwf : (C.store σ.core).WF ∨ ∀ q, K.quotPinHitH (C.store σ.core) q cv ≠ some true) (h : quotM C K k cv σ = .ok ((), σ')) :
    NamesIn [cv.name] σ σ' := by
  unfold quotM at h
  dsimp only at h
  split at h
  next => cases h
  next => cases h
  next hhit =>
    split at h
    next => cases h
    next => cases h
    next =>
      split at h
      next => cases h
      next => cases h
      next =>
        split at h
        next => cases h
        next c st1 hqa =>
          refine NamesIn.trans (σ₁ := { σ with core := C.withStore σ.core st1 })
            (NamesIn.of_env_eq rfl) (installBasisH_names h ?_)
          rw [hq _ _ _ _ _ (hwf.resolve_right fun hn => hn _ hhit) hhit hqa]
          simp

theorem defnM_names {cv : CValH} {v : Handle} {hint : ReducibilityHint} {σ σ' : DS C}
    (h : defnM C K cv v hint σ = .ok ((), σ')) : NamesIn [cv.name] σ σ' := by
  unfold defnM at h
  split at h
  next => cases h
  next σ1 h1 =>
    split at h
    next => cases h
    next σ2 h2 =>
      dsimp only at h
      split at h
      next => cases h
      next σ3 h3 =>
        split at h
        next => cases h
        next σ4 h4 =>
          split at h
          next => cases h
          next σ5 h5 =>
          split at h
          next => cases h
          next σ6 h6 =>
            have e6 : σ6.env = σ5.env := by
              split at h6
              · exact pinC_env h6
              · cases h6; rfl
            have e5 : σ5.env = σ4.env := by
              split at h5
              · exact pinC_env h5
              · cases h5; rfl
            have e4 : σ4.env = σ3.env := by
              split at h4
              · exact liftC_env h4
              · cases h4; rfl
            have e3 : σ3.env = σ2.env := by
              split at h3
              · exact liftC_env h3
              · cases h3; rfl
            refine NamesIn.trans (NamesIn.of_env_eq ?_) (installH_names h (by simp [CInfoH.cv]))
            rw [e6, e5, e4, e3, valueM_env h2, checkConstantValM_env h1]

theorem thmM_names {cv : CValH} {v : Handle} {σ σ' : DS C} (h : thmM C K cv v σ = .ok ((), σ')) :
    NamesIn [cv.name] σ σ' := by
  unfold thmM at h
  split at h
  next => cases h
  next σ1 h1 =>
    split at h
    next => cases h
    next σ2 h2 =>
      split at h
      next => cases h
      next σ3 h3 =>
        refine NamesIn.trans (NamesIn.of_env_eq ?_) (installH_names h (by simp [CInfoH.cv]))
        rw [valueM_env h3, propM_env h2, checkConstantValM_env h1]

theorem opaqueM_names {cv : CValH} {v : Handle} {σ σ' : DS C} (h : opaqueM C K cv v σ = .ok ((), σ')) :
    NamesIn [cv.name] σ σ' := by
  unfold opaqueM at h
  split at h
  next => cases h
  next σ1 h1 =>
    split at h
    next => cases h
    next σ2 h2 =>
      dsimp only at h
      split at h
      next => cases h
      next σ3 h3 =>
        have e3 : σ3.env = σ2.env := by
          split at h3
          · exact liftC_env h3
          · cases h3; rfl
        refine NamesIn.trans (NamesIn.of_env_eq ?_) (installH_names h (by simp [CInfoH.cv]))
        rw [e3, valueM_env h2, checkConstantValM_env h1]

theorem axiomM_names (hq : QuotNamesOK K) {cv : CValH} {σ σ' : DS C}
    (hwf : (C.store σ.core).WF ∨ ∀ q, K.quotPinHitH (C.store σ.core) q cv ≠ some true)
    (h : axiomM C K cv σ = .ok ((), σ')) : NamesIn [cv.name] σ σ' := by
  unfold axiomM at h
  split at h
  next => exact quotM_names hq hwf h
  next =>
    split at h
    next => cases h
    next σ1 h1 =>
      have e1 : σ1.env = σ.env := checkConstantValM_env h1
      dsimp only at h
      refine NamesIn.trans (NamesIn.of_env_eq e1) ?_
      repeat' split at h
      all_goals first
        | (cases h; exact NamesIn.of_consts_eq rfl)
        | (cases h; done)
        | exact installH_names h (by simp [CInfoH.cv])

theorem kind_names (hq : QuotNamesOK K) {r : DeclH} {σ σ' : DS C}
    (hwf : ∀ cv : CValH, (r = .axiomDecl cv ∨ ∃ k, r = .quotDecl k cv) →
      (C.store σ.core).WF ∨ ∀ q, K.quotPinHitH (C.store σ.core) q cv ≠ some true)
    (h : (kindPartsH C K (indArmH C K)).kind r σ = .ok ((), σ')) : NamesIn r.names σ σ' := by
  cases r with
  | axiomDecl cv =>
    simp only [KindParts.kind, kindPartsH, DeclH.kindH] at h
    exact axiomM_names hq (hwf cv (.inl rfl)) h
  | defnDecl cv v hint =>
    simp only [KindParts.kind, kindPartsH, DeclH.kindH] at h
    exact defnM_names h
  | thmDecl cv v =>
    simp only [KindParts.kind, kindPartsH, DeclH.kindH] at h
    exact thmM_names h
  | opaqueDecl cv v =>
    simp only [KindParts.kind, kindPartsH, DeclH.kindH] at h
    exact opaqueM_names h
  | quotDecl k cv =>
    simp only [KindParts.kind, kindPartsH, DeclH.kindH] at h
    exact quotM_names hq (hwf cv (.inr ⟨k, rfl⟩)) h
  | indDecl b nP =>
    simp only [KindParts.kind, kindPartsH, DeclH.kindH] at h
    exact indArmH_names h

theorem declStep_theParts_names (hq : QuotNamesOK K) (hG : GateQuotOK K)
    {front : ByteArray → ByteArray → Except Exit (DS C × List DeclH)} {r : DeclH} {σ σ' : DS C}
    (hwf : (C.store σ.core).WF)
    (h : declStep (theParts C K (indArmH C K) front) r σ = .ok ((), σ')) : NamesIn r.names σ σ' := by
  obtain ⟨σ₀, hg, hk, -, -, -⟩ := declStep_inv h
  refine NamesIn.trans (NamesIn.of_env_eq (pinC_env hg)) (kind_names hq (fun cv hr => ?_) hk)
  obtain ⟨p, c', hrun, rfl⟩ := ConLecheX86.Link.pinC_ok hg
  exact hG _ _ _ _ _ _ _ _ _ cv hr hwf hrun

end Step

/-! ## The row's statement -/

theorem quotNamesOK_theCold {C : CoreI} (pa : PinArms C) : QuotNamesOK (theCold C pa) := by
  intro st st1 q cv c hwf hhit hqa
  exact quotAtH_name hwf hhit hqa

/-- A record whose decoded name is `String` matches no quotient pin. -/
theorem quotPinHitH_string {st : Store} {cv : CValH} (hn : st.decodeN cv.name = some stringName) (q : QuotKind) :
    quotPinHitH st q cv ≠ some true := by
  intro hhit
  simp only [quotPinHitH, quotPinHitAtH, ConLecheX86.Link.obind_eq_some] at hhit
  obtain ⟨b, -, n, hn', ps', -, hpure⟩ := hhit
  have hbe : beqPH st n ps' cv.type ((quotPinOf b q).toConstantVal.atLps ps') = true := by
    simp only [Option.pure_def, Option.some.injEq, Bool.and_eq_true] at hpure
    exact hpure.2
  have hnm : n = (quotPinOf b q).name := by
    simp only [beqPH, Bool.and_eq_true, beq_iff_eq, atLpsV_name] at hbe
    exact hbe.1.1
  rw [hn] at hn'
  have he : stringName = (quotPinOf b q).name := (Option.some.inj hn').trans hnm
  revert he
  cases b <;> cases q <;> decide

theorem gateQuotOK_theCold {C : CoreI} {pa : PinArms C}
    (hgate : pa.strGateBeforeH = fun pins pst inl _ V r => StrGate.strGateBeforeH C pins pst inl V r)
    (hx : ∀ (pins : List NatOpPinSet) (pst p : Pins.PinSt) (inl : Handle × Handle) (V : EnvV) (s s' : C.CS),
      (C.store s).WF → StrGate.strCertPinH C pins pst inl V s = .ok (p, s') → (C.store s).Ext (C.store s')) :
    GateQuotOK (theCold C pa) := by
  intro pins pst p inl wk V r s s' cv hr hwf h
  simp only [theCold, hgate, StrGate.strGateBeforeH] at h
  split at h
  next d hd =>
    by_cases hs : declStoresString d = true
    · simp only [hs, ↓reduceIte] at h
      have hext := hx _ _ _ _ _ _ _ hwf h
      right
      rcases hr with rfl | ⟨k, rfl⟩
      · obtain ⟨v, hv, rfl⟩ := ConLecheX86.Link.decD_axiom hd
        have hname : v.name = stringName := by simpa [declStoresString] using hs
        have hdn := (ConLecheX86.Link.decCV_parts hv).1
        rw [hname] at hdn
        exact quotPinHitH_string (ConLecheX86.Link.decodeN_ext hext hdn)
      · obtain ⟨v, -, rfl⟩ := ConLecheX86.Link.decD_quot hd
        cases hs
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact .inl hwf
  · exact nomatch h

theorem declStep_names {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room}
    {cap : Nat} {preB : ByteArray} {r : (ConLecheX86.Model.theCheckerM3R rd room cap preB).Rec}
    {s s' : ConLecheX86.Prove.F9.IfaceWhole.St}
    (hG : GateQuotOK (theCold (knotCore m3Bodies) (thePinArms (knotCore m3Bodies)))) (hwf : s.rs.store.WF)
    (h : ConLecheX86.Model.declStep (ConLecheX86.Model.theCheckerM3R rd room cap preB) r s = .ok ((), s')) :
    ∀ (k : Nat) (c : CInfoH), s'.env.consts[k]? = some c →
      s.env.consts[k]? = some c ∨ c.cv.name ∈ r.names :=
  declStep_theParts_names (quotNamesOK_theCold _) hG hwf h

end ConLecheX86.Prove.Cap16.Names
