import ConLecheX86.Prove.F11.Blk.ReadBlockLps
import ConLecheX86.Prove.F11.Blk.IndDeclForms

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F11.Blk

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2
open ReadBlockLps (bind_ok pure_ok pure_err_ne)

namespace PartRecs

variable {σ : Type}

/-! ## The recognition keeps only records of the block -/

/-- Every tuple `blockSplitRecs` answers carries the `cv` of a record of the list. -/
theorem splitRecs_mem : ∀ (l : List CInfoH) {rs : List (CValH × Nat × Nat × Bool × List RecRuleH)},
    blockSplitRecs l = some rs → ∀ r ∈ rs, ∃ c ∈ l, c.cv = r.1 := by
  intro l
  induction l with
  | nil =>
    intro rs h r hr
    simp only [blockSplitRecs, Option.some.injEq] at h
    subst h
    simp at hr
  | cons c rest ih =>
    intro rs h r hr
    cases c with
    | axiomInfo v => simp [blockSplitRecs] at h
    | defnInfo v val hint => simp [blockSplitRecs] at h
    | thmInfo v => simp [blockSplitRecs] at h
    | indInfo v caps => simp [blockSplitRecs] at h
    | ctorInfo v nP nF T => simp [blockSplitRecs] at h
    | recInfo cvR mI rP isK rules =>
      rcases hrest : blockSplitRecs rest with _ | rs'
      · simp [blockSplitRecs, hrest] at h
      · simp only [blockSplitRecs, hrest, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.1 hr with rfl | hr'
        · exact ⟨.recInfo cvR mI rP isK rules, by simp, rfl⟩
        · obtain ⟨c', hc', hcv⟩ := ih hrest r hr'
          exact ⟨c', by simp [hc'], hcv⟩

/-- The same for `blockSplitCtors`: its recursor component holds records of the list. -/
theorem splitCtors_mem : ∀ (l : List CInfoH) {cs : List (CValH × Nat × Nat)}
    {rs : List (CValH × Nat × Nat × Bool × List RecRuleH)},
    blockSplitCtors l = some (cs, rs) → ∀ r ∈ rs, ∃ c ∈ l, c.cv = r.1 := by
  intro l
  induction l with
  | nil =>
    intro cs rs h r hr
    simp only [blockSplitCtors, blockSplitRecs, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩
    simp at hr
  | cons c rest ih =>
    intro cs rs h r hr
    cases c with
    | ctorInfo v nP nF T =>
      rcases hrest : blockSplitCtors rest with _ | ⟨q1, q2⟩
      · simp [blockSplitCtors, hrest] at h
      · simp only [blockSplitCtors, hrest, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, rfl⟩
        obtain ⟨c', hc', hcv⟩ := ih hrest r hr
        exact ⟨c', by simp [hc'], hcv⟩
    | axiomInfo v =>
      rcases hrec : blockSplitRecs (CInfoH.axiomInfo v :: rest) with _ | rs'
      · simp [blockSplitCtors, hrec] at h
      · simp only [blockSplitCtors, hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, rfl⟩
        exact splitRecs_mem _ hrec r hr
    | defnInfo v val hint =>
      rcases hrec : blockSplitRecs (CInfoH.defnInfo v val hint :: rest) with _ | rs'
      · simp [blockSplitCtors, hrec] at h
      · simp only [blockSplitCtors, hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, rfl⟩
        exact splitRecs_mem _ hrec r hr
    | thmInfo v =>
      rcases hrec : blockSplitRecs (CInfoH.thmInfo v :: rest) with _ | rs'
      · simp [blockSplitCtors, hrec] at h
      · simp only [blockSplitCtors, hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, rfl⟩
        exact splitRecs_mem _ hrec r hr
    | indInfo v caps =>
      rcases hrec : blockSplitRecs (CInfoH.indInfo v caps :: rest) with _ | rs'
      · simp [blockSplitCtors, hrec] at h
      · simp only [blockSplitCtors, hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, rfl⟩
        exact splitRecs_mem _ hrec r hr
    | recInfo cvR mI rP isK rules =>
      rcases hrec : blockSplitRecs (CInfoH.recInfo cvR mI rP isK rules :: rest) with _ | rs'
      · simp [blockSplitCtors, hrec] at h
      · simp only [blockSplitCtors, hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, rfl⟩
        exact splitRecs_mem _ hrec r hr

/-- **Every recursor tuple of the recognition is a record of the block** (`blockSplit`). -/
theorem split_mem : ∀ (l : List CInfoH) {cvTs : List CValH} {cs : List (CValH × Nat × Nat)}
    {rs : List (CValH × Nat × Nat × Bool × List RecRuleH)},
    blockSplit l = some (cvTs, cs, rs) → ∀ r ∈ rs, ∃ c ∈ l, c.cv = r.1 := by
  intro l
  induction l with
  | nil =>
    intro cvTs cs rs h r hr
    simp only [blockSplit, blockSplitCtors, blockSplitRecs, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨-, -, rfl⟩
    simp at hr
  | cons c rest ih =>
    intro cvTs cs rs h r hr
    cases c with
    | indInfo v caps =>
      rcases hrest : blockSplit rest with _ | ⟨q1, q2, q3⟩
      · simp [blockSplit, hrest] at h
      · simp only [blockSplit, hrest, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, -, rfl⟩
        obtain ⟨c', hc', hcv⟩ := ih hrest r hr
        exact ⟨c', by simp [hc'], hcv⟩
    | axiomInfo v =>
      rcases hc : blockSplitCtors (CInfoH.axiomInfo v :: rest) with _ | ⟨q1, q2⟩
      · simp [blockSplit, hc] at h
      · simp only [blockSplit, hc, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, -, rfl⟩
        exact splitCtors_mem _ hc r hr
    | defnInfo v val hint =>
      rcases hc : blockSplitCtors (CInfoH.defnInfo v val hint :: rest) with _ | ⟨q1, q2⟩
      · simp [blockSplit, hc] at h
      · simp only [blockSplit, hc, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, -, rfl⟩
        exact splitCtors_mem _ hc r hr
    | thmInfo v =>
      rcases hc : blockSplitCtors (CInfoH.thmInfo v :: rest) with _ | ⟨q1, q2⟩
      · simp [blockSplit, hc] at h
      · simp only [blockSplit, hc, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, -, rfl⟩
        exact splitCtors_mem _ hc r hr
    | ctorInfo v nP nF T =>
      rcases hc : blockSplitCtors (CInfoH.ctorInfo v nP nF T :: rest) with _ | ⟨q1, q2⟩
      · simp [blockSplit, hc] at h
      · simp only [blockSplit, hc, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, -, rfl⟩
        exact splitCtors_mem _ hc r hr
    | recInfo cvR mI rP isK rules =>
      rcases hc : blockSplitCtors (CInfoH.recInfo cvR mI rP isK rules :: rest) with _ | ⟨q1, q2⟩
      · simp [blockSplit, hc] at h
      · simp only [blockSplit, hc, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, -, rfl⟩
        exact splitCtors_mem _ hc r hr

/-! ## The reader's `mapM` keeps each tuple's own common data -/

/-- **A `mapM` that keeps `r.1` as `cvR`**: every shape of the answer has the common data of a tuple of the
list. The hypothesis `hf` is what the reader's own function satisfies (it computes the target monadically and
writes `r.1` into the first field). -/
theorem mapM_cvR_mem {f : (CValH × Nat × Nat × Bool × List RecRuleH) → AM σ RecShape}
    (hf : ∀ (r : CValH × Nat × Nat × Bool × List RecRuleH) (rc : RecShape) (s s' : σ),
      f r s = .ok (rc, s') → rc.cvR = r.1) :
    ∀ (rs : List (CValH × Nat × Nat × Bool × List RecRuleH)) {recsL : List RecShape} {s s' : σ},
      (rs.mapM f : AM σ (List RecShape)) s = .ok (recsL, s') →
      ∀ rc ∈ recsL, ∃ r ∈ rs, rc.cvR = r.1 := by
  intro rs
  induction rs with
  | nil =>
    intro recsL s s' h rc hrc
    rw [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := pure_ok h
    simp at hrc
  | cons r rest ih =>
    intro recsL s s' h rc hrc
    rw [List.mapM_cons] at h
    obtain ⟨rc0, s1, h1, h⟩ := bind_ok h
    obtain ⟨rcs, s2, h2, h⟩ := bind_ok h
    obtain ⟨rfl, -⟩ := pure_ok h
    rcases List.mem_cons.1 hrc with rfl | hrc'
    · exact ⟨r, by simp, hf r _ _ _ h1⟩
    · obtain ⟨r', hr', hcv⟩ := ih h2 rc hrc'
      exact ⟨r', by simp [hr'], hcv⟩

/-! ## The reader's run -/

variable [IndCtx σ]

theorem readBlockShape_recs_cv {nPd : Nat} {block : List CInfoH} {s s' : σ} {p : BlockShape}
    (h : readBlockShape nPd block s = .ok (.ok p, s')) :
    ∀ rc ∈ p.recs, ∃ c ∈ block, c.cv = rc.cvR := by
  unfold readBlockShape at h
  rcases hb : blockSplit block with _ | ⟨cvTs, cs, rs⟩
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
  have key : ∀ (groups : List (List (CValH × Nat))) (recsL : List RecShape) (o : Option Handle)
      {sv' : Handle} {ip : Bool} {st : σ},
      (match o with
        | some elim => pure (.ok ⟨((((cvT0 :: cvTs').zip ns).zip groups).map fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩),
            recsL, nPd, elim, sv', true, ip, none⟩)
        | none => do
          let anon ← internNNode .anonymous
          pure (.ok ⟨((((cvT0 :: cvTs').zip ns).zip groups).map fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩),
            recsL, nPd, anon, sv', false, ip, none⟩) : AM σ (Except CheckError BlockShape)) st
        = .ok (.ok p, s') → p.recs = recsL := by
    intro groups recsL o sv' ip st ho
    rcases o with _ | elim
    · obtain ⟨anon, s8, -, ho⟩ := bind_ok ho
      obtain ⟨hp, -⟩ := pure_ok ho
      cases hp
      rfl
    · obtain ⟨hp, -⟩ := pure_ok ho
      cases hp
      rfl
  have hmem := split_mem block hb
  obtain ⟨sv, s2, -, h⟩ := bind_ok h
  rcases sv with _ | q
  · dsimp only at h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨recsL, s7, hmap, h⟩ := bind_ok h
    rw [key _ _ _ h]
    intro rc hrc
    obtain ⟨r, hr, hcv⟩ := mapM_cvR_mem (f := _)
      (fun r rc0 sa sb hfr => by
        obtain ⟨tgt, st1, -, hfr⟩ := bind_ok hfr
        obtain ⟨hv, -⟩ := pure_ok hfr
        cases hv
        rfl) _ hmap rc hrc
    obtain ⟨c, hc, hccv⟩ := hmem r hr
    exact ⟨c, hc, by rw [hccv, hcv]⟩
  · dsimp only at h
    obtain ⟨d, s3, -, h⟩ := bind_ok h
    cases d <;> (try dsimp only at h) <;>
    · obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨recsL, s7, hmap, h⟩ := bind_ok h
      rw [key _ _ _ h]
      intro rc hrc
      obtain ⟨r, hr, hcv⟩ := mapM_cvR_mem (f := _)
        (fun r rc0 sa sb hfr => by
          obtain ⟨tgt, st1, -, hfr⟩ := bind_ok hfr
          obtain ⟨hv, -⟩ := pure_ok hfr
          cases hv
          rfl) _ hmap rc hrc
      obtain ⟨c, hc, hccv⟩ := hmem r hr
      exact ⟨c, hc, by rw [hccv, hcv]⟩

/-- **`readBlock`'s answer**: the same, through the flags step. -/
theorem readBlock_recs_cv {nPd : Nat} {block : List CInfoH} {s s' : σ} {p : BlockShape}
    (h : readBlock nPd block s = .ok (.ok p, s')) :
    ∀ rc ∈ p.recs, ∃ c ∈ block, c.cv = rc.cvR := by
  unfold readBlock at h
  obtain ⟨r, s1, h1, h⟩ := bind_ok h
  rcases r with e | p0
  · exact (pure_err_ne h).elim
  obtain ⟨hp, -⟩ := pure_ok h
  cases hp
  have hr := readBlockShape_recs_cv h1
  intro rc hrc
  exact hr rc hrc

/-! ## `hcv`, at the store the install asks about -/

section Live

variable [XHost]

/-- **The recursors' common data is live** in any store the read's store grew into: from the BLOCK records'
own liveness (`RbLive.cv`'s statement) and the model tie. -/
theorem recs_cvLiveN {st st' : Store} {nPd : Nat} {block : List CInfoH} {s s' : σ} {p : BlockShape}
    (h : readBlock nPd block s = .ok (.ok p, s'))
    (hlive : ∀ c ∈ block, G2.CVLiveN st c.cv) (hx : st.Ext st') :
    ∀ rc ∈ p.recs, G2.CVLiveN st' rc.cvR := by
  intro rc hrc
  obtain ⟨c, hc, hccv⟩ := readBlock_recs_cv h rc hrc
  exact cvLiveN_ext hx (hccv ▸ hlive c hc)

theorem hcv_of_rbLive {st st' : Store} {x : RbA} {s s' : σ} {p : BlockShape}
    (hrb : RbLive st x) (h : readBlock x.nPd x.block s = .ok (.ok p, s')) (hx : st.Ext st') :
    ∀ rc ∈ p.recs, G2.CVLiveN st' rc.cvR :=
  recs_cvLiveN h hrb.cv hx

/-- **`RhsLive` survives the store's growth**: a right-hand side that decodes decodes in an extension. -/
theorem rhsLive_ext {st st' : Store} {c : CInfoH} (hx : st.Ext st') (h : RhsLive st c) : RhsLive st' c := by
  intro cv mI rP isK rules hc rl hrl
  exact ConLecheX86.Prove.F7.isSome_decodeE_of_ext hx (h cv mI rP isK rules hc rl hrl)

/-- **`CInfoLive` survives the store's growth**, for every kind it admits. -/
theorem cInfoLive_ext {st st' : Store} {c : CInfoH} (hx : st.Ext st') (h : G2.CInfoLive st c) :
    G2.CInfoLive st' c := by
  cases c with
  | indInfo cv caps =>
    exact ⟨cvLiveN_ext hx h.1, fun n hn => Leaf.LiveNm.ext hx (h.2.1 n hn),
      fun n hn => Leaf.LiveNm.ext hx (h.2.2 n hn)⟩
  | ctorInfo cv nP nF T => exact ⟨cvLiveN_ext hx h.1, Leaf.LiveNm.ext hx h.2⟩
  | recInfo cv mI rP isK rules => exact cvLiveN_ext hx h
  | axiomInfo v => exact absurd h (by simp [G2.CInfoLive])
  | defnInfo v val hint => exact absurd h (by simp [G2.CInfoLive])
  | thmInfo v => exact absurd h (by simp [G2.CInfoLive])

theorem blockLive_ext {st st' : Store} {cs : List CInfoH} (hx : st.Ext st')
    (hci : ∀ c ∈ cs, G2.CInfoLive st c) (hrhs : ∀ c ∈ cs, RhsLive st c) :
    (∀ c ∈ cs, G2.CInfoLive st' c) ∧ ∀ c ∈ cs, RhsLive st' c :=
  ⟨fun c hc => cInfoLive_ext hx (hci c hc), fun c hc => rhsLive_ext hx (hrhs c hc)⟩

end Live

end PartRecs

end ConLecheX86.Prove.F11.Blk
