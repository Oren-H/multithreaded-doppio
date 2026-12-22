import ConLecheX86.M4b.Arm
import ConLecheX86.M4b.Proof.Rerun
import ConLecheX86.M4b.Proof.Install

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Arms

namespace ConLecheX86.Prove.F11.Blk

variable {σ : Type} [ConLecheX86.Model.Ind.IndCtx σ]

/-! ## The route (`checkIndDelta`) from its five steps -/

theorem bumpLGenN_run (n : Nat) (s : σ) :
    (bumpLGenN n : AM σ Unit) s = .ok ((), Nat.repeat IndCtx.bumpGen n s) := rfl

/-- **The route's answer from the five callee answers.**  `checkIndDelta fe block nP` is, in order:
`indParamsOk nP block` (the declared parameter count), `readBlock nP block` (the recogniser),
`checkBlockDelta .verified fe block p` (the block's check, answering the install delta `(cs, Q)`),
`blockRecs p p.recs` (the recursors, read off the shape a SECOND time — `checkBlockDelta` already ran
`blockConstants p₀`, which contains them), and `recsRead (fe.pushAll cs) recs` (the ι reading rule at the
view after the install, the tables `Q` NOT pushed).  Every step threads the state. -/
theorem checkIndDelta_of_steps (fe : EnvV) (block : List CInfoH) (nP : Nat)
    {c0 c1 c2 c3 c4 c5 : σ} {p : BlockShape} {cs : List CInfoH} {Q : List ProjTableH}
    {recs : List CInfoH}
    (h1 : indParamsOk nP block c0 = .ok (true, c1))
    (h2 : readBlock nP block c1 = .ok (.ok p, c2))
    (h3 : checkBlockDelta .verified fe block p c2 = .ok ((cs, Q), c3))
    (h4 : blockRecs p p.recs c3 = .ok (recs, c4))
    (h5 : recsRead (fe.pushAll cs) recs (Nat.repeat IndCtx.bumpGen cs.length c4)
      = .ok (true, c5)) :
    checkIndDelta fe block nP c0
      = .ok ((cs, Q),
        Nat.repeat IndCtx.bumpGen (if (fe.pushAll cs).ovl.isEmpty then 0 else 1) c5) := by
  unfold checkIndDelta
  simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, bumpLGenN_run,
    h1, h2, h3, h4, h5, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
  rfl

/-! ## The arm (`indArmH`) from the route and the install fold -/

/-- **The arm's answer from the route's answer and the install fold's answer.**  `indArmH C K b nP` runs
`checkIndDelta` at the tier's context `indCtx C K` on `σ.core`, at the view `EnvV.ofT σ.env σ.wk` (an empty
overlay), then folds M4a's `installH` over the returned constants in install order (oldest first) on the
state whose core is the route's final core, and finally appends the returned projection tables to the
table's `tables`. -/
theorem indArmH_of_parts {C : CoreI} {K : ColdI C} {b : List CInfoH} {nP : Nat}
    {σ σ₂ : DS C} {c' : C.CS} {cs : List CInfoH} {Q : List ProjTableH}
    (hd : @checkIndDelta C.CS (indCtx C K) (EnvV.ofT σ.env σ.wk) b nP σ.core = .ok ((cs, Q), c'))
    (hinst : cs.foldlM (m := Except Exit) (fun (s : DS C) c =>
        match installH C c s with
        | .ok ((), s') => Except.ok s'
        | .error e => Except.error e) ({ σ with core := c' } : DS C) = .ok σ₂) :
    indArmH C K b nP σ
      = .ok ((), { σ₂ with env := { σ₂.env with tables := σ₂.env.tables ++ Q.toArray } }) := by
  unfold indArmH
  rw [hd]
  simp only []
  split
  · rename_i e hfold
    cases hinst.symm.trans hfold
  · rename_i s hfold
    have hs : σ₂ = s := by injection hinst.symm.trans hfold
    subst hs
    rfl

/-- **The arm's answer from the six steps** (`checkIndDelta_of_steps` and `indArmH_of_parts` composed), at the
tier's context `indCtx C K` and the view `EnvV.ofT σ.env σ.wk`. -/
theorem indArmH_of_steps {C : CoreI} {K : ColdI C} {b : List CInfoH} {nP : Nat}
    {σ σ₂ : DS C} {c1 c2 c3 c4 c5 : C.CS} {p : BlockShape} {cs : List CInfoH}
    {Q : List ProjTableH} {recs : List CInfoH}
    (h1 : @indParamsOk C.CS (indCtx C K) nP b σ.core = .ok (true, c1))
    (h2 : @readBlock C.CS (indCtx C K) nP b c1 = .ok (.ok p, c2))
    (h3 : @checkBlockDelta C.CS (indCtx C K) .verified (EnvV.ofT σ.env σ.wk) b p c2
      = .ok ((cs, Q), c3))
    (h4 : @blockRecs C.CS (indCtx C K) p p.recs c3 = .ok (recs, c4))
    (h5 : @recsRead C.CS (indCtx C K) ((EnvV.ofT σ.env σ.wk).pushAll cs) recs
      (Nat.repeat (@IndCtx.bumpGen C.CS (indCtx C K)) cs.length c4) = .ok (true, c5))
    {c5' : C.CS}
    (hpop : c5' = Nat.repeat (@IndCtx.bumpGen C.CS (indCtx C K))
      (if ((EnvV.ofT σ.env σ.wk).pushAll cs).ovl.isEmpty then 0 else 1) c5)
    (hinst : cs.foldlM (m := Except Exit) (fun (s : DS C) c =>
        match installH C c s with
        | .ok ((), s') => Except.ok s'
        | .error e => Except.error e) ({ σ with core := c5' } : DS C) = .ok σ₂) :
    indArmH C K b nP σ
      = .ok ((), { σ₂ with env := { σ₂.env with tables := σ₂.env.tables ++ Q.toArray } }) := by
  refine indArmH_of_parts ?_ hinst
  rw [hpop]
  exact @checkIndDelta_of_steps C.CS (indCtx C K) (EnvV.ofT σ.env σ.wk) b nP σ.core c1 c2 c3 c4 c5
    p cs Q recs h1 h2 h3 h4 h5

/-! ## The three give-up directions -/

/-- **The parameter count fails**: `checkIndDelta` rejects (`fail (.invalid …)`, and
`CheckError.exit (.invalid _) = .reject`). -/
theorem checkIndDelta_of_params_false (fe : EnvV) (block : List CInfoH) (nP : Nat)
    {c0 c1 : σ} (h1 : indParamsOk nP block c0 = .ok (false, c1)) :
    checkIndDelta fe block nP c0 = .error Exit.reject := by
  unfold checkIndDelta
  simp only [bind, StateT.bind, Except.bind, h1, Bool.not_false, ite_true]
  rfl

/-- **The recogniser gives up**: `readBlock`'s `.error e` is re-raised as `fail e`, so the route exits with
`e.exit` (reject, decline or exhausted, by `CheckError.exit`). -/
theorem checkIndDelta_of_readBlock_error (fe : EnvV) (block : List CInfoH) (nP : Nat)
    {c0 c1 c2 : σ} {e : CheckError}
    (h1 : indParamsOk nP block c0 = .ok (true, c1))
    (h2 : readBlock nP block c1 = .ok (.error e, c2)) :
    checkIndDelta fe block nP c0 = .error e.exit := by
  unfold checkIndDelta
  simp only [bind, StateT.bind, Except.bind, h1, h2, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

/-- **The ι reading rule fails**: `recsRead (fe.pushAll cs) recs` answers `false`, so the route rejects. -/
theorem checkIndDelta_of_recsRead_false (fe : EnvV) (block : List CInfoH) (nP : Nat)
    {c0 c1 c2 c3 c4 c5 : σ} {p : BlockShape} {cs : List CInfoH} {Q : List ProjTableH}
    {recs : List CInfoH}
    (h1 : indParamsOk nP block c0 = .ok (true, c1))
    (h2 : readBlock nP block c1 = .ok (.ok p, c2))
    (h3 : checkBlockDelta .verified fe block p c2 = .ok ((cs, Q), c3))
    (h4 : blockRecs p p.recs c3 = .ok (recs, c4))
    (h5 : recsRead (fe.pushAll cs) recs (Nat.repeat IndCtx.bumpGen cs.length c4)
      = .ok (false, c5)) :
    checkIndDelta fe block nP c0 = .error Exit.reject := by
  unfold checkIndDelta
  simp only [bind, StateT.bind, Except.bind, bumpLGenN_run,
    h1, h2, h3, h4, h5, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

section Rerun

open ConLecheX86.Link.Ind ConLecheX86.Link.Rerun

@[instance_reducible] private def trivLaw (hset : ∀ (s : σ) (st : Store), IndCtx.store (IndCtx.setStore s st) = st)
    (hbump : ∀ (s : σ), IndCtx.store (IndCtx.bumpGen s) = IndCtx.store s) :
    IndLaw σ where
  KOK := fun _ _ _ _ => False
  spec := by
    constructor <;> intros <;>
      first | trivial | exact hset _ _ | exact hbump _ | exact False.elim (by assumption)

omit [IndCtx σ] in
private theorem bok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun q => f q.1 q.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok q => obtain ⟨a, s₁⟩ := q; intro h; exact ⟨a, s₁, rfl, h⟩

omit [IndCtx σ] in
private theorem pok {α : Type} {a b : α} {s s' : σ}
    (h : (pure a : AM σ α) s = .ok (b, s')) : b = a ∧ s' = s := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-! ### The steps before `blockRecs` leave the state as it is -/

/-- `tagOf` reads the store and nothing else. -/
private theorem tagOf_st {h : Handle} {t : ETag} {s s' : σ}
    (hrun : (tagOf h : AM σ ETag) s = .ok (t, s')) : s' = s := by
  simp only [tagOf, failDanglingE, fail, getStore, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => simp only [hv] at hrun; exact nomatch hrun
  | some v => cases v <;> simp only [hv, StateT.pure] at hrun <;> cases hrun <;> rfl

/-- `viewBind` reads the store and nothing else. -/
private theorem viewBind_st {h : Handle} {r : Option (Handle × Handle)} {s s' : σ}
    (hrun : (viewBind h : AM σ (Option (Handle × Handle))) s = .ok (r, s')) : s' = s := by
  simp only [viewBind, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => simp only [hv, StateT.pure] at hrun; cases hrun; rfl
  | some v => cases v <;> simp only [hv, StateT.pure] at hrun <;> cases hrun <;> rfl

/-- `viewSort` reads the store and nothing else. -/
private theorem viewSort_st {h : Handle} {r : Option Handle} {s s' : σ}
    (hrun : (viewSort h : AM σ (Option Handle)) s = .ok (r, s')) : s' = s := by
  simp only [viewSort, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none => simp only [hv, StateT.pure] at hrun; cases hrun; rfl
  | some v => cases v <;> simp only [hv, StateT.pure] at hrun <;> cases hrun <;> rfl

/-- `readLevelM` reads the store and nothing else. -/
private theorem readLevelM_st {h : Handle} {u : ConLeche.Level} {s s' : σ}
    (hrun : (readLevelM h : AM σ ConLeche.Level) s = .ok (u, s')) : s' = s := by
  simp only [readLevelM, fail, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hv : (IndCtx.store s).decodeL h with
  | none => simp only [hv] at hrun; exact nomatch hrun
  | some v => simp only [hv, StateT.pure] at hrun; cases hrun; rfl

/-- The walk to a telescope's result reads the store and nothing else. -/
private theorem piResult_st : ∀ (fuel : Nat) {h r : Handle} {s s' : σ},
    (piResult fuel h : AM σ Handle) s = .ok (r, s') → s' = s
  | 0, _, _, _, _, hrun => by
    simp only [piResult] at hrun; exact nomatch hrun
  | fuel + 1, h, r, s, s', hrun => by
    simp only [piResult, failDanglingE] at hrun
    obtain ⟨t, s0, k1, z1⟩ := bok hrun
    obtain rfl := tagOf_st k1
    split at z1
    · obtain ⟨o, s1, k2, z2⟩ := bok z1
      obtain rfl := viewBind_st k2
      cases o with
      | none => exact nomatch z2
      | some q => exact piResult_st fuel z2
    · exact (pok z1).2

/-- The result sort of a former's type: a read. -/
private theorem formerResSortSh_st {ty : Handle} {r : Option Handle} {s s' : σ}
    (hrun : (formerResSortSh ty : AM σ (Option Handle)) s = .ok (r, s')) : s' = s := by
  simp only [formerResSortSh, failDanglingE] at hrun
  obtain ⟨pr, s0, k1, z1⟩ := bok hrun
  obtain rfl := piResult_st _ k1
  obtain ⟨t, s1, k2, z2⟩ := bok z1
  obtain rfl := tagOf_st k2
  split at z2
  · obtain ⟨o, s2, k3, z3⟩ := bok z2
    obtain rfl := viewSort_st k3
    cases o with
    | none => exact nomatch z3
    | some u => exact (pok z3).2
  · exact (pok z2).2

/-- A former's zeroness: a read. -/
private theorem formerZ_st {cv : CValH} {z : ConLeche.PropWhen} {s s' : σ}
    (hrun : (formerZ cv : AM σ ConLeche.PropWhen) s = .ok (z, s')) : s' = s := by
  simp only [formerZ] at hrun
  obtain ⟨o, s0, k1, z1⟩ := bok hrun
  obtain rfl := formerResSortSh_st k1
  cases o with
  | none => exact (pok z1).2
  | some u =>
    obtain ⟨l, s1, k2, z2⟩ := bok z1
    obtain rfl := readLevelM_st k2
    exact (pok z2).2

/-- A member's never-zero bit: a read. -/
private theorem memberNeverZero_st {p : BlockShape} {mi : Nat} {b : Bool} {s s' : σ}
    (hrun : (memberNeverZero p mi : AM σ Bool) s = .ok (b, s')) : s' = s := by
  simp only [memberNeverZero] at hrun
  cases hm : p.members[mi]? with
  | none => rw [hm] at hrun; exact (pok hrun).2
  | some ms =>
    rw [hm] at hrun
    obtain ⟨z, s0, k1, z1⟩ := bok hrun
    obtain rfl := formerZ_st k1
    exact (pok z1).2

/-- A member's capability record: a read (M4b's `blockCapsAt_split`). -/
private theorem blockCapsAt_st (SL : StLaws σ)
    {p : BlockShape} {mi : Nat} {isRec : Bool} {caps : IndCapsH}
    {s s' : σ} (hrun : (blockCapsAt p mi isRec : AM σ IndCapsH) s = .ok (caps, s')) : s' = s := by
  haveI : IndLaw σ := trivLaw SL.set_get SL.store_bump
  rw [blockCapsAt_split] at hrun
  obtain ⟨nz, s0, k1, z1⟩ := bok hrun
  obtain rfl := memberNeverZero_st k1
  exact (pok z1).2

/-- **The formers**, from position `k` on: a read, and every entry an `.indInfo`. -/
private theorem blockFormers_go_st
    (SL : StLaws σ)
    {p : BlockShape} {isRec : Bool} :
    ∀ (ds : List CValH) (k : Nat) {s s' : σ} {L : List CInfoH},
      ((ds.zipIdx k).mapM (fun (cv, i) => do
          pure (CInfoH.indInfo cv (← blockCapsAt p i isRec))) : AM σ (List CInfoH))
        s = .ok (L, s') →
      s' = s ∧ ∀ c ∈ L, ∃ cv caps, c = CInfoH.indInfo cv caps
  | [], k, s, s', L, hrun => by
    simp only [List.zipIdx_nil, List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := pok hrun
    exact ⟨rfl, by simp⟩
  | d :: ds, k, s, s', L, hrun => by
    simp only [List.zipIdx_cons, List.mapM_cons] at hrun
    obtain ⟨ci, s1, k1, z1⟩ := bok hrun
    obtain ⟨caps, s2, k2, z2⟩ := bok k1
    obtain rfl := blockCapsAt_st SL k2
    obtain ⟨rfl, rfl⟩ := pok z2
    obtain ⟨cis, s3, k3, z3⟩ := bok z1
    obtain ⟨hs3, hcis⟩ := blockFormers_go_st SL ds (k + 1) k3
    subst hs3
    obtain ⟨rfl, rfl⟩ := pok z3
    refine ⟨rfl, ?_⟩
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨d, caps, rfl⟩
    · exact hcis c hc

/-- **The formers**: a read, and every entry an `.indInfo`. -/
theorem blockFormers_state
    (SL : StLaws σ)
    {p : BlockShape} {isRec : Bool} {L : List CInfoH} {s s' : σ}
    (hrun : (blockFormers p isRec : AM σ (List CInfoH)) s = .ok (L, s')) :
    s' = s ∧ ∀ c ∈ L, ∃ cv caps, c = CInfoH.indInfo cv caps := by
  simp only [blockFormers] at hrun
  exact blockFormers_go_st SL _ 0 hrun

/-- **The constructors** are all `.ctorInfo` (a pure list). -/
theorem blockCtors_ctorInfo {p : BlockShape} :
    ∀ c ∈ blockCtors p, ∃ cv nP n nm, c = CInfoH.ctorInfo cv nP n nm := by
  intro c hc
  simp only [blockCtors, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨g, -, cc, -, rfl⟩ := hc
  exact ⟨cc.1, p.nP, cc.2, g.1, rfl⟩

/-! ### The fold of `blockConstants`, opened -/

/-- **`blockConstants` opened**: the recursors come from a run of `blockRecs p p.recs` at the START state
(`blockIsRec` and `blockFormers` only read), the formers are `.indInfo`, and the answer is the three lists
appended. -/
theorem blockConstants_split
    (SL : StLaws σ)
    {p : BlockShape} {cs : List CInfoH} {s s' : σ}
    (hrun : (blockConstants p : AM σ (List CInfoH)) s = .ok (cs, s')) :
    ∃ fs recs, (blockRecs p p.recs : AM σ (List CInfoH)) s = .ok (recs, s') ∧
      cs = fs ++ blockCtors p ++ recs ∧ ∀ c ∈ fs, ∃ cv caps, c = CInfoH.indInfo cv caps := by
  haveI : IndLaw σ := trivLaw SL.set_get SL.store_bump
  simp only [blockConstants] at hrun
  obtain ⟨isRec, s1, k1, z1⟩ := bok hrun
  obtain rfl := blockIsRec_state k1
  obtain ⟨fs, s2, k2, z2⟩ := bok z1
  obtain ⟨hs2, hfs⟩ := blockFormers_state SL k2
  subst hs2
  obtain ⟨recs, s3, k3, z3⟩ := bok z2
  obtain ⟨rfl, rfl⟩ := pok z3
  exact ⟨fs, recs, k3, rfl, hfs⟩

/-! ### The reading rule skips the non-recursors -/

/-- **A constant that is not a recursor reads at once**: `recReads` answers `true` in the start state. -/
private theorem recsRead_cons_nonrec {fe : EnvV} {ci : CInfoH} (rest : List CInfoH) (s : σ)
    (h : ∀ cv mI rP k rules, ci ≠ CInfoH.recInfo cv mI rP k rules) :
    (recsRead fe (ci :: rest) : AM σ Bool) s = (recsRead fe rest : AM σ Bool) s := by
  cases ci with
  | recInfo cv mI rP k rules => exact absurd rfl (h cv mI rP k rules)
  | _ =>
    simp only [recsRead, recReads, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, ite_true]

/-- **The reading rule over a list whose head part holds no recursor** is the rule over its tail. -/
theorem recsRead_app_nonrec {fe : EnvV} : ∀ (l r : List CInfoH) (s : σ),
    (∀ c ∈ l, ∀ cv mI rP k rules, c ≠ CInfoH.recInfo cv mI rP k rules) →
    (recsRead fe (l ++ r) : AM σ Bool) s = (recsRead fe r : AM σ Bool) s
  | [], r, s, _ => by simp
  | c :: l, r, s, h => by
    rw [List.cons_append,
      recsRead_cons_nonrec (fe := fe) (l ++ r) s (h c (List.mem_cons_self ..)),
      recsRead_app_nonrec l r s (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-! ### The two steps of the route -/

/-- **THE ROUTE'S FOURTH AND FIFTH STEPS FROM THE MACHINE'S FOURTH AND FIFTH CALLS.**  `ib_install` answers
`blockConstants p` and `ib_block_reads` answers `recsRead fe cs`; the route asks for a second run of
`blockRecs p p.recs` and for `recsRead fe recs`.  Both follow: the second run answers the same recursors and
leaves the state as it was, and the reading rule over
`cs` is the reading rule over `recs`, because the formers and the constructors are not recursors.  `hwf` is
the well-formed store at the fourth call, which the tier's invariant (`KOK.wf`) gives. -/
theorem blockRecs_recsRead_of_constants (L : StLaws σ)
    (fe : EnvV) {p : BlockShape}
    {cs : List CInfoH} {s s' s'' : σ} {b : Bool}
    (h4 : (blockConstants p : AM σ (List CInfoH)) s = .ok (cs, s'))
    (hwf : (IndCtx.store s).WF)
    (h5 : (recsRead fe cs : AM σ Bool) s' = .ok (b, s'')) :
    ∃ recs, (blockRecs p p.recs : AM σ (List CInfoH)) s' = .ok (recs, s') ∧
      (recsRead fe recs : AM σ Bool) s' = .ok (b, s'') := by
  obtain ⟨fs, recs, hfirst, rfl, hfs⟩ := blockConstants_split L h4
  obtain ⟨hwf', -⟩ := blockRecs_grows L.set_get p p.recs hfirst hwf
  refine ⟨recs, blockRecs_rerun_eq L.set_get L.get_set L.set_set L.store_bump L.bump_setStore p hfirst hwf
    (Store.Ext.refl _) hwf', ?_⟩
  rw [← recsRead_app_nonrec (fe := fe) (fs ++ blockCtors p) recs s' ?_]
  · exact h5
  · intro c hc cv mI rP k rules
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨cv', caps, rfl⟩ := hfs c hc
      exact fun hx => nomatch hx
    · obtain ⟨cv', nP', n', nm', rfl⟩ := blockCtors_ctorInfo c hc
      exact fun hx => nomatch hx

end Rerun

end ConLecheX86.Prove.F11.Blk
