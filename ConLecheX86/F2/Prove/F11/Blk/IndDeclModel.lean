-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.M4b.Arm
import ConLecheX86.M4b.Proof.Rerun
import ConLecheX86.M4b.Proof.Install
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Arms

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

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
    (h2 : readBlockF2 nP block c1 = .ok (.ok p, c2))
    (h3 : checkBlockDeltaF2 .verified fe block p c2 = .ok ((cs, Q), c3))
    (h4 : blockRecsF2 p p.recs c3 = .ok (recs, c4))
    (h5 : recsReadF2 (fe.pushAll cs) recs (Nat.repeat IndCtx.bumpGen cs.length c4)
      = .ok (true, c5)) :
    checkIndDeltaF2 fe block nP c0
      = .ok ((cs, Q),
        Nat.repeat IndCtx.bumpGen (if (fe.pushAll cs).ovl.isEmpty then 0 else 1) c5) := by
  unfold checkIndDeltaF2
  simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, bumpLGenN_run,
    h1, h2, h3, h4, h5, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
  rfl

/-! ## The arm (`indArmH`) from the route and the install fold -/

/-! ## The three give-up directions -/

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
    obtain ⟨cisF2, s3, k3, z3⟩ := bok z1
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
    (hrun : (blockConstantsF2 p : AM σ (List CInfoH)) s = .ok (cs, s')) :
    ∃ fs recs, (blockRecsF2 p p.recs : AM σ (List CInfoH)) s = .ok (recs, s') ∧
      cs = fs ++ blockCtors p ++ recs ∧ ∀ c ∈ fs, ∃ cv caps, c = CInfoH.indInfo cv caps := by
  haveI : IndLaw σ := trivLaw SL.set_get SL.store_bump
  simp only [blockConstantsF2] at hrun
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
    (recsReadF2 fe (ci :: rest) : AM σ Bool) s = (recsReadF2 fe rest : AM σ Bool) s := by
  cases ci with
  | recInfo cv mI rP k rules => exact absurd rfl (h cv mI rP k rules)
  | _ =>
    simp only [recsReadF2, recReadsF2, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, ite_true]

/-- **The reading rule over a list whose head part holds no recursor** is the rule over its tail. -/
theorem recsRead_app_nonrec {fe : EnvV} : ∀ (l r : List CInfoH) (s : σ),
    (∀ c ∈ l, ∀ cv mI rP k rules, c ≠ CInfoH.recInfo cv mI rP k rules) →
    (recsReadF2 fe (l ++ r) : AM σ Bool) s = (recsReadF2 fe r : AM σ Bool) s
  | [], r, s, _ => by simp
  | c :: l, r, s, h => by
    rw [List.cons_append,
      recsRead_cons_nonrec (fe := fe) (l ++ r) s (h c (List.mem_cons_self ..)),
      recsRead_app_nonrec l r s (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-! ### The two steps of the route -/

end Rerun

end ConLecheX86.F2.Prove.F11.Blk
