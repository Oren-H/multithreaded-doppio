import ConLecheX86.F2.Prove.F11.Blk.RecsCv202
import ConLecheX86.Prove.F11.DgenLiveQ
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.IndDeclForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockC2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockLps
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCode
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.Iota.ParamsOkIForm
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.RoomLend
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.F2.Prove.F11.Blk.ReadBlockLps (bind_ok pure_ok pure_err_ne)

namespace PartRules

variable {σ : Type}

/-! ## The recognition keeps only records of the block -/

/-- Every tuple `blockSplitRecs` answers carries the rules of a record of the list. -/
theorem splitRecs_rules : ∀ (l : List CInfoH) {rs : List (CValH × Nat × Nat × Bool × List RecRuleH)},
    blockSplitRecs l = some rs → ∀ r ∈ rs, ∃ c ∈ l, recRules c = r.2.2.2.2 := by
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
    | indInfo v capsF2 => simp [blockSplitRecs] at h
    | ctorInfo v nP nF T => simp [blockSplitRecs] at h
    | recInfo cvR mI rP isK rulesF2 =>
      rcases hrest : blockSplitRecs rest with _ | rs'
      · simp [blockSplitRecs, hrest] at h
      · simp only [blockSplitRecs, hrest, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.1 hr with rfl | hr'
        · exact ⟨.recInfo cvR mI rP isK rulesF2, by simp, rfl⟩
        · obtain ⟨c', hc', hcv⟩ := ih hrest r hr'
          exact ⟨c', by simp [hc'], hcv⟩

/-- The same for `blockSplitCtors`: its recursor component holds the rules of records of the list. -/
theorem splitCtors_rules : ∀ (l : List CInfoH) {cs : List (CValH × Nat × Nat)}
    {rs : List (CValH × Nat × Nat × Bool × List RecRuleH)},
    blockSplitCtors l = some (cs, rs) → ∀ r ∈ rs, ∃ c ∈ l, recRules c = r.2.2.2.2 := by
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
        exact splitRecs_rules _ hrec r hr
    | defnInfo v val hint =>
      rcases hrec : blockSplitRecs (CInfoH.defnInfo v val hint :: rest) with _ | rs'
      · simp [blockSplitCtors, hrec] at h
      · simp only [blockSplitCtors, hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, rfl⟩
        exact splitRecs_rules _ hrec r hr
    | thmInfo v =>
      rcases hrec : blockSplitRecs (CInfoH.thmInfo v :: rest) with _ | rs'
      · simp [blockSplitCtors, hrec] at h
      · simp only [blockSplitCtors, hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, rfl⟩
        exact splitRecs_rules _ hrec r hr
    | indInfo v capsF2 =>
      rcases hrec : blockSplitRecs (CInfoH.indInfo v capsF2 :: rest) with _ | rs'
      · simp [blockSplitCtors, hrec] at h
      · simp only [blockSplitCtors, hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, rfl⟩
        exact splitRecs_rules _ hrec r hr
    | recInfo cvR mI rP isK rulesF2 =>
      rcases hrec : blockSplitRecs (CInfoH.recInfo cvR mI rP isK rulesF2 :: rest) with _ | rs'
      · simp [blockSplitCtors, hrec] at h
      · simp only [blockSplitCtors, hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, rfl⟩
        exact splitRecs_rules _ hrec r hr

/-- **Every recursor tuple of the recognition has the rules of a record of the block** (`blockSplit`). -/
theorem split_rules : ∀ (l : List CInfoH) {cvTs : List CValH} {cs : List (CValH × Nat × Nat)}
    {rs : List (CValH × Nat × Nat × Bool × List RecRuleH)},
    blockSplit l = some (cvTs, cs, rs) → ∀ r ∈ rs, ∃ c ∈ l, recRules c = r.2.2.2.2 := by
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
    | indInfo v capsF2 =>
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
        exact splitCtors_rules _ hc r hr
    | defnInfo v val hint =>
      rcases hc : blockSplitCtors (CInfoH.defnInfo v val hint :: rest) with _ | ⟨q1, q2⟩
      · simp [blockSplit, hc] at h
      · simp only [blockSplit, hc, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, -, rfl⟩
        exact splitCtors_rules _ hc r hr
    | thmInfo v =>
      rcases hc : blockSplitCtors (CInfoH.thmInfo v :: rest) with _ | ⟨q1, q2⟩
      · simp [blockSplit, hc] at h
      · simp only [blockSplit, hc, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, -, rfl⟩
        exact splitCtors_rules _ hc r hr
    | ctorInfo v nP nF T =>
      rcases hc : blockSplitCtors (CInfoH.ctorInfo v nP nF T :: rest) with _ | ⟨q1, q2⟩
      · simp [blockSplit, hc] at h
      · simp only [blockSplit, hc, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, -, rfl⟩
        exact splitCtors_rules _ hc r hr
    | recInfo cvR mI rP isK rulesF2 =>
      rcases hc : blockSplitCtors (CInfoH.recInfo cvR mI rP isK rulesF2 :: rest) with _ | ⟨q1, q2⟩
      · simp [blockSplit, hc] at h
      · simp only [blockSplit, hc, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, -, rfl⟩
        exact splitCtors_rules _ hc r hr

/-! ## The reader's `mapM` keeps each tuple's own rules -/

/-- **A `mapM` that keeps `r.2.2.2.2` as `rules`**: every shape of the answer has the rules of a tuple of the
list. The hypothesis `hf` is what the reader's own function satisfies (it computes the target monadically and
writes `r.2.2.2.2` into `rules`). -/
theorem mapM_rules_mem {f : (CValH × Nat × Nat × Bool × List RecRuleH) → AM σ RecShape}
    (hf : ∀ (r : CValH × Nat × Nat × Bool × List RecRuleH) (rc : RecShape) (s s' : σ),
      f r s = .ok (rc, s') → rc.rules = r.2.2.2.2) :
    ∀ (rs : List (CValH × Nat × Nat × Bool × List RecRuleH)) {recsL : List RecShape} {s s' : σ},
      (rs.mapM f : AM σ (List RecShape)) s = .ok (recsL, s') →
      ∀ rc ∈ recsL, ∃ r ∈ rs, rc.rules = r.2.2.2.2 := by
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

theorem readBlockShape_recs_rules {nPd : Nat} {block : List CInfoH} {s s' : σ} {p : BlockShape}
    (h : readBlockShapeMkF2 nPd block s = .ok (.ok p, s')) :
    ∀ rc ∈ p.recs, ∃ c ∈ block, recRules c = rc.rules := by
  unfold readBlockShapeMkF2 at h
  rcases hb : blockSplit block with _ | ⟨cvTs, cs, rs⟩
  · rw [hb] at h; exact (pure_err_ne h).elim
  rw [hb] at h
  rcases cvTs with _ | ⟨cvT0, cvTs'⟩
  · exact (pure_err_ne h).elim
  rcases rs with _ | ⟨⟨cvR0, a1, a2, a3, a4⟩, rs'⟩
  · exact (pure_err_ne h).elim
  dsimp only at h
  obtain ⟨r0, s1, -, h⟩ := bind_ok h
  rcases r0 with e | nsF2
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
        | some elim => pure (.ok ⟨((((cvT0 :: cvTs').zip nsF2).zip groups).map fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩),
            recsL, nPd, elim, sv', true, ip, none⟩)
        | none => do
          let anon ← internNNodeF2 .anonymous
          pure (.ok ⟨((((cvT0 :: cvTs').zip nsF2).zip groups).map fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩),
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
  have hmem := split_rules block hb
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
    obtain ⟨r, hr, hcv⟩ := mapM_rules_mem (f := _)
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
      obtain ⟨r, hr, hcv⟩ := mapM_rules_mem (f := _)
        (fun r rc0 sa sb hfr => by
          obtain ⟨tgt, st1, -, hfr⟩ := bind_ok hfr
          obtain ⟨hv, -⟩ := pure_ok hfr
          cases hv
          rfl) _ hmap rc hrc
      obtain ⟨c, hc, hccv⟩ := hmem r hr
      exact ⟨c, hc, by rw [hccv, hcv]⟩

/-- **`readBlock`'s answer**: the same, through the flags step. -/
theorem readBlock_recs_rules {nPd : Nat} {block : List CInfoH} {s s' : σ} {p : BlockShape}
    (h : readBlockF2 nPd block s = .ok (.ok p, s')) :
    ∀ rc ∈ p.recs, ∃ c ∈ block, recRules c = rc.rules := by
  unfold readBlockF2 at h
  obtain ⟨r, s1, h1, h⟩ := bind_ok h
  rcases r with e | p0
  · exact (pure_err_ne h).elim
  obtain ⟨hp, -⟩ := pure_ok h
  cases hp
  have hr := readBlockShape_recs_rules h1
  intro rc hrc
  exact hr rc hrc

/-! ## The rules' constructors, at the store the pass asks about -/

variable [XHost]

omit [XHost] in
/-- **Every rule of every recursor of the answer names a constructor that decodes**, in any store the read's
store grew into, from that fact of the block's records. -/
theorem recs_ruleCtor {st st' : Store} {nPd : Nat} {block : List CInfoH} {s s' : σ} {p : BlockShape}
    (h : readBlockF2 nPd block s = .ok (.ok p, s'))
    (hlive : ∀ c ∈ block, ∀ ru ∈ recRules c, Leaf.LiveNm st ru.ctor) (hx : st.Ext st') :
    ∀ rc ∈ p.recs, ∀ r ∈ rc.rules, Leaf.LiveNm st' r.ctor := by
  intro rc hrc r hr
  obtain ⟨c, hc, hcr⟩ := readBlock_recs_rules h rc hrc
  exact ConLecheX86.Link.isSome_decodeN_ext hx (hlive c hc r (hcr ▸ hr))

end PartRules

end ConLecheX86.F2.Prove.F11.Blk
