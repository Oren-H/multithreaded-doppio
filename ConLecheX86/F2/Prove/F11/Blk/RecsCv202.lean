import ConLecheX86.F2.Prove.F11.Blk.ReadBlockLps
import ConLecheX86.F2.Prove.F11.Blk.IndDeclForms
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
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockC2
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCode
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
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
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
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
    | indInfo v capsF2 =>
      rcases hrec : blockSplitRecs (CInfoH.indInfo v capsF2 :: rest) with _ | rs'
      · simp [blockSplitCtors, hrec] at h
      · simp only [blockSplitCtors, hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, rfl⟩
        exact splitRecs_mem _ hrec r hr
    | recInfo cvR mI rP isK rulesF2 =>
      rcases hrec : blockSplitRecs (CInfoH.recInfo cvR mI rP isK rulesF2 :: rest) with _ | rs'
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
    | recInfo cvR mI rP isK rulesF2 =>
      rcases hc : blockSplitCtors (CInfoH.recInfo cvR mI rP isK rulesF2 :: rest) with _ | ⟨q1, q2⟩
      · simp [blockSplit, hc] at h
      · simp only [blockSplit, hc, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, -, rfl⟩
        exact splitCtors_mem _ hc r hr

/-! ## The reader's `mapM` keeps each tuple's own common data -/

/-! ## The reader's run -/

variable [IndCtx σ]

/-! ## `hcv`, at the store the install asks about -/

section Live

variable [XHost]

/-- **`RhsLive` survives the store's growth**: a right-hand side that decodes decodes in an extension. -/
theorem rhsLive_ext {st st' : Store} {c : CInfoH} (hx : st.Ext st') (h : RhsLive st c) : RhsLive st' c := by
  intro cvF2 mI rP isK rulesF2 hc rl hrl
  exact ConLecheX86.Prove.F7.isSome_decodeE_of_ext hx (h cvF2 mI rP isK rulesF2 hc rl hrl)

/-- **`CInfoLive` survives the store's growth**, for every kind it admits. -/
theorem cInfoLive_ext {st st' : Store} {c : CInfoH} (hx : st.Ext st') (h : G2.CInfoLive st c) :
    G2.CInfoLive st' c := by
  cases c with
  | indInfo cvF2 capsF2 =>
    exact ⟨cvLiveN_ext hx h.1, fun n hn => Leaf.LiveNm.ext hx (h.2.1 n hn),
      fun n hn => Leaf.LiveNm.ext hx (h.2.2 n hn)⟩
  | ctorInfo cvF2 nP nF T => exact ⟨cvLiveN_ext hx h.1, Leaf.LiveNm.ext hx h.2⟩
  | recInfo cvF2 mI rP isK rulesF2 => exact cvLiveN_ext hx h
  | axiomInfo v => exact absurd h (by simp [G2.CInfoLive])
  | defnInfo v val hint => exact absurd h (by simp [G2.CInfoLive])
  | thmInfo v => exact absurd h (by simp [G2.CInfoLive])

theorem blockLive_ext {st st' : Store} {cs : List CInfoH} (hx : st.Ext st')
    (hci : ∀ c ∈ cs, G2.CInfoLive st c) (hrhs : ∀ c ∈ cs, RhsLive st c) :
    (∀ c ∈ cs, G2.CInfoLive st' c) ∧ ∀ c ∈ cs, RhsLive st' c :=
  ⟨fun c hc => cInfoLive_ext hx (hci c hc), fun c hc => rhsLive_ext hx (hrhs c hc)⟩

end Live

end PartRecs

end ConLecheX86.F2.Prove.F11.Blk
