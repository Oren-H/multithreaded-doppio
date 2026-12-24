-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.Prove.F11.Blk.CapsLive
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockC2
import ConLecheX86.F2.Prove.F11.Blk.IndDeclModel
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Compose.Bridge.Ovl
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
import ConLecheX86.F2.Prove.F11.Blk.InstallIBCuts
import ConLecheX86.F2.Prove.F11.Blk.InstallIBFrame
import ConLecheX86.F2.Prove.F11.Blk.InstallIBModel
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

open_if_ns ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf

variable {σ : Type} [IndCtx σ] [XHost]

/-! ## Two inversions of the monad -/

omit [IndCtx σ] in
private theorem part202_bok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun q => f q.1 q.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok q => obtain ⟨a, s₁⟩ := q; intro h; exact ⟨a, s₁, rfl, h⟩

omit [IndCtx σ] in
private theorem part202_pok {α : Type} {a b : α} {s s' : σ}
    (h : (pure a : AM σ α) s = .ok (b, s')) : b = a ∧ s' = s := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-! ## The three lists, by membership -/

/-- **Every former carries a member's data at its own index**, with the capability record `blockCapsAtP` of the
never-zero read (`ConLecheX86.Link.Ind.blockCapsAt_split`). The list is an arbitrary one here, as in
`blockFormers_go_st`; `blockFormers`'s own is `(p.members.map (·.declared)).zipIdx`. -/
private theorem blockFormers_go_mem [ConLecheX86.Link.Ind.IndLaw σ] {p : BlockShape} {isRec : Bool} :
    ∀ (ds : List CValH) (k : Nat) {s s' : σ} {L : List CInfoH},
      ((ds.zipIdx k).mapM (fun (cv, i) => do
          pure (CInfoH.indInfo cv (← blockCapsAt p i isRec))) : AM σ (List CInfoH))
        s = .ok (L, s') →
      ∀ c ∈ L, ∃ (j : Nat) (cv : CValH) (nz : Bool), ds[j]? = some cv ∧
        c = CInfoH.indInfo cv (ConLecheX86.Link.Ind.blockCapsAtP p (k + j) isRec nz)
  | [], k, s, s', L, hrun => by
    simp only [List.zipIdx_nil, List.mapM_nil] at hrun
    obtain ⟨rfl, -⟩ := part202_pok hrun
    intro c hc
    exact absurd hc (by simp)
  | d :: ds, k, s, s', L, hrun => by
    simp only [List.zipIdx_cons, List.mapM_cons] at hrun
    obtain ⟨ci, s1, k1, z1⟩ := part202_bok hrun
    obtain ⟨caps, s2, k2, z2⟩ := part202_bok k1
    obtain ⟨rfl, rfl⟩ := part202_pok z2
    obtain ⟨cis, s3, k3, z3⟩ := part202_bok z1
    obtain ⟨rfl, rfl⟩ := part202_pok z3
    rw [ConLecheX86.Link.Ind.blockCapsAt_split] at k2
    obtain ⟨nz, s4, -, z4⟩ := part202_bok k2
    obtain ⟨rfl, -⟩ := part202_pok z4
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨0, d, nz, rfl, rfl⟩
    · obtain ⟨j, cv, nz', hj, rfl⟩ := blockFormers_go_mem ds (k + 1) k3 c hc
      refine ⟨j + 1, cv, nz', hj, ?_⟩
      have hk : k + (j + 1) = k + 1 + j := by omega
      rw [hk]

/-- **Every former is a member's declared former with that member's capability record.** -/
theorem blockFormers_mem [ConLecheX86.Link.Ind.IndLaw σ] {p : BlockShape} {isRec : Bool} {s s' : σ}
    {L : List CInfoH}
    (hrun : (blockFormers p isRec : AM σ (List CInfoH)) s = .ok (L, s')) :
    ∀ c ∈ L, ∃ (j : Nat) (ms : MemberShape) (nz : Bool), p.members[j]? = some ms ∧
      c = CInfoH.indInfo ms.declared (ConLecheX86.Link.Ind.blockCapsAtP p j isRec nz) := by
  simp only [blockFormers] at hrun
  intro c hc
  obtain ⟨j, cv, nz, hj, rfl⟩ := blockFormers_go_mem _ 0 hrun c hc
  rw [List.getElem?_map, Option.map_eq_some_iff] at hj
  obtain ⟨ms, hms, rfl⟩ := hj
  exact ⟨j, ms, nz, hms, by rw [Nat.zero_add]⟩

/-- **Every constructor record is a member's constructor under that member's name.** -/
theorem blockCtors_mem {p : BlockShape} :
    ∀ c ∈ blockCtors p, ∃ ms ∈ p.members, ∃ cc ∈ ms.ctors,
      c = CInfoH.ctorInfo cc.1 p.nP cc.2 ms.cvT.name := by
  intro c hc
  simp only [blockCtors, BlockShape.ctorGroups, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨g, ⟨ms, hms, rfl⟩, cc, hcc, rfl⟩ := hc
  exact ⟨ms, hms, cc, hcc, rfl⟩

/-- **Every recursor record carries a recursor's own data**, its rules only re-tagged with the firing mode. -/
theorem blockRecs_mem {p : BlockShape} :
    ∀ (rcs : List RecShape) {s s' : σ} {L : List CInfoH},
      (blockRecsF2 p rcs : AM σ (List CInfoH)) s = .ok (L, s') →
      ∀ c ∈ L, ∃ rc ∈ rcs, ∃ f : RecRuleFireH,
        c = CInfoH.recInfo rc.cvR rc.mI rc.rP rc.isK (rc.rules.map ({ · with fire := f }))
  | [], s, s', L, hrun => by
    simp only [blockRecsF2] at hrun
    obtain ⟨rfl, -⟩ := part202_pok hrun
    intro c hc
    exact absurd hc (by simp)
  | rc :: rcs, s, s', L, hrun => by
    simp only [blockRecsF2] at hrun
    obtain ⟨f, s1, -, z1⟩ := part202_bok hrun
    obtain ⟨rest, s2, k2, z2⟩ := part202_bok z1
    obtain ⟨rfl, rfl⟩ := part202_pok z2
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨rc, List.Mem.head _, f, rfl⟩
    · obtain ⟨rc', hrc', f', rfl⟩ := blockRecs_mem rcs k2 c hc
      exact ⟨rc', List.Mem.tail _ hrc', f', rfl⟩

/-- **`blockConstants`' three runs**, the formers' and the recursors' kept (`blockConstants_split` drops the
formers' and asks for a state law; this one asks for nothing). -/
theorem blockConstants_runs {p : BlockShape} {cs : List CInfoH} {s s' : σ}
    (hrun : (blockConstantsF2 p : AM σ (List CInfoH)) s = .ok (cs, s')) :
    ∃ (isRec : Bool) (fs recs : List CInfoH) (s1 s2 : σ),
      (blockFormers p isRec : AM σ (List CInfoH)) s1 = .ok (fs, s2) ∧
        (blockRecsF2 p p.recs : AM σ (List CInfoH)) s2 = .ok (recs, s') ∧
          cs = fs ++ blockCtors p ++ recs := by
  simp only [blockConstantsF2] at hrun
  obtain ⟨isRec, s1, -, z1⟩ := part202_bok hrun
  obtain ⟨fs, s2, k2, z2⟩ := part202_bok z1
  obtain ⟨recs, s3, k3, z3⟩ := part202_bok z2
  obtain ⟨rfl, rfl⟩ := part202_pok z3
  exact ⟨isRec, fs, recs, s1, s2, k2, k3, rfl⟩

/-! ## The field -/

theorem csLive_of_premises [ConLecheX86.Link.Ind.IndLaw σ] {st : Store} {p : BlockShape}
    {cs : List CInfoH} {c0 c1 : σ}
    (hwf : st.WF2) (hSL : G2.ShapeLive st p) (hDA : Drv.DeclAgree p)
    (hrcv : ∀ rc ∈ p.recs, G2.CVLiveN st rc.cvR) (hrc : ∀ rc ∈ p.recs, RcLive st rc)
    (hctor : ∀ rc ∈ p.recs, ∀ rl ∈ rc.rules, IsNameN st rl.ctor)
    (hrun : (blockConstantsF2 p : AM σ (List CInfoH)) c0 = .ok (cs, c1)) :
    (∀ c ∈ cs, G2.CInfoLive st c) ∧
      (∀ c ∈ cs, ∀ rl ∈ recRules c, IsNameN st rl.ctor) ∧
      (∀ c ∈ cs, RhsLive st c) := by
  obtain ⟨isRec, fs, recs, s1, s2, hfsrun, hrecsrun, rfl⟩ := blockConstants_runs hrun
  have hfs := blockFormers_mem hfsrun
  have hrs := blockRecs_mem p.recs hrecsrun
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨j, ms, nz, hms, rfl⟩ := hfs c hc
        exact ⟨IIns.cvLiveN_declared hSL hDA (List.mem_of_getElem? hms),
          (IIns.capsAtP_live hSL hms).1, (IIns.capsAtP_live hSL hms).2⟩
      · obtain ⟨ms, hms, cc, hcc, rfl⟩ := blockCtors_mem c hc
        exact ⟨(hSL.1 ms hms).2.2 cc hcc, (hSL.1 ms hms).1.2.1⟩
    · obtain ⟨rc, hrc', f, rfl⟩ := hrs c hc
      exact hrcv rc hrc'
  · rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨j, ms, nz, -, rfl⟩ := hfs c hc
        intro rl hrl; exact absurd hrl (by simp [recRules])
      · obtain ⟨ms, -, cc, -, rfl⟩ := blockCtors_mem c hc
        intro rl hrl; exact absurd hrl (by simp [recRules])
    · obtain ⟨rc, hrc', f, rfl⟩ := hrs c hc
      intro rl hrl
      simp only [recRules, List.mem_map] at hrl
      obtain ⟨rl0, hrl0, rfl⟩ := hrl
      exact hctor rc hrc' rl0 hrl0
  · rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨j, ms, nz, -, rfl⟩ := hfs c hc
        intro cv mI rP isK rules he; exact nomatch he
      · obtain ⟨ms, -, cc, -, rfl⟩ := blockCtors_mem c hc
        intro cv mI rP isK rules he; exact nomatch he
    · obtain ⟨rc, hrc', f, rfl⟩ := hrs c hc
      intro cv mI rP isK rules he
      cases he
      intro rl hrl
      simp only [List.mem_map] at hrl
      obtain ⟨rl0, hrl0, rfl⟩ := hrl
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((hrc rc hrc').2 rl0 hrl0)
      exact ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hv

end ConLecheX86.F2.Prove.F11.Blk
