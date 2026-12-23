-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.Prove.F11.Blk.InstallIBBumpRecs
import ConLecheX86.M4b.Proof.Install

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Link.Rerun

namespace ConLecheX86.Prove.F11.Blk.IIns

section BumpCaps

variable {σ : Type} [IndCtx σ]

/-! ## The two leaves of this path that the recursors' path does not have -/

theorem viewSort_SK (h : Handle) : SK (viewSort (σ := σ) h) := by
  unfold viewSort
  refine SK.getStore (fun st => ?_)
  split <;> exact SK.pure _

theorem readLevelM_SK (h : Handle) : SK (readLevelM (σ := σ) h) := by
  unfold readLevelM
  refine SK.getStore (fun st => ?_)
  split <;> first | exact SK.pure _ | exact SK.fail _

/-! ## The walk and the reads above it, under `SK` -/

/-- The `∀`-telescope's result: `tagOf` and `viewBind` only, fuel by fuel. -/
theorem piResult_SK : ∀ (fuel : Nat) (h : Handle), SK (piResult (σ := σ) fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; rw [piResult]; exact SK.fail _
  | succ fuel ih =>
    intro h
    rw [piResult]
    refine SK.bind (tagOf_SK h) (fun t => ?_)
    split
    · refine SK.bind (viewBind_SK h) (fun o => ?_)
      rcases o with _ | ⟨dom, b⟩
      · exact SK.failDanglingE
      · exact ih b
    · exact SK.pure _

theorem formerResSortSh_SK (ty : Handle) : SK (formerResSortSh (σ := σ) ty) := by
  unfold formerResSortSh
  refine SK.bind (piResult_SK _ ty) (fun pr => ?_)
  refine SK.bind (tagOf_SK pr) (fun t => ?_)
  split
  · refine SK.bind (viewSort_SK pr) (fun o => ?_)
    rcases o with _ | s
    · exact SK.failDanglingE
    · exact SK.pure _
  · exact SK.pure _

theorem formerZ_SK (cvT : CValH) : SK (formerZ (σ := σ) cvT) := by
  unfold formerZ
  refine SK.bind (formerResSortSh_SK cvT.type) (fun o => ?_)
  rcases o with _ | s
  · exact SK.pure _
  · exact SK.bind (readLevelM_SK s) (fun l => SK.pure _)

theorem memberNeverZero_SK (p : Ind.BlockShape) (mi : Nat) :
    SK (memberNeverZero (σ := σ) p mi) := by
  unfold memberNeverZero
  split <;> first
    | exact SK.pure _
    | exact SK.bind (formerZ_SK _) (fun z => SK.pure _)

theorem blockCapsAt_split' (p : Ind.BlockShape) (mi : Nat) (isRec : Bool) :
    blockCapsAt (σ := σ) p mi isRec
      = (memberNeverZero p mi >>= fun nz => pure (ConLecheX86.Link.Ind.blockCapsAtP p mi isRec nz)) := by
  unfold blockCapsAt ConLecheX86.Link.Ind.blockCapsAtP
  congr 1; funext nz
  cases h : p.members[mi]? with
  | none => rfl
  | some ms =>
    dsimp only
    cases hc : ms.ctors with
    | nil => rfl
    | cons c cs => cases cs <;> rfl

theorem blockCapsAt_SK (p : Ind.BlockShape) (mi : Nat) (isRec : Bool) :
    SK (blockCapsAt (σ := σ) p mi isRec) := by
  rw [blockCapsAt_split']
  exact SK.bind (memberNeverZero_SK p mi) (fun nz => SK.pure _)

/-! ## The same chain under `GB` -/

variable (L : StLaws σ)
include L

theorem viewSort_GB (h : Handle) : GB (viewSort (σ := σ) h) := by
  unfold viewSort
  refine GB.getStore L (fun st => ?_)
  split <;> exact GB.pure L _

theorem readLevelM_GB (h : Handle) : GB (readLevelM (σ := σ) h) := by
  unfold readLevelM
  refine GB.getStore L (fun st => ?_)
  split <;> first | exact GB.pure L _ | exact GB.fail L _

theorem piResult_GB : ∀ (fuel : Nat) (h : Handle), GB (piResult (σ := σ) fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; rw [piResult]; exact GB.fail L _
  | succ fuel ih =>
    intro h
    rw [piResult]
    refine GB.bind L (tagOf_GB L h) (fun t => ?_)
    split
    · refine GB.bind L (viewBind_GB L h) (fun o => ?_)
      rcases o with _ | ⟨dom, b⟩
      · exact GB.failDanglingE L
      · exact ih b
    · exact GB.pure L _

theorem formerResSortSh_GB (ty : Handle) : GB (formerResSortSh (σ := σ) ty) := by
  unfold formerResSortSh
  refine GB.bind L (piResult_GB L _ ty) (fun pr => ?_)
  refine GB.bind L (tagOf_GB L pr) (fun t => ?_)
  split
  · refine GB.bind L (viewSort_GB L pr) (fun o => ?_)
    rcases o with _ | s
    · exact GB.failDanglingE L
    · exact GB.pure L _
  · exact GB.pure L _

theorem formerZ_GB (cvT : CValH) : GB (formerZ (σ := σ) cvT) := by
  unfold formerZ
  refine GB.bind L (formerResSortSh_GB L cvT.type) (fun o => ?_)
  rcases o with _ | s
  · exact GB.pure L _
  · exact GB.bind L (readLevelM_GB L s) (fun l => GB.pure L _)

theorem memberNeverZero_GB (p : Ind.BlockShape) (mi : Nat) :
    GB (memberNeverZero (σ := σ) p mi) := by
  unfold memberNeverZero
  split <;> first
    | exact GB.pure L _
    | exact GB.bind L (formerZ_GB L _) (fun z => GB.pure L _)

/-- Through the same law-free equation as `blockCapsAt_SK`: the never-zero read, then a pure record. -/
theorem blockCapsAt_GB (p : Ind.BlockShape) (mi : Nat) (isRec : Bool) :
    GB (blockCapsAt (σ := σ) p mi isRec) := by
  rw [blockCapsAt_split']
  exact GB.bind L (memberNeverZero_GB L p mi) (fun nz => GB.pure L _)

end BumpCaps

/-- **The caps call leaves the model state alone.** What a loop body needs so that the cut's
`m.σ = Nat.repeat bumpGen m.cs.length σf` survives it. -/
theorem blockCapsAt_state_eq_tier (T : TierI) {p : Ind.BlockShape} {mi : Nat} {isRec : Bool}
    {s s' : RState} {c : IndCapsH}
    (h : @blockCapsAt RState T.I p mi isRec s = .ok (c, s')) : s' = s :=
  letI : IndCtx RState := T.I
  blockCapsAt_SK p mi isRec s s' c h

/-- **A caps run that happened at `n` bumps, read back at the unbumped state**, with that state returned:
`indBE_exit`'s `hCA` reads the caps at `σf` while the loop body runs them at
`g.σ = Nat.repeat bumpGen g.cs.length σf`. -/
theorem blockCapsAt_unbump_tier (T : TierI) (p : Ind.BlockShape) (mi : Nat) (isRec : Bool) (n : Nat)
    {s s' : RState} {c : IndCapsH}
    (h : @blockCapsAt RState T.I p mi isRec
        (Nat.repeat (@IndCtx.bumpGen RState T.I) n s) = .ok (c, s')) :
    @blockCapsAt RState T.I p mi isRec s = .ok (c, s) := by
  letI : IndCtx RState := T.I
  obtain ⟨s₀, -, h0⟩ :=
    GB.of_repeatN (tierStLaws T) (blockCapsAt_GB (tierStLaws T) p mi isRec) h
  have hs : s₀ = s := blockCapsAt_SK p mi isRec s s₀ c h0
  rw [hs] at h0
  exact h0

end ConLecheX86.Prove.F11.Blk.IIns
