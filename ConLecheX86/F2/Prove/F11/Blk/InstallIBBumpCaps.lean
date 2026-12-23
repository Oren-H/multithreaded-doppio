import ConLecheX86.F2.Prove.F11.Blk.InstallIBBumpRecs
import ConLecheX86.M4b.Proof.Install
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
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
import ConLecheX86.Prove.F11.Blk.InstallIBBumpCaps

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Link.Rerun

namespace ConLecheX86.F2.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.IIns

section BumpCaps

variable {σ : Type} [IndCtx σ]

/-! ## The two leaves of this path that the recursors' path does not have -/

/-! ## The walk and the reads above it, under `SK` -/

/-! ## The same chain under `GB` -/

variable (L : StLaws σ)
include L

end BumpCaps

/-- **The caps call leaves the model state alone.** What a loop body needs so that the cut's
`m.σ = Nat.repeat bumpGen m.cs.length σf` survives it. -/
theorem blockCapsAt_state_eq_tier (T : TierI) {p : Ind.BlockShape} {mi : Nat} {isRec : Bool}
    {s s' : RState} {c : IndCapsH}
    (h : @blockCapsAt RState T.I p mi isRec s = .ok (c, s')) : s' = s :=
  letI : IndCtx RState := T.I
  ConLecheX86.Prove.F11.Blk.IIns.blockCapsAt_SK p mi isRec s s' c h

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
    ConLecheX86.Prove.F11.Blk.IIns.GB.of_repeatN (tierStLaws T) (ConLecheX86.Prove.F11.Blk.IIns.blockCapsAt_GB (tierStLaws T) p mi isRec) h
  have hs : s₀ = s := ConLecheX86.Prove.F11.Blk.IIns.blockCapsAt_SK p mi isRec s s₀ c h0
  rw [hs] at h0
  exact h0

end ConLecheX86.F2.Prove.F11.Blk.IIns
