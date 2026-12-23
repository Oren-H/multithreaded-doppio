-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.NestState
import ConLecheX86.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Nest

namespace ConLecheX86.F2.Prove.F11.Drv
open_if_ns ConLecheX86.Prove.F11.Drv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv

/-! ## The model step of `ib_check_positivity` -/

section Model

variable {σ : Type} [IndCtx σ]

/-- M4b's `checkBlockPositivity` after its first line `blockNestCtx p`, at the
context `ctx` and holes `holes`. -/
noncomputable def posAt (mode : ConLeche.CheckMode) (fe : EnvV) (p : Ind.BlockShape) (ctx : Ind.NestCtx) (holes : List Handle) :
    Ind.AM σ (List (List (List Ind.NestFieldKind × Handle)) × Ind.NestState) := do
  nestUniformF2 ctx p.memberCtors
  let (outs, nsF2) ← nestRootF2 mode fe ctx holes p.memberCtors {} []
  let z ← zeroLevelF2
  let isProp := (← lvlEq? ctx.sort z) == some true
  checkAbsCtorSortsAllF2 mode fe ctx isProp p.memberCtors outs
  pure (outs, nsF2)

end Model

variable [XHost]

/-! ## The NCTX at a given `cw` -/

/-! ## The forms -/

section Forms

variable (T : TierI)

end Forms

end ConLecheX86.F2.Prove.F11.Drv
