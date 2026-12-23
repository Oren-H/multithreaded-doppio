import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.Prove.F11.BelowKeep.Arms
import ConLecheX86.Prove.F11.BelowKeep.ArmsAxioms
import ConLecheX86.Prove.F11.BelowKeep.Base
import ConLecheX86.Prove.F11.BelowKeep.Blk.InstallDeclKeep
import ConLecheX86.Prove.F11.BelowKeep.BlockDelta
import ConLecheX86.Prove.F11.BelowKeep.Bodies
import ConLecheX86.Prove.F11.BelowKeep.ClassLiveRun
import ConLecheX86.Prove.F11.BelowKeep.ClassWalk
import ConLecheX86.Prove.F11.BelowKeep.DK
import ConLecheX86.Prove.F11.BelowKeep.Defeq
import ConLecheX86.Prove.F11.BelowKeep.Drv.CheckBlockDeclKeep
import ConLecheX86.Prove.F11.BelowKeep.EnvDecOK
import ConLecheX86.Prove.F11.BelowKeep.IndRoute
import ConLecheX86.Prove.F11.BelowKeep.IndRoute2
import ConLecheX86.Prove.F11.BelowKeep.Infer
import ConLecheX86.Prove.F11.BelowKeep.Iota
import ConLecheX86.Prove.F11.BelowKeep.IotaRead
import ConLecheX86.Prove.F11.BelowKeep.Levels
import ConLecheX86.Prove.F11.BelowKeep.M3a
import ConLecheX86.Prove.F11.BelowKeep.M3aShared
import ConLecheX86.Prove.F11.BelowKeep.M3c
import ConLecheX86.Prove.F11.BelowKeep.NatPins.Tier
import ConLecheX86.Prove.F11.BelowKeep.NatPins.Walk
import ConLecheX86.Prove.F11.BelowKeep.NestAnch
import ConLecheX86.Prove.F11.BelowKeep.NestAnchRead
import ConLecheX86.Prove.F11.BelowKeep.NestLiveC
import ConLecheX86.Prove.F11.BelowKeep.NestLiveClosed
import ConLecheX86.Prove.F11.BelowKeep.NestLivePos
import ConLecheX86.Prove.F11.BelowKeep.NestWalk
import ConLecheX86.Prove.F11.BelowKeep.PosWalk
import ConLecheX86.Prove.F11.BelowKeep.PropPW
import ConLecheX86.Prove.F11.BelowKeep.QuotAt
import ConLecheX86.Prove.F11.BelowKeep.QuotAtJoin
import ConLecheX86.Prove.F11.BelowKeep.QuotAtWalk
import ConLecheX86.Prove.F11.BelowKeep.Replace
import ConLecheX86.Prove.F11.BelowKeep.Shared
import ConLecheX86.Prove.F11.BelowKeep.Tier
import ConLecheX86.Prove.F11.BelowKeep.WhnfCore

open Kraken.X64

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeep
open ConLecheX86.Prove.F11.BelowKeep.ArmsKeep
open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.Blk.InstKeep
open ConLecheX86.Prove.F11.BelowKeep.IndRoute
open ConLecheX86.Prove.F11.BelowKeep.Bodies
open ConLecheX86.Prove.F11.BelowKeep.ClassLiveRun
open ConLecheX86.Prove.F11.BelowKeep.ClassWalk
open ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.Defeq
open ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeep
open ConLecheX86.Prove.F11.BelowKeep.TierLaw
open ConLecheX86.Prove.F11.BelowKeep.Infer
open ConLecheX86.Prove.F11.BelowKeep.Iota
open ConLecheX86.Prove.F11.BelowKeep.IotaRead
open ConLecheX86.Prove.F11.BelowKeep.Levels
open ConLecheX86.Prove.F11.BelowKeep.M3a
open ConLecheX86.Prove.F11.BelowKeep.M3aShared
open ConLecheX86.Prove.F11.BelowKeep.M3c
open ConLecheX86.Prove.F11.BelowKeep.NatPinsX
open ConLecheX86.Prove.F11.BelowKeep.NestAnch
open ConLecheX86.Prove.F11.BelowKeep.NestAnchRead
open ConLecheX86.Prove.F11.BelowKeep.NestLiveC
open ConLecheX86.Prove.F11.BelowKeep.NestWalk
open ConLecheX86.Prove.F11.BelowKeep.PosWalk
open ConLecheX86.Prove.F11.BelowKeep.PropPW
open ConLecheX86.Prove.F11.BelowKeep.QuotAtX
open ConLecheX86.Prove.F11.BelowKeep.PinnedX
open ConLecheX86.Prove.F11.BelowKeep.Replace
open ConLecheX86.Prove.F11.BelowKeep.Shared
open ConLecheX86.Prove.F11.BelowKeep.WhnfCore

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.BelowKeep.DKA (DKX)

variable (T : TierI)

/-! ## The two monadic steps: a store read and a pure answer -/

/-- **The environment's table look-up keeps the words**: `EnvV.findTable?` is `getStore` and then `pure`. -/
theorem dkx_findTableQ (fe : EnvV) (n : Handle) :
    DKX (@ConLecheX86.Model.EnvV.findTable? RState T.I fe n) := by
  letI : IndCtx RState := T.I
  unfold ConLecheX86.Model.EnvV.findTable?
  exact DKX.bind (ConLecheX86.Prove.F11.BelowKeep.DKA.dkx_getStore T) (fun _ => DKX.pure _)

/-! ## The four checks -/

/-- **One member's flags**: three `let`s over the SHAPE's own fields and three guards, no monadic step. -/
theorem dkx_memberFlagsCheck (p : BlockShape) (isRec : Bool) (i : Nat) (ms : MemberShape)
    (f : ConLeche.IndFlags) : DKX (@memberFlagsCheck RState p isRec i ms f) := by
  unfold memberFlagsCheck
  dsimp only
  refine DKX.ite (DKX.fail _) ?_
  refine DKX.ite (DKX.fail _) ?_
  exact DKX.ite (DKX.fail _) (DKX.pure _)

/-- **The members' flags, pairwise from position `i`**: `memberFlagsCheck` then the tail, stopping at the
shorter list. -/
theorem dkx_membersFlagsCheck (p : BlockShape) (isRec : Bool) :
    ∀ (i : Nat) (ms : List MemberShape) (fs : List ConLeche.IndFlags),
      DKX (@membersFlagsCheck RState p isRec i ms fs) := by
  intro i ms
  induction ms generalizing i with
  | nil =>
    intro fs
    exact DKX.pure _
  | cons m rest ih =>
    intro fs
    cases fs with
    | nil => exact DKX.pure _
    | cons f fs' =>
      rw [membersFlagsCheck.eq_1]
      exact DKX.bind (dkx_memberFlagsCheck p isRec i m f) (fun _ => ih (i + 1) fs')

/-- **Is the declared `hasLargeElim` allowed**: guards, and the sort's level read back where the flag is on and
the block is not impredicative. -/
theorem dkx_largeElimFlagOk (p : BlockShape) (f0 : ConLeche.IndFlags) :
    DKX (@largeElimFlagOk RState T.I p f0) := by
  letI : IndCtx RState := T.I
  unfold largeElimFlagOk
  refine DKX.ite ?_ (DKX.pure _)
  refine DKX.ite (DKX.pure _) ?_
  refine DKX.bind (ConLecheX86.Prove.F11.BelowKeep.DKA.dkx_readLevelM T _) (fun l => ?_)
  exact DKX.ite (DKX.pure _) (DKX.pure _)

/-- **The outside classes' flags**: a walk over `Ms` whose only monadic step is the table look-up. -/
theorem dkx_majorsFlagsCheck (p : BlockShape) (f0 : ConLeche.IndFlags) (fe : EnvV) :
    ∀ Ms : List TargetMajor, DKX (@majorsFlagsCheck RState T.I p f0 fe Ms) := by
  letI : IndCtx RState := T.I
  intro Ms
  induction Ms with
  | nil => exact DKX.pure _
  | cons M Ms ih =>
    rw [majorsFlagsCheck.eq_2]
    split
    · exact ih
    · refine DKX.ite (DKX.fail _) ?_
      refine DKX.ite ?_ ih
      refine DKX.bind (dkx_findTableQ T fe _) (fun o => ?_)
      split
      · exact DKX.fail _
      · exact ih

/-! ## The row's clause -/

theorem dkx_blockFlagsCheck (p : BlockShape) (isRec : Bool) (Ms : List TargetMajor) (fe : EnvV) :
    DKX (@blockFlagsCheck RState T.I p isRec Ms fe) := by
  letI : IndCtx RState := T.I
  unfold blockFlagsCheck
  split
  · exact DKX.pure _
  · dsimp only
    refine DKX.ite (DKX.fail _) ?_
    refine DKX.ite (DKX.fail _) ?_
    refine DKX.ite (DKX.fail _) ?_
    refine DKX.ite (DKX.fail _) ?_
    refine DKX.bind (dkx_largeElimFlagOk T p _) (fun ok => ?_)
    refine DKX.ite (DKX.fail _) ?_
    exact DKX.bind (dkx_membersFlagsCheck p isRec _ _ _) (fun _ => dkx_majorsFlagsCheck T p _ fe Ms)

/-! ## The search rules (SCOPED: a plain rule leaks into every importer, a local one does not travel) -/

open ConLecheX86.Prove.F11.BelowKeep.DKA in
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.DKA.dkx_readLevelM)
open ConLecheX86.Prove.F11.BelowKeep.DKA in
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_findTableQ)
open ConLecheX86.Prove.F11.BelowKeep.DKA in
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_memberFlagsCheck)
open ConLecheX86.Prove.F11.BelowKeep.DKA in
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_membersFlagsCheck)
open ConLecheX86.Prove.F11.BelowKeep.DKA in
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_largeElimFlagOk)
open ConLecheX86.Prove.F11.BelowKeep.DKA in
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_majorsFlagsCheck)
open ConLecheX86.Prove.F11.BelowKeep.DKA in
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_blockFlagsCheck)

end ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeep
