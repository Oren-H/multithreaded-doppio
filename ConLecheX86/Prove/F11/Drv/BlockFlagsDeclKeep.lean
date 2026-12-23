import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.Drv.DeclKeep

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.DeclKeepA (DK)

variable (T : TierI)

/-! ## The two monadic steps: a store read and a pure answer -/

/-- **A level read-back keeps the words**: `readLevelM` is `getStore` and then `pure` or `fail`. -/
theorem dk_readLevelM (h : Handle) : DK (@readLevelM RState T.I h) := by
  letI : IndCtx RState := T.I
  unfold readLevelM
  refine DK.bind (ConLecheX86.Prove.F11.DeclKeepA.dk_getStore T) (fun st => ?_)
  split
  · exact DK.pure _
  · exact DK.fail _

/-- **The environment's table look-up keeps the words**: `EnvV.findTable?` is `getStore` and then `pure`. -/
theorem dk_findTableQ (fe : EnvV) (n : Handle) :
    DK (@ConLecheX86.Model.EnvV.findTable? RState T.I fe n) := by
  letI : IndCtx RState := T.I
  unfold ConLecheX86.Model.EnvV.findTable?
  exact DK.bind (ConLecheX86.Prove.F11.DeclKeepA.dk_getStore T) (fun _ => DK.pure _)

/-! ## The four checks -/

/-- **One member's flags**: three `let`s over the SHAPE's own fields and three guards, no monadic step. -/
theorem dk_memberFlagsCheck (p : BlockShape) (isRec : Bool) (i : Nat) (ms : MemberShape)
    (f : ConLeche.IndFlags) : DK (@memberFlagsCheck RState p isRec i ms f) := by
  unfold memberFlagsCheck
  dsimp only
  refine DK.ite (DK.fail _) ?_
  refine DK.ite (DK.fail _) ?_
  exact DK.ite (DK.fail _) (DK.pure _)

/-- **The members' flags, pairwise from position `i`**: `memberFlagsCheck` then the tail, stopping at the
shorter list. -/
theorem dk_membersFlagsCheck (p : BlockShape) (isRec : Bool) :
    ∀ (i : Nat) (ms : List MemberShape) (fs : List ConLeche.IndFlags),
      DK (@membersFlagsCheck RState p isRec i ms fs) := by
  intro i ms
  induction ms generalizing i with
  | nil =>
    intro fs
    exact DK.pure _
  | cons m rest ih =>
    intro fs
    cases fs with
    | nil => exact DK.pure _
    | cons f fs' =>
      rw [membersFlagsCheck.eq_1]
      exact DK.bind (dk_memberFlagsCheck p isRec i m f) (fun _ => ih (i + 1) fs')

/-- **Is the declared `hasLargeElim` allowed**: guards, and the sort's level read back where the flag is on and
the block is not impredicative. -/
theorem dk_largeElimFlagOk (p : BlockShape) (f0 : ConLeche.IndFlags) :
    DK (@largeElimFlagOk RState T.I p f0) := by
  letI : IndCtx RState := T.I
  unfold largeElimFlagOk
  refine DK.ite ?_ (DK.pure _)
  refine DK.ite (DK.pure _) ?_
  refine DK.bind (dk_readLevelM T _) (fun l => ?_)
  exact DK.ite (DK.pure _) (DK.pure _)

/-- **The outside classes' flags**: a walk over `Ms` whose only monadic step is the table look-up. -/
theorem dk_majorsFlagsCheck (p : BlockShape) (f0 : ConLeche.IndFlags) (fe : EnvV) :
    ∀ Ms : List TargetMajor, DK (@majorsFlagsCheck RState T.I p f0 fe Ms) := by
  letI : IndCtx RState := T.I
  intro Ms
  induction Ms with
  | nil => exact DK.pure _
  | cons M Ms ih =>
    rw [majorsFlagsCheck.eq_2]
    split
    · exact ih
    · refine DK.ite (DK.fail _) ?_
      refine DK.ite ?_ ih
      refine DK.bind (dk_findTableQ T fe _) (fun o => ?_)
      split
      · exact DK.fail _
      · exact ih

/-! ## The row's clause -/

theorem dk_blockFlagsCheck (p : BlockShape) (isRec : Bool) (Ms : List TargetMajor) (fe : EnvV) :
    DK (@blockFlagsCheck RState T.I p isRec Ms fe) := by
  letI : IndCtx RState := T.I
  unfold blockFlagsCheck
  split
  · exact DK.pure _
  · dsimp only
    refine DK.ite (DK.fail _) ?_
    refine DK.ite (DK.fail _) ?_
    refine DK.ite (DK.fail _) ?_
    refine DK.ite (DK.fail _) ?_
    refine DK.bind (dk_largeElimFlagOk T p _) (fun ok => ?_)
    refine DK.ite (DK.fail _) ?_
    exact DK.bind (dk_membersFlagsCheck p isRec _ _ _) (fun _ => dk_majorsFlagsCheck T p _ fe Ms)

/-! ## The search rules (SCOPED: a plain rule leaks into every importer, a local one does not travel) -/

open ConLecheX86.Prove.F11.DeclKeepA in
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_readLevelM)
open ConLecheX86.Prove.F11.DeclKeepA in
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_findTableQ)
open ConLecheX86.Prove.F11.DeclKeepA in
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_memberFlagsCheck)
open ConLecheX86.Prove.F11.DeclKeepA in
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_membersFlagsCheck)
open ConLecheX86.Prove.F11.DeclKeepA in
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_largeElimFlagOk)
open ConLecheX86.Prove.F11.DeclKeepA in
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_majorsFlagsCheck)
open ConLecheX86.Prove.F11.DeclKeepA in
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_blockFlagsCheck)

end ConLecheX86.Prove.F11.Drv.DeclKeep
