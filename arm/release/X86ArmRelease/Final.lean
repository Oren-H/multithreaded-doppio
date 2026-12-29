import X86ArmRelease.Statement
import ConLecheX86.Check.FinalTwoStepOwn

/-!
# The two proofs joined

Building this file builds the whole proof of the release.
-/

namespace X86Arm.Release

open ConLecheX86.Text

/-- **What `translateText` makes of the release's text accepts nothing that con-leche's checking function does not.** -/
theorem arm_own {live : Nat → Live} {L : LabelLive} {q : AProg}
    (hq : translateText live L Version37.code Version37.rodata = some q) : ArmStatement q :=
  arm_of ConLecheX86.Check.Final.version37_two_step_own hq

#print axioms arm_own

end X86Arm.Release
