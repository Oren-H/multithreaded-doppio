import X86ArmRelease.Headline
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

/-- **What `translateWhole` makes of the release's start code and text**: its process ends with the exit status 0 only if
con-leche's checking function accepts the bytes of the file that the command line names. -/
theorem process_own (h64 : System.Platform.numBits = 64) {live : Nat → Live} {L : LabelLive} {q : AProg}
    (hq : translateWhole live L Start.code Start.rodata Version37.code Version37.rodata = some q) : ArmProcess q :=
  process_of ConLecheX86.Check.Final.version37_two_step_own h64 hq

/-- **The statement about a program file for AArch64**, for a file that the check finds to hold what `translateWhole` makes
of the release's start code and text. -/
theorem soundness_own.{w} (h64 : System.Platform.numBits = 64) {live : Nat → Live} {L : LabelLive} {q : AProg}
    (hq : translateWhole live L Start.code Start.rodata Version37.code Version37.rodata = some q) {f : Doppio.File} {m}
    (hc : Bytes.check f q m = true) (ho : Bytes.inOrder f.loaded = true) {digest : Nat} (hd : f.sha256 = digest) :
    ArmSoundness.{w} f digest :=
  soundness_of ConLecheX86.Check.Final.version37_two_step_own h64 hq hc ho hd

#print axioms arm_own
#print axioms process_own
#print axioms soundness_own

end X86Arm.Release
