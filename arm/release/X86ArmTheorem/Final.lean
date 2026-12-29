import X86ArmTheorem.Binary
import ConLecheX86.Check.FinalTwoStepOwn

/-!
# The theorem about the binary `doppio-arm`

Building this file builds the whole proof of the release, and the parts of the binary with the release's own module of the
text (`arm/kernel.sh --release`).
-/

namespace X86Arm.Release

/-- **The program file `arm/bin/doppio-arm`, run on AArch64, answers 0 only for a file that has a model.** -/
theorem doppio_arm_sound.{w} (h64 : System.Platform.numBits = 64) : ArmSoundness.{w} Binary.file Binary.digest :=
  doppio_arm_of ConLecheX86.Check.Final.version37_two_step_own h64

#print axioms doppio_arm_sound

end X86Arm.Release
