import X86ArmBinary.All
import X86ArmBinary.Sha
import X86ArmRelease.Headline

/-!
# The theorem about the binary `doppio-arm`, with one premise

`doppio_arm_of`: the statement `ArmSoundness` holds of the bytes of `arm/bin/doppio-arm`, if the release's statement about
the two calls holds of the release's text. The release proves that statement (`version37_two_step_own`), and `Final.lean`
puts it in. Everything that has to be computed of the binary, Lean's kernel has computed here: the translation of the whole
text, that the bytes of the file hold it, and the SHA-256 of the file (`X86ArmBinary/`, written by `arm/kernel.sh`).
-/

namespace X86Arm.Release

open ConLecheX86.Text ConLecheX86.Check.Strong

theorem doppio_arm_of.{w} (h : TwoStepStatementOf Version37.code Version37.rodata)
    (h64 : System.Platform.numBits = 64) : ArmSoundness.{w} Binary.file Binary.digest := by
  obtain ⟨live, q, pos, hq, hh⟩ := Binary.holds
  exact soundness_of_holds h h64 hq hh Binary.file_order Binary.file_sha256

#print axioms doppio_arm_of

end X86Arm.Release
