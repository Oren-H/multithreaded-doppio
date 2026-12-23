import Leap.Headline.FromStatement
import Leap.Bytes.Binary.Layer
import Leap.Bytes.Binary.Sha
import ConLecheX86.Check.FinalTwoStepOwn

/-!
# The theorem about the checker's binary

`sound`: the statement `Soundness` (`Leap/Headline/Statement.lean`) for the binary `Leap.binary`, which is the file with the
SHA-256 below. It has one hypothesis, that Lean is a 64-bit build. The theorem about the two calls of the checker's text is
`ConLecheX86.Check.Final.version14_two_step_own`; the text is the one that `ConLecheX86Text/Version14.lean` reads, by its
sha256, and the binary is made of it and of the start code (`checker/start/`). The theorem says that every run comes to its
exit; it does not say after how many steps.
-/

namespace Leap

/-- **The binary answers 0 only for a file that has a model and that con-leche's plain checking function accepts.** (The names in the statement are written in full, from the
root, so that no other declaration can take their place.) -/
theorem sound.{w} (h64 : _root_.System.Platform.numBits = 64) :
    _root_.Leap.Soundness.{w} _root_.Leap.binary 0xd59751742680a103be11f3cf18caf96f8db45ac655ac9820aaff255b9615757d :=
  binaryLayer.soundness_of_own binary_sha256 h64 ConLecheX86.Check.Final.version14_two_step_own

end Leap
