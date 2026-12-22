import Leap.Headline.FromStatement
import Leap.Bytes.Binary.Layer
import Leap.Bytes.Binary.Sha
import ConLecheX86.Check.FinalTwoStepOwn

/-!
# The theorem about the checker's binary

`sound`: the statement `Soundness` (`Leap/Headline/Statement.lean`) for the binary `Leap.binary`, which is the file with the
SHA-256 below. It has one hypothesis, that Lean is a 64-bit build. The theorem about the two calls of the checker's text is
`ConLecheX86.Check.Final.version9_two_step_own`; the text is the one that `ConLecheX86Text/Version9.lean` reads, by its
sha256, and the binary is made of it and of the start code (`checker/start/`). The theorem says that every run comes to its
exit; it does not say after how many steps.
-/

namespace Leap

/-- **The binary answers 0 only for a file that has a model and that con-leche's plain checking function accepts.** (The names in the statement are written in full, from the
root, so that no other declaration can take their place.) -/
theorem sound.{w} (h64 : _root_.System.Platform.numBits = 64) :
    _root_.Leap.Soundness.{w} _root_.Leap.binary 0x18f8a0cae7351e74e5b6744ef0838cc3a66738dc7f16bde618618b8f7e639059 :=
  binaryLayer.soundness_of_own binary_sha256 h64 ConLecheX86.Check.Final.version9_two_step_own

end Leap
