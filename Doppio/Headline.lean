import Doppio.Headline.FromStatement
import Doppio.Bytes.Binary.Layer
import Doppio.Bytes.Binary.Sha
import ConLecheX86.Check.FinalTwoStepOwn

/-!
# The theorem about the checker's binary

`sound`: the statement `Soundness` (`Doppio/Headline/Statement.lean`) for the binary `Doppio.binary`, which is the file with the
SHA-256 below. It has one hypothesis, that Lean is a 64-bit build. The theorem about the two calls of the checker's text is
`ConLecheX86.Check.Final.version30_two_step_own`; the text is the one that `ConLecheX86Text/Version30.lean` reads, by its
sha256, and the binary is made of it and of the start code (`checker/start/`). The theorem says that every run comes to its
exit; it does not say after how many steps.
-/

namespace Doppio

/-- **The binary answers 0 only for a file that has a model and that con-leche's plain checking function accepts.** (The names in the statement are written in full, from the
root, so that no other declaration can take their place.) -/
theorem sound.{w} (h64 : _root_.System.Platform.numBits = 64) :
    _root_.Doppio.Soundness.{w} _root_.Doppio.binary 0xdf09bdbc53afcf2b879686e6062595da6fd3d7dbe3d4b8b674f1fc7f8c95506e :=
  binaryLayer.soundness_of_own binary_sha256 h64 ConLecheX86.Check.Final.version30_two_step_own

end Doppio
