import Doppio.Headline.FromStatement
import Doppio.Bytes.Binary.Layer
import Doppio.Bytes.Binary.Sha
import ConLecheX86.Check.FinalTwoStepOwn

/-!
# The theorem about the checker's binary

`sound`: the statement `Soundness` (`Doppio/Headline/Statement.lean`) for the binary `Doppio.binary`, which is the file with the
SHA-256 below. It has one hypothesis, that Lean is a 64-bit build. The theorem about the two calls of the checker's text is
`ConLecheX86.Check.Final.version26_two_step_own`; the text is the one that `ConLecheX86Text/Version26.lean` reads, by its
sha256, and the binary is made of it and of the start code (`checker/start/`). The theorem says that every run comes to its
exit; it does not say after how many steps.
-/

namespace Doppio

/-- **The binary answers 0 only for a file that has a model and that con-leche's plain checking function accepts.** (The names in the statement are written in full, from the
root, so that no other declaration can take their place.) -/
theorem sound.{w} (h64 : _root_.System.Platform.numBits = 64) :
    _root_.Doppio.Soundness.{w} _root_.Doppio.binary 0x4097a221cb1c196fa927dec6e09d260af736efa1080a9ab58b7b9bb9fb844dcb :=
  binaryLayer.soundness_of_own binary_sha256 h64 ConLecheX86.Check.Final.version26_two_step_own

end Doppio
