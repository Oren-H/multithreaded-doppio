import ConLecheX86.Hand.Own.PreludeChars
import ConLecheX86.F2.Compose.ValuePrelude
import ConLecheX86.F2.Compose.ValuePreludeText

open Kraken.X64

namespace ConLecheX86.Hand.Own.PreludeBytes

set_option maxRecDepth 100000 in
/-- The prelude bytes of the written text are the UTF-8 encoding of `preChars`, character by character. -/
theorem bytesU_prelude3_eq :
    ConLecheX86.Prove.F1.bytesU ConLecheX86.F2.Compose.Value.prelude3 = preChars.flatMap String.utf8EncodeChar := by
  decide +kernel

/-- The prelude bytes of the written text, read as a `ByteArray`, are the UTF-8 bytes of con-leche's prelude text. -/
theorem preludeText_bytes :
    (⟨⟨ConLecheX86.Prove.F1.bytesU ConLecheX86.F2.Compose.Value.prelude3⟩⟩ : ByteArray)
      = ConLeche.Frontend.builtinPreludeText.toUTF8 :=
  toUTF8_of_bytes bytesU_prelude3_eq

end ConLecheX86.Hand.Own.PreludeBytes
