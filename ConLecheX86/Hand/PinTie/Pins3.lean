import ConLecheX86.Hand.Own.PinText
import ConLecheX86.Hand.PinTie.Words
import ConLecheX86.Hand.PinTie.Final

open Kraken.X64

namespace ConLecheX86.Hand.PinTie

/-- **The text's pin bytes are the five dumps, each after its length.** -/
theorem pins3_buf5 :
    ConLecheX86.Prove.F1.bytesU ConLecheX86.Hand.Own.PinText.pins3 = buf5 dump0 dump1 dump2 dump3 dump4 := by
  rw [ConLecheX86.Hand.Own.PinText.pins3, ConLecheX86.Hand.Own.PinText.pnWords,
    ConLecheX86.Hand.Own.PinCarve.wordBytes, ConLecheX86.Hand.Own.PinConst.pnLen]
  exact pinWords_buf5

end ConLecheX86.Hand.PinTie
