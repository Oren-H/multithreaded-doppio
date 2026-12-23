import ConLecheX86.Hand.Own.PinText
import ConLecheX86.Hand.Own.StrongCarve
import ConLecheX86.Hand.PinTie.Pins3
import ConLecheX86.Hand.PinTie.Final
import ConLecheX86.Hand.PinTie.NoStr

open Kraken.X64

namespace ConLecheX86.Hand.Own.PinTieText

open ConLecheX86.Hand.PinTie
open ConLecheX86.Hand.Own.PinText (pnWords pins3 pins3_length)
open ConLecheX86.Hand.Own.StrongCarve (PinTie)

/-- **The text's pin block is tied to con-leche's pin list.** -/
theorem pinTie : PinTie pnWords (buf5 dump0 dump1 dump2 dump3 dump4) where
  bytes := pins3_buf5
  size := by
    rw [← pins3_buf5, ConLecheX86.Prove.F1.bytesU_length, pins3_length]
  pins := pinsOfBuf_text
  noStr := pinsNoStr_natOpPinSets

end ConLecheX86.Hand.Own.PinTieText
