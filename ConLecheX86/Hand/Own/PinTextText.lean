import ConLecheX86.Hand.Own.PinText
import ConLecheX86.Hand.PinTie.BodyText

open Kraken.X64

namespace ConLecheX86.Hand.Own.PinText

open ConLecheX86.Hand.Own.PinConst (pnLen)
open ConLecheX86.Hand.Own.PinCarve (quadDir blockDirs wordBytes wordBytes_length)

/-- **The block's directives are the pin block of the words.** -/
theorem body_eq : ConLecheX86.Text.PinData_7dff9c53.body = blockDirs pnWords := ConLecheX86.Hand.PinTie.body_eq

end ConLecheX86.Hand.Own.PinText
