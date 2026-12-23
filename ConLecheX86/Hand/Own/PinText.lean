import ConLecheX86.Hand.PinTie.Body
import ConLecheX86.Hand.Own.PinBlock
import ConLecheX86.Prove.F1.Line

open Kraken.X64

namespace ConLecheX86.Hand.Own.PinText

open ConLecheX86.Hand.Own.PinConst (pnLen)
open ConLecheX86.Hand.Own.PinCarve (quadDir blockDirs wordBytes wordBytes_length)

/-- The number of `.quad` words of the pin data. -/
def pnWordCount : Nat := 551643

/-- The pin data's words, as the text holds them (`body_eq`). -/
noncomputable def pnWords : List Int64 := ConLecheX86.Hand.PinTie.pinWords

theorem pnWords_length : pnWords.length = pnWordCount := ConLecheX86.Hand.PinTie.pinWords_length

/-- **The block's directives are the pin block of the words.** -/
theorem body_eq : ConLecheX86.Text.PinData_7dff9c53.body = blockDirs pnWords := ConLecheX86.Hand.PinTie.body_eq

/-- **The pin bytes of the text**: the first `pnLen` bytes of the words at `pn_data__bytes`. -/
noncomputable def pins3 : List (BitVec 8) := (wordBytes pnWords).take pnLen

theorem pins3_length : pins3.length = pnLen := by
  rw [pins3, List.length_take, wordBytes_length, pnWords_length]
  decide

/-- The pin bytes as the model reads them. -/
noncomputable def pinB : ByteArray := ⟨⟨ConLecheX86.Prove.F1.bytesU pins3⟩⟩

end ConLecheX86.Hand.Own.PinText
