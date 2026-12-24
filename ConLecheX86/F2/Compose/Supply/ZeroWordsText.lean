import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.F2.Compose.Placed3.Part4

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.ZeroWords

/-- The file begins with the routine. -/
theorem text_split : ConLecheX86.Text.Version26.fn.cap_zero_side = ConLecheX86.Prove.Cap16.ZeroSide.code ++
    ConLecheX86.Text.Version26.fn.cap_zero_side.drop ConLecheX86.Prove.Cap16.ZeroSide.code.length := by rfl

variable [XHost]

/-- **`cap_zero_words` meets its contract**, from the placement of its file. -/
theorem zero_words_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.cap_zero_side k) :
    ConLecheX86.Prove.Cap16.ZeroSide.zwC.Meets 0 (Kraken.Labels.label! "cap_zero_words") := by
  rw [text_split] at hk
  exact ConLecheX86.Prove.Cap16.ZeroSide.zw_meets_code hk.append_left

/-- **The same on every host of the whole text.** -/
theorem zero_words {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro] :
    ConLecheX86.Prove.Cap16.ZeroSide.zwC.Meets 0 (Kraken.Labels.label! "cap_zero_words") :=
  let ⟨_, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_cap_zero_side
  zero_words_meets h

theorem zeroOK_of (ro : Program) [HostOf ConLecheX86.Text.Version26.code ro] : ZeroOK := ⟨zero_words (ro := ro)⟩

instance [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] : ZeroOK := zeroOK_of ConLecheX86.Text.Version26.rodata

end ConLecheX86.F2.Compose.Supply.ZeroWords
