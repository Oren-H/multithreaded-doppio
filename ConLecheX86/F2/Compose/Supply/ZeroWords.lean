import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.Cap16.ZeroSide.Words
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.ZeroWords

variable [XHost]

/-- The host holds a `cap_zero_words` that meets its contract. -/
class ZeroOK : Prop where
  out : ConLecheX86.Prove.Cap16.ZeroSide.zwC.Meets 0 (Kraken.Labels.label! "cap_zero_words")

end ConLecheX86.F2.Compose.Supply.ZeroWords
