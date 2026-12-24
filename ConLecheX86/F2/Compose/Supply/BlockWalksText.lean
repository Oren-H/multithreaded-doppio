import ConLecheX86.F2.Compose.Supply.BlockWalks
import ConLecheX86.F2.Compose.Supply.ZeroWordsText

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.ZeroWords

variable [XHost]

theorem look_at (ro : Program) [HostOf ConLecheX86.Text.Version37.code ro] : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns :=
  haveI : ZeroOK := zeroOK_of ro
  look_ok

theorem clear_at (ro : Program) [HostOf ConLecheX86.Text.Version37.code ro] : ConLecheX86.F2.Prove.Walk.Wn.clearC.Meets 16 (Kraken.Labels.label! "wk_clear") :=
  haveI : ZeroOK := zeroOK_of ro
  clear_ok

end ConLecheX86.F2.Compose.Supply.ZeroWords
