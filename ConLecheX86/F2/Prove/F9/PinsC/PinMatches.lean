import ConLecheX86.Prove.F9.PinsC.PinMatches
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.F9.PinsC.PinMatchesText

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.PinsC.PinMatches

variable [XHost]

theorem text_eq : ConLecheX86.Text.F2.fn.pin_matches = ConLecheX86.Text.F9PinsC1.fn.pin_matches :=
  ConLecheX86.F2.Tie.Checker5_pin_matches_f2.trans ConLecheX86.Compose.CutTieC3.F9PinsC1_pin_matches_c3

theorem pin_matches_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pin_matches k)
    (hlps : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq")) :
    ConLecheX86.Prove.F9.PinsC.pinMatchesC.Meets 0 (Kraken.Labels.label! "pin_matches") :=
  ConLecheX86.Prove.F9.PinsC.PinMatches.pin_matches_meets (text_eq ▸ hk) hlps

end ConLecheX86.F2.Prove.F9.PinsC.PinMatches
