import ConLecheX86.Prove.F9.PinsC.PinMatches
import ConLecheX86Text.F9PinsC1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F9.LpsEq (lpsEqC)

namespace ConLecheX86.Prove.F9.PinsC.PinMatches

/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F9PinsC1.fn.pin_matches := by rfl

variable [XHost]

theorem pin_matches_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9PinsC1.fn.pin_matches k)
    (hlps : lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq")) :
    pinMatchesC.Meets 0 (Kraken.Labels.label! "pin_matches") :=
  pinMatches_meets_code (code_eq_text ▸ hk) hlps

end ConLecheX86.Prove.F9.PinsC.PinMatches
