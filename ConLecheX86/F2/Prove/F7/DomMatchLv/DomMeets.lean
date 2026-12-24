import ConLecheX86.F2.Prove.F7.DomMatchLv.DomBelow
import ConLecheX86.F2.Prove.F7.DomMatchLv.CodeText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (goC)

namespace ConLecheX86.F2.Prove.F7.DomMatchLv

open Code

variable [XHost]

/-- **`dom_match_lv` meets its contract**, from the text and `dom_match_go`. -/
theorem dom_match_lv_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.dom_match_lv k) (hgo : goC.Meets 0 (Kraken.Labels.label! "dom_match_go")) :
    dmLvC.Meets 0 (Kraken.Labels.label! "dom_match_lv") :=
  dm_meets_code (code_eq_text ▸ hk) hgo

end ConLecheX86.F2.Prove.F7.DomMatchLv
