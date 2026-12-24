import ConLecheX86Text.Version37
import ConLecheX86.Hand.Prove.F7.DomMatch.Knot0
import ConLecheX86.Hand.Prove.F7.DomMatch.Code0Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open ConLecheX86.Model

namespace ConLecheX86.Hand.Prove.F7.DomMatch

open ConLecheX86.F2.Prove.F7 (KView)
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (goC_meets_code go0C_meets_code)
open ConLecheX86.Hand.Prove.F7.DomMatch.Code (codeG code_eq_text)
open ConLecheX86.Hand.Prove.F7.DomMatch.Code0 (code0 code0_eq_text)

variable [XHost]

/-- **`dom_match_go0` meets `domMatchGo0FK V nd`** (reservation 0), for every view and every stack need, on every
host that holds the texts of `dom_match.s` and `dom_match_go0.s`. -/
theorem domMatchGo0K_meets {k k0 : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.dom_match k)
    (hk0 : XInfixAt ConLecheX86.Text.Version37.fn.dom_match_go0 k0) (V : KView) {nd : Nat} :
    (domMatchGo0FK V nd).Meets 0 (Kraken.Labels.label! "dom_match_go0") := by
  have hk' : XInfixAt codeG k := by rw [show codeG = ConLecheX86.Text.Version37.fn.dom_match from code_eq_text]; exact hk
  have hk0' : XInfixAt code0 k0 := by
    rw [show code0 = ConLecheX86.Text.Version37.fn.dom_match_go0 from code0_eq_text]; exact hk0
  exact domMatchGo0FK_of_go0C (go0C_meets_code hk0' (goC_meets_code hk' (armsOK hk')))

end ConLecheX86.Hand.Prove.F7.DomMatch
