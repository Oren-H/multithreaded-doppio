import ConLecheX86.Hand.Prove.F7.DomMatch.Code
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.Prove.F7.DomMatch.Code

/-- The blocks are the reader's reading of the pinned text's `dom_match.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.dom_match := by rfl

end ConLecheX86.Hand.Prove.F7.DomMatch.Code
