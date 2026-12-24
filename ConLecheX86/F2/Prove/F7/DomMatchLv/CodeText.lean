import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F7.DomMatchLv.Code

open Kraken.X64

namespace ConLecheX86.F2.Prove.F7.DomMatchLv.Code

set_option maxRecDepth 8192

/-- **The blocks are the text's.** -/
theorem code_eq_text : codeL ++ codeM = ConLecheX86.Text.Version30.fn.dom_match_lv := by rfl

end ConLecheX86.F2.Prove.F7.DomMatchLv.Code
