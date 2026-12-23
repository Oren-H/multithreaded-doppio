import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Head.WmCode

open Kraken.X64

namespace ConLecheX86.F2.Prove.Head.WmCode

set_option maxRecDepth 100000 in
/-- **The listing is the text's `wm_run.s`.** -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.wm_run := by rfl

end ConLecheX86.F2.Prove.Head.WmCode
