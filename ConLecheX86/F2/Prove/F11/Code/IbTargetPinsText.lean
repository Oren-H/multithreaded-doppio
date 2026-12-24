import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F11.Code.IbTargetPins

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.Code.IbTargetPins

set_option maxRecDepth 16384 in
/-- The blocks are the reader's reading of the text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version37.fn.ib_target_pins := by rfl

end ConLecheX86.F2.Prove.F11.Code.IbTargetPins
