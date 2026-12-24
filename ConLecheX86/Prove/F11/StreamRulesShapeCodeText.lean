import ConLecheX86.Prove.F11.StreamRulesShapeCode
import ConLecheX86Text.F11Stream1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.StreamRulesShapeCode

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F11Stream1.fn.ib_stream_rules_shape := by rfl

end ConLecheX86.Prove.F11.StreamRulesShapeCode
