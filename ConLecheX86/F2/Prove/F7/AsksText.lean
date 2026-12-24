import ConLecheX86.F2.Prove.F7.AsksCode
import ConLecheX86Text.Version30

open Kraken.X64

namespace ConLecheX86.F2.Prove.F7.Asks

set_option maxRecDepth 8192 in
theorem code_eq_text : ConLecheX86.Text.Version30.fn.asks = code := by rfl

end ConLecheX86.F2.Prove.F7.Asks
