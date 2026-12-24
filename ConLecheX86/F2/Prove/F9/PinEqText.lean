import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F9.PinEqCode2

open Kraken.X64

namespace ConLecheX86.F2.Prove.F9.PinEq

set_option maxRecDepth 8192 in
theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.pin_eq := by rfl

end ConLecheX86.F2.Prove.F9.PinEq
