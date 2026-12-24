import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor

set_option maxRecDepth 16384 in
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.ib_class_read_minor := by rfl

end ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
