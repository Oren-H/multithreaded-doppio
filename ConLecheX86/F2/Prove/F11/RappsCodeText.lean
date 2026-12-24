import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F11.RappsCode
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.RappsCode

set_option maxRecDepth 16384 in
theorem code_eq_text : code = ConLecheX86.Text.Version37.fn.ib_replace_apps := by rfl

end ConLecheX86.F2.Prove.F11.RappsCode
