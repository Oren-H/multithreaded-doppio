import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F7.Field16.Code

open Kraken.X64

namespace ConLecheX86.F2.Prove.F7.ProjField16

set_option maxRecDepth 100000 in
theorem code_eq_text : ConLecheX86.Text.Version26.fn.proj_field = code ++ ConLecheX86.F2.Prove.F7.ProjFieldHead16.code := by rfl

end ConLecheX86.F2.Prove.F7.ProjField16
