import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F7.ProjFieldCode

open Kraken.X64

namespace ConLecheX86.F2.Prove.F7.ProjField

set_option maxRecDepth 100000 in
theorem code_eq_text : ConLecheX86.Text.Version14.fn.proj_field = (code ++ ConLecheX86.F2.Prove.F7.ProjFieldOf.code) ++ ConLecheX86.F2.Prove.F7.ProjFieldHead.code := by rfl

end ConLecheX86.F2.Prove.F7.ProjField
