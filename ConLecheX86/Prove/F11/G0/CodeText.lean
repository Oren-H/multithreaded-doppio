import ConLecheX86.Prove.F11.G0.Code
import ConLecheX86Text.F11G0_1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.G0.AllocCode

/-- The blocks are the reader's reading of `ib_alloc.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.F11G0_1.fn.ib_alloc := by rfl

end ConLecheX86.Prove.F11.G0.AllocCode

namespace ConLecheX86.Prove.F11.G0.NameNodupCode

/-- The blocks are the reader's reading of `ib_name_nodup.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.F11G0_1.fn.ib_name_nodup := by rfl

end ConLecheX86.Prove.F11.G0.NameNodupCode
