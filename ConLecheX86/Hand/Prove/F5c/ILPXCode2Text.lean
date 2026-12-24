import ConLecheX86.Hand.Prove.F5c.ILPXCode2
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.Prove.F5c.ILPXCode2

set_option maxRecDepth 8192

/-- The blocks are the reader's reading of `inst_lparams_x.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.inst_lparams_x := by rfl

end ConLecheX86.Hand.Prove.F5c.ILPXCode2
