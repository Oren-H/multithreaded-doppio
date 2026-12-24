import ConLecheX86.F2.Prove.Walk.CtxCode
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.CtxCode

set_option maxRecDepth 8192

/-- The blocks are the reader's reading of `ctx.s` in the text. -/
theorem code_eq_text : code ++ ConLecheX86.F2.Prove.Ctx.PlaceCode.code = ConLecheX86.Text.Version29.fn.ctx := by rfl

end ConLecheX86.F2.Prove.Walk.CtxCode
