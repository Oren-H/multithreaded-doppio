import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.Code
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

set_option maxRecDepth 8192 in
/-- The blocks are the text of `names_consts.s`. -/
theorem code_eq_text : topCode ++ goCode ++ childCode = ConLecheX86.Text.Version29.fn.names_consts := by rfl

end ConLecheX86.Hand.F2.Prove.Kept.NamesConsts
