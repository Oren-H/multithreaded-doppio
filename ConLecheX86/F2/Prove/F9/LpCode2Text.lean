import ConLecheX86.F2.Prove.F9.LpCode2
import ConLecheX86.Hand.Prove.Lpu2.TopCodeText
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F9.LpCode

set_option maxRecDepth 8192

/-- The blocks are the reader's reading of the text of the file (by `rfl`): the file's entry is the text's
(`Lpu2.TopCode.codeTop`, the entry with the second dictionary's calls); `lp_go`'s and `lp_go_set`'s blocks are these; behind them the end that no run reaches. -/
theorem code_eq_text : ConLecheX86.Text.Version29.fn.all_lparams_defined =
    (ConLecheX86.Hand.Prove.Lpu2.TopCode.codeTop ++ codeGo) ++ codeSet ++ ConLecheX86.Hand.Prove.Lpu2.TopCode.codeEnd := by rfl

end ConLecheX86.F2.Prove.F9.LpCode
