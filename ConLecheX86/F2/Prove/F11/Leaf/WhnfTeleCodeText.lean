import ConLecheX86.F2.Prove.F11.Leaf.WhnfTeleCode
import ConLecheX86Text.Version30

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Leaf.WhnfTeleCode

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.ib_whnf_tele := by rfl

end ConLecheX86.F2.Prove.F11.Leaf.WhnfTeleCode
