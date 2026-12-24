import ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Code

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_gen_rec_check := by rfl

end ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck
