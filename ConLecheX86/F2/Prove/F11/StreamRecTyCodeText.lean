import ConLecheX86.F2.Prove.F11.StreamRecTyCode
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.StreamRecTyCode

/-- The blocks are the text's `ib_rec_ty_check.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.ib_rec_ty_check := by rfl

end ConLecheX86.F2.Prove.F11.StreamRecTyCode
