import ConLecheX86.F2.Prove.F7.Ira.Code
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.Ira.Code

open_if_ns ConLecheX86.Prove.F7.Ira.Code ConLecheX86.Prove.F7 ConLecheX86.Prove

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.iota_rec_at := by rfl

end ConLecheX86.F2.Prove.F7.Ira.Code
