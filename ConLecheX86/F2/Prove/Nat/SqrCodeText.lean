import ConLecheX86.F2.Prove.Nat.SqrCode
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Nat.Sqr

set_option maxRecDepth 8192

/-- The blocks are the reader's reading of `nat_sqr.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.nat_sqr := by rfl

end ConLecheX86.F2.Prove.Nat.Sqr
