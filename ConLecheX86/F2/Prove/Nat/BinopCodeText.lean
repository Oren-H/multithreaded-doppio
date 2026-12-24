import ConLecheX86.F2.Prove.Nat.BinopCode
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Nat.Binop

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.nat_binop := by rfl

end ConLecheX86.F2.Prove.Nat.Binop
