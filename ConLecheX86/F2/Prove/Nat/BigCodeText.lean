import ConLecheX86.F2.Prove.Nat.BigCode
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Nat.Big

set_option maxRecDepth 4096 in
/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.nat_big := by rfl

end ConLecheX86.F2.Prove.Nat.Big
