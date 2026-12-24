import ConLecheX86.F2.Prove.Nat.MulCode
import ConLecheX86Text.Version30

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Nat.Mul

set_option maxRecDepth 8192

theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.nat_mul := by rfl

end ConLecheX86.F2.Prove.Nat.Mul
