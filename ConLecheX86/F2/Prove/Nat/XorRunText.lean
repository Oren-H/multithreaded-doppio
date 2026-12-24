import ConLecheX86.F2.Prove.Nat.XorRun
import ConLecheX86Text.Version30

open Kraken.X64

namespace ConLecheX86.F2.Prove.Nat.XorRun

set_option maxRecDepth 1000000 in
/-- The listing is the text's `nat_xor.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.nat_xor := by rfl

end ConLecheX86.F2.Prove.Nat.XorRun
