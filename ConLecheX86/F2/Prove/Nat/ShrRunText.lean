import ConLecheX86.F2.Prove.Nat.ShrRun
import ConLecheX86Text.Version37

open Kraken.X64

namespace ConLecheX86.F2.Prove.Nat.ShrRun

set_option maxRecDepth 1000000 in
/-- The listing is the text's `nat_shr.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version37.fn.nat_shr := by rfl

end ConLecheX86.F2.Prove.Nat.ShrRun
