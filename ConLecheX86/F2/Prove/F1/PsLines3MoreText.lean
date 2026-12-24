import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F1.PsLines3MoreCode

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F1.PsLines2

set_option maxRecDepth 8192 in
theorem mcode_eq_text : mcode = ConLecheX86.Text.Version37.fn.ps_lines_more := by rfl

theorem linesMore_of [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ps_lines_more k) : LinesMore := ⟨k, mcode_eq_text ▸ hk⟩

end ConLecheX86.F2.Prove.F1.PsLines2
