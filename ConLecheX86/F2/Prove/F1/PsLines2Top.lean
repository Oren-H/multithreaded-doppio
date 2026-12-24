import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F1.PsLines2Code
import ConLecheX86.F2.Prove.F1.PsLines3Code
import ConLecheX86.F2.Prove.F1.Gap.PsGapsCode

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F1.PsLines2

set_option maxRecDepth 16384 in
/-- The blocks of `PsLines2Code`, `PsLines3Code` and `Gap/PsGapsCode` are the text's `ps_lines.s`. -/
theorem code_eq_text : ConLecheX86.Text.Version26.fn.ps_lines = code ++ c_unrun ++ lcode ++ Gap.gcode ++ ncode := by rfl

end ConLecheX86.F2.Prove.F1.PsLines2
