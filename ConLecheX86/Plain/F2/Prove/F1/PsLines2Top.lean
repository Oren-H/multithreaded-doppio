import ConLecheX86Text.Version37
import ConLecheX86.Plain.F2.Prove.F1.PsLines2Code
import ConLecheX86.Plain.F2.Prove.F1.PsLines3Code
import ConLecheX86.Plain.F2.Prove.F1.Gap.PsGapsCode

open ConLecheX86

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F1.PsLines2

set_option maxRecDepth 16384 in
/-- The blocks of `PsLines2Code`, `PsLines3Code` and `Gap/PsGapsCode` are the text's `ps_plain.s`. -/
theorem code_eq_text : ConLecheX86.Text.Version37.fn.ps_plain = code ++ lcode ++ Gap.gcode := by rfl

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
