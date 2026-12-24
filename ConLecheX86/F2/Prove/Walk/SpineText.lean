import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.Walk.SpineCode

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk

set_option maxRecDepth 8192

theorem spine_text : ConLecheX86.Text.Version37.fn.inst_rev_q = SpineCode.code_inst_rev_q := by
  rfl

end ConLecheX86.F2.Prove.Walk
