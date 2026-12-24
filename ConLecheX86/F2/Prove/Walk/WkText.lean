import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.Walk.WkCode

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk

set_option maxRecDepth 8192

theorem wk_text : ConLecheX86.Text.Version37.fn.walk_keep = WkCode.code_walk_keep := by
  rfl

end ConLecheX86.F2.Prove.Walk
