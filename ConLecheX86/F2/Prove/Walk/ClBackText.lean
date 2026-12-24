import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.Walk.ClBackCode

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk

set_option maxRecDepth 8192

theorem walk_back2_text : ConLecheX86.Text.Version37.fn.walk_back2 = ClBackCode.code_ctx_back := by
  rfl

end ConLecheX86.F2.Prove.Walk
