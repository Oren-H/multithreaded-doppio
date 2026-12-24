import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.Walk.WkBackCode

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk

set_option maxRecDepth 8192

theorem walk_back_text : ConLecheX86.Text.Version37.fn.walk_back = WkBackCode.code_wk_back := by
  rfl

end ConLecheX86.F2.Prove.Walk
