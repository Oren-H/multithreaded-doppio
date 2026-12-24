import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.Walk.WkDeepCode

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk

set_option maxRecDepth 8192

theorem wk_deep_text : ConLecheX86.Text.Version37.fn.walk_deep = WkDeepCode.code_walk_deep := by
  rfl

end ConLecheX86.F2.Prove.Walk
