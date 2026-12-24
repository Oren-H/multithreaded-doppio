import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.Walk.WalksBCode

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk

set_option maxRecDepth 16384

theorem walks_b_text : ConLecheX86.Text.Version37.fn.walks_b = WalksBCode.code_walks_b := by
  rfl

end ConLecheX86.F2.Prove.Walk
