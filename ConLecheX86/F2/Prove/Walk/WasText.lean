import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.Walk.WasCode

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk

set_option maxRecDepth 8192

theorem was_text : ConLecheX86.Text.Version37.fn.walk_was = WasCode.code_walk_was := by
  rfl

end ConLecheX86.F2.Prove.Walk
