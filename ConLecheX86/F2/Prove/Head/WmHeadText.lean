import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.Head.WmHeadC

open Kraken.X64

namespace ConLecheX86.F2.Prove.Head.WmHead

set_option maxRecDepth 4096 in
theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.wm_head := by rfl

end ConLecheX86.F2.Prove.Head.WmHead
