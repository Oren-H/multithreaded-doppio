import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F7.Mask.MaskCode
import ConLecheX86.F2.Prove.F7.Mask.WalkCode

open Kraken.X64

namespace ConLecheX86.F2.Prove.F7.MaskTop

set_option maxRecDepth 100000 in
theorem code_eq_text : ConLecheX86.Text.Version30.fn.proj_mask = code ++ ConLecheX86.F2.Prove.F7.Mask.code := by rfl

end ConLecheX86.F2.Prove.F7.MaskTop
