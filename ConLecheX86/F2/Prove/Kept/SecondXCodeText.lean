import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.Kept.SecondXCode

open Kraken.X64

namespace ConLecheX86.F2.Prove.Kept.SecondX

set_option maxRecDepth 4096 in
theorem code_eq_text : codePut ++ (codeLook ++ (codeClear ++ codeMore)) = ConLecheX86.Text.Version30.fn.kr_x2 := by rfl

end ConLecheX86.F2.Prove.Kept.SecondX
