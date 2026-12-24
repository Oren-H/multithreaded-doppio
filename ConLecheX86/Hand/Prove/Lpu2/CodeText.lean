import ConLecheX86.Hand.Prove.Lpu2.Code
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.Prove.Lpu2.Code

set_option maxRecDepth 8192

theorem code_eq_text : ConLecheX86.Text.Version26.fn.lpu2 = codeGo ++ codeSub := by rfl

end ConLecheX86.Hand.Prove.Lpu2.Code
