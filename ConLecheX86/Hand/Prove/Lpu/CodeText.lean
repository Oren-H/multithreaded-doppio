import ConLecheX86.Hand.Prove.Lpu.Code
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.Prove.Lpu.Code

set_option maxRecDepth 8192

/-- Behind the file's last return: six instructions that no run reaches. -/
def codeEnd : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  retq
  retq
  retq⸩

/-- The regions' code, and the end that no run reaches, are the text of `lpu.s`. -/
theorem code_eq_text : ConLecheX86.Text.Version29.fn.lpu = codeGo ++ codeSet ++ codeM ++ codeSub ++ codeEnd := by rfl

end ConLecheX86.Hand.Prove.Lpu.Code
