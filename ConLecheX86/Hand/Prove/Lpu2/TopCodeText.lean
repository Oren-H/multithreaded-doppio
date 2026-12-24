import ConLecheX86.Hand.Prove.Lpu2.TopCode
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.Prove.Lpu2.TopCode

set_option maxRecDepth 8192

/-- Behind the file's last return: nine instructions that no run reaches. -/
def codeEnd : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  retq
  retq
  retq
  retq
  retq
  retq⸩

/-- The blocks, and the end that no run reaches, are the text of `all_lparams_defined.s`. -/
theorem code_eq_text : ConLecheX86.Text.Version29.fn.all_lparams_defined = codeTop ++ codeGo ++ codeSet ++ codeEnd := by rfl

end ConLecheX86.Hand.Prove.Lpu2.TopCode
