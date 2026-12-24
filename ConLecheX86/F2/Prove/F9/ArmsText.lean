import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F9.ArmsCode2

open Kraken.X64
open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F9.Arms.Code

/-- What stands behind the last `retq` of `decl_arms.s`: 145 bytes that no road reaches, so that the code behind them begins at the place in its line of 64 bytes where it is wanted. -/
def armsGap : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  retq
  retq
  retq
  retq⸩

set_option maxRecDepth 100000 in
/-- The blocks, with what stands behind their end, are the reader's reading of the text. -/
theorem declArms_eq_text : declArms ++ armsGap = ConLecheX86.Text.Version26.fn.decl_arms := by rfl

end ConLecheX86.F2.Prove.F9.Arms.Code
