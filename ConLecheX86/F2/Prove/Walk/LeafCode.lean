import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.Whole

def leafCode : Program := ⸨prog|
wk_own_full:
  movq 3920(%r14), %rsp
  movq $0, 3920(%r14)
  retq⸩

end ConLecheX86.F2.Prove.Walk.Whole
