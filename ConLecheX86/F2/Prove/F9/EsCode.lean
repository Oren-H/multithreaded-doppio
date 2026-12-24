import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F9.EsCode

set_option maxRecDepth 8192

def b0 : Program := ⸨prog|
ensure_sort:
  subq $8, %rsp
  callq whnf
  addq $8, %rsp
  movl %eax, %eax
  cmpb $3, 0(%r15,%rax,4)
  jne cl_reject
  movl 8(%r15,%rax,4), %eax
  retq⸩

def code : Program := b0

end ConLecheX86.F2.Prove.F9.EsCode
