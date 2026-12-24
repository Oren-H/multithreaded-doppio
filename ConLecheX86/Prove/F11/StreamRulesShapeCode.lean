import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.StreamRulesShapeCode

/-- `ib_stream_rules_shape:` (7 instructions). -/
def b0 : Program := ⸨prog|
ib_stream_rules_shape:
  movl 20(%rdi), %ecx
  cmpl 56(%rsi), %ecx
  jne cl_reject
  movq 32(%rdi), %rdx
  movq 32(%rsi), %r8
  testq %rcx, %rcx
  je ib_stream_rules_shape__done⸩

/-- `ib_stream_rules_shape__loop:` (10 instructions). -/
def b1 : Program := ⸨prog|
ib_stream_rules_shape__loop:
  movl 0(%rdx), %eax
  cmpl 0(%r8), %eax
  jne cl_reject
  movl 4(%rdx), %eax
  cmpl 8(%r8), %eax
  jne cl_reject
  addq $16, %rdx
  addq $24, %r8
  decq %rcx
  jne ib_stream_rules_shape__loop⸩

/-- `ib_stream_rules_shape__done:` (1 instructions). -/
def b2 : Program := ⸨prog|
ib_stream_rules_shape__done:
  retq⸩

def code : Program := b0 ++ b1 ++ b2

end ConLecheX86.Prove.F11.StreamRulesShapeCode
