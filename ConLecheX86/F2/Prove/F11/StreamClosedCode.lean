import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.StreamClosedCode

/-- `ib_stream_closed:` (3 instructions). -/
def b0 : Program := ⸨prog|
ib_stream_closed:
  movzwl 2(%r15,%rdi,4), %eax
  testl %eax, %eax
  jne ib_stream_closed__range⸩

/-- `ib_stream_closed__fv:` (6 instructions). -/
def b1 : Program := ⸨prog|
ib_stream_closed__fv:
  testl $256, (%r15,%rdi,4)
  jne ib_stream_closed__no
  testl $256, (%r15,%rsi,4)
  jne ib_stream_closed__no
  movl $1, %eax
  retq⸩

/-- `ib_stream_closed__range:` (14 instructions). -/
def b2 : Program := ⸨prog|
ib_stream_closed__range:
  cmpl $65535, %eax
  jne ib_stream_closed__no
  pushq %rdi
  pushq %rsi
  subq $8, %rsp
  movq %rdi, %rdx
  xorl %edi, %edi
  movl $4294967295, %esi
  callq has_loose_bvar_in
  addq $8, %rsp
  popq %rsi
  popq %rdi
  testl %eax, %eax
  je ib_stream_closed__fv⸩

/-- `ib_stream_closed__no:` (2 instructions). -/
def b3 : Program := ⸨prog|
ib_stream_closed__no:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_stream_closed := by rfl

end ConLecheX86.F2.Prove.F11.StreamClosedCode
