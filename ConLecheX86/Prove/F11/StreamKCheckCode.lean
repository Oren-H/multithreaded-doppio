import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11Stream1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.StreamKCheckCode

/-- `ib_stream_k_check:` (13 instructions). -/
def b0 : Program := ⸨prog|
ib_stream_k_check:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, 0(%rsp)
  movl 24(%rdi), %eax
  xorl %r13d, %r13d
  testl $4, %eax
  je ib_stream_k_check__nr
  testl $1, %eax
  jne ib_stream_k_check__nr
  movl $1, %r13d⸩

/-- `ib_stream_k_check__nr:` (7 instructions). -/
def b1 : Program := ⸨prog|
ib_stream_k_check__nr:
  movq 64(%rdi), %rbx
  movl 8(%rdi), %r12d
  movq 0(%rsi), %rax
  leaq 8(%rsi), %rbp
  cmpq %rax, %r12
  jbe ib_stream_k_check__min
  movq %rax, %r12⸩

/-- `ib_stream_k_check__min:` (2 instructions). -/
def b2 : Program := ⸨prog|
ib_stream_k_check__min:
  testq %r12, %r12
  je ib_stream_k_check__done⸩

/-- `ib_stream_k_check__loop:` (4 instructions). -/
def b3 : Program := ⸨prog|
ib_stream_k_check__loop:
  testl %r13d, %r13d
  je ib_stream_k_check__k
  cmpl $0, 20(%rbx)
  jne cl_reject⸩

/-- `ib_stream_k_check__k:` (9 instructions). -/
def b4 : Program := ⸨prog|
ib_stream_k_check__k:
  movq 0(%rsp), %rdi
  movq 16(%rbp), %rsi
  callq ib_rec_k_expected
  cmpl 40(%rbx), %eax
  jne cl_reject
  addq $48, %rbx
  addq $32, %rbp
  decq %r12
  jne ib_stream_k_check__loop⸩

/-- `ib_stream_k_check__done:` (6 instructions). -/
def b5 : Program := ⸨prog|
ib_stream_k_check__done:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F11Stream1.fn.ib_stream_k_check := by rfl

end ConLecheX86.Prove.F11.StreamKCheckCode
