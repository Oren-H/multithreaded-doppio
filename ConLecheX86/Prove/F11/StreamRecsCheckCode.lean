import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11Stream1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.StreamRecsCheckCode

/-- `ib_stream_recs_check:` (14 instructions). -/
def b0 : Program := ⸨prog|
ib_stream_recs_check:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq 64(%rdi), %rbx
  movl 8(%rdi), %r12d
  movq %r12, 0(%rsp)
  movq 0(%rsi), %rax
  movq %rax, 8(%rsp)
  leaq 8(%rsi), %rbp
  cmpq %rax, %r12
  jbe ib_stream_recs_check__min
  movq %rax, %r12⸩

/-- `ib_stream_recs_check__min:` (2 instructions). -/
def b1 : Program := ⸨prog|
ib_stream_recs_check__min:
  testq %r12, %r12
  je ib_stream_recs_check__len⸩

/-- `ib_stream_recs_check__loop:` (16 instructions). -/
def b2 : Program := ⸨prog|
ib_stream_recs_check__loop:
  movq %rbx, %rdi
  movq 16(%rbp), %rsi
  callq ib_stream_rules_shape
  movq %rbx, %rdi
  movq 16(%rbp), %rsi
  callq ib_stream_nested_ok
  testl %eax, %eax
  je cl_reject
  movl 4(%rbx), %edx
  movl 4(%rbp), %ecx
  cmpl %ecx, %edx
  je ib_stream_recs_check__rules
  movq 8(%rbp), %rdi
  movl 8(%rbx), %esi
  incq %rsi
  callq ib_rec_ty_check⸩

/-- `ib_stream_recs_check__rules:` (7 instructions). -/
def b3 : Program := ⸨prog|
ib_stream_recs_check__rules:
  movq %rbp, %rdi
  movq %rbx, %rsi
  callq ib_stream_rules_check
  addq $48, %rbx
  addq $32, %rbp
  decq %r12
  jne ib_stream_recs_check__loop⸩

/-- `ib_stream_recs_check__len:` (9 instructions). -/
def b4 : Program := ⸨prog|
ib_stream_recs_check__len:
  movq 0(%rsp), %rax
  cmpq 8(%rsp), %rax
  jne cl_exhausted
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F11Stream1.fn.ib_stream_recs_check := by rfl

end ConLecheX86.Prove.F11.StreamRecsCheckCode
