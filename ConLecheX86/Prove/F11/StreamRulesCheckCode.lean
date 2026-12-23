import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11Stream1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.StreamRulesCheckCode

/-- `ib_rule_agree:` (31 instructions). -/
def b0 : Program := ⸨prog|
ib_rule_agree:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rsi, %rbp
  movq %rdx, %r12
  callq ib_stream_pre
  movq %rbp, %rdi
  xorl %esi, %esi
  xorl %edx, %edx
  callq infer
  movq %rax, %rbx
  movq %r12, %rdi
  xorl %esi, %esi
  xorl %edx, %edx
  callq infer
  movq %rbx, %rdi
  movq %rax, %rsi
  xorl %edx, %edx
  callq defeq
  testl %eax, %eax
  je cl_reject
  movq %rbp, %rdi
  movq %r12, %rsi
  xorl %edx, %edx
  callq defeq
  testl %eax, %eax
  je cl_reject
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_stream_rules_check:` (18 instructions). -/
def b1 : Program := ⸨prog|
ib_stream_rules_check:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq 8(%rdi), %rbx
  movq 24(%rdi), %r12
  movq 16(%rdi), %rax
  movl 56(%rax), %eax
  movq %rax, 16(%rsp)
  movl 12(%rsi), %ecx
  movq %rcx, 0(%rsp)
  movl 20(%rsi), %r13d
  movq %r13, 8(%rsp)
  movq 32(%rsi), %rbp
  cmpq %rax, %r13
  jbe ib_stream_rules_check__min
  movq %rax, %r13⸩

/-- `ib_stream_rules_check__min:` (2 instructions). -/
def b2 : Program := ⸨prog|
ib_stream_rules_check__min:
  testq %r13, %r13
  je ib_stream_rules_check__len⸩

/-- `ib_stream_rules_check__loop:` (10 instructions). -/
def b3 : Program := ⸨prog|
ib_stream_rules_check__loop:
  movq 0(%rsp), %rdi
  movl 4(%rbp), %esi
  movl 8(%rbp), %edx
  callq ib_rule_binds
  movl 8(%rbp), %esi
  movl (%r12), %edx
  cmpl %edx, %esi
  je ib_stream_rules_check__next
  movq %rbx, %rdi
  callq ib_rule_agree⸩

/-- `ib_stream_rules_check__next:` (4 instructions). -/
def b4 : Program := ⸨prog|
ib_stream_rules_check__next:
  addq $16, %rbp
  addq $4, %r12
  decq %r13
  jne ib_stream_rules_check__loop⸩

/-- `ib_stream_rules_check__len:` (9 instructions). -/
def b5 : Program := ⸨prog|
ib_stream_rules_check__len:
  movq 8(%rsp), %rax
  cmpq 16(%rsp), %rax
  jne cl_exhausted
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F11Stream1.fn.ib_stream_rules_check := by rfl

end ConLecheX86.Prove.F11.StreamRulesCheckCode
