import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11Drv1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.Drv.CheckBlockPassCode

/-- `ib_check_block_pass:` (57 instructions). -/
def b0 : Program := ⸨prog|
ib_check_block_pass:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  callq ib_check_inds
  movq %rax, %rbx
  movl 24(%rbx), %eax
  xorl %esi, %esi
  testl $2, %eax
  setne %sil
  movq %rbx, %rdi
  callq ib_check_ctors
  movq %rbx, %rdi
  callq ib_block_nest_ctx
  movq %rax, %rbp
  movq %rbx, %rdi
  movq 32(%rbp), %rsi
  movl 4(%rbp), %edx
  callq ib_check_block_classes
  movq %rax, %r12
  movq %rbp, %rdi
  movq %rbx, %rsi
  callq ib_check_positivity
  movl %eax, %eax
  movq %rax, 0(%rsp)
  movq %rbp, %rdi
  movq 72(%rbp), %rsi
  movl 0(%rbp), %edx
  movq 24(%r12), %rcx
  movl 4(%r12), %r8d
  callq ib_class_seeds
  movq %rbp, %rdi
  movq %rax, %rsi
  callq ib_nest_seeds
  movq %rbp, %rdi
  callq ib_nest_tbl
  movq %rax, %r13
  movq %rdx, 8(%rsp)
  movl $56, %edi
  callq ib_alloc
  movq %rbx, 0(%rax)
  movq %r12, 8(%rax)
  movq 32(%rbp), %rcx
  movq %rcx, 16(%rax)
  movq %r13, 24(%rax)
  movq 8(%rsp), %rcx
  movq %rcx, 32(%rax)
  movq 0(%rsp), %rcx
  movq %rcx, 40(%rax)
  movq %rbp, 48(%rax)
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0

theorem code_eq_text : code = ConLecheX86.Text.F11Drv1.fn.ib_check_block_pass := by rfl

end ConLecheX86.Prove.F11.Drv.CheckBlockPassCode
