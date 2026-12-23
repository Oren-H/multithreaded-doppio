import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.NestN.NctxCode

/-- `ib_block_nest_ctx:` (27 instructions). -/
def b0 : Program := ⸨prog|
ib_block_nest_ctx:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movl 0(%rbx), %r12d
  testl %r12d, %r12d
  je cl_exhausted
  cmpl $16777216, %r12d
  jae cl_exhausted
  leaq (%r12,%r12,2), %rdi
  shlq $2, %rdi
  addq $128, %rdi
  callq ib_alloc
  movq %rax, %rbp
  leaq 128(%rbp), %rax
  movq %rax, 8(%rbp)
  leaq (%rax,%r12,4), %rax
  movq %rax, 40(%rbp)
  leaq (%rax,%r12,4), %rax
  movq %rax, 48(%rbp)
  movq 48(%rbx), %r13
  movq 8(%rbp), %rdx
  movq 40(%rbp), %rsi
  movq 48(%rbp), %rdi
  xorl %ecx, %ecx⸩

/-- `ib_block_nest_ctx__lists:` (11 instructions). -/
def b1 : Program := ⸨prog|
ib_block_nest_ctx__lists:
  cmpq %r12, %rcx
  jae ib_block_nest_ctx__listed
  movl 0(%r13), %eax
  movl %eax, (%rdx,%rcx,4)
  movl 12(%r13), %eax
  movl %eax, (%rsi,%rcx,4)
  movl 4(%r13), %eax
  movl %eax, (%rdi,%rcx,4)
  addq $40, %r13
  addq $1, %rcx
  jmp ib_block_nest_ctx__lists⸩

/-- `ib_block_nest_ctx__listed:` (45 instructions). -/
def b2 : Program := ⸨prog|
ib_block_nest_ctx__listed:
  movq 48(%rbx), %r13
  movl 12(%rbx), %edi
  movl 4(%r13), %esi
  xorl %edx, %edx
  callq ib_open_pis
  testq %rax, %rax
  je cl_exhausted
  movq %rdx, 32(%rbp)
  movq 32(%rbx), %rdi
  callq ib_param_levels
  movl %eax, 60(%rbp)
  movq %rbx, %rdi
  xorl %esi, %esi
  callq ib_flags_at
  shrl %edx
  andl $1, %edx
  movq %rdx, 64(%rbp)
  movl %r12d, 0(%rbp)
  movl 12(%rbx), %eax
  movl %eax, 4(%rbp)
  movq 32(%rbx), %rax
  movq %rax, 16(%rbp)
  movl 0(%rax), %eax
  movq %rax, 24(%rbp)
  movl 20(%rbx), %eax
  movl %eax, 56(%rbp)
  xorl %eax, %eax
  movq %rax, 72(%rbp)
  movq %rax, 80(%rbp)
  movq %rax, 88(%rbp)
  movq %rax, 96(%rbp)
  movq %rax, 104(%rbp)
  movq %rax, 112(%rbp)
  movq %rax, 120(%rbp)
  movq %rbp, %rdi
  callq ib_nest_holes
  testl %eax, %eax
  je cl_exhausted
  movq %rbp, %rax
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_block_nest_ctx := by rfl

end ConLecheX86.F2.Prove.F11.NestN.NctxCode
