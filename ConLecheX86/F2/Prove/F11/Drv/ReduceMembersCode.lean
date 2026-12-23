import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode

/-- `ib_reduce_members:` (10 instructions). -/
def b0 : Program := ⸨prog|
ib_reduce_members:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdi, %rbx
  movl $72, %edi
  callq ib_alloc
  movq %rax, 0(%rsp)
  xorl %ecx, %ecx⸩

/-- `ib_reduce_members__cpsh:` (15 instructions). -/
def b1 : Program := ⸨prog|
ib_reduce_members__cpsh:
  movq (%rbx,%rcx), %rdx
  movq %rdx, (%rax,%rcx)
  addq $8, %rcx
  cmpq $72, %rcx
  jne ib_reduce_members__cpsh
  movl 0(%rbx), %edi
  imulq $40, %rdi, %rdi
  callq ib_alloc
  movq 0(%rsp), %rcx
  movq %rax, 48(%rcx)
  movq %rax, %rbp
  movq 48(%rbx), %rsi
  movl 0(%rbx), %edi
  imulq $40, %rdi, %rdi
  xorl %ecx, %ecx⸩

/-- `ib_reduce_members__cpms:` (6 instructions). -/
def b2 : Program := ⸨prog|
ib_reduce_members__cpms:
  cmpq %rdi, %rcx
  je ib_reduce_members__cpdone
  movq (%rsi,%rcx), %rdx
  movq %rdx, (%rbp,%rcx)
  addq $8, %rcx
  jmp ib_reduce_members__cpms⸩

/-- `ib_reduce_members__cpdone:` (2 instructions). -/
def b3 : Program := ⸨prog|
ib_reduce_members__cpdone:
  movl 12(%rbx), %r12d
  movl 0(%rbx), %r13d⸩

/-- `ib_reduce_members__mem:` (49 instructions). -/
def b4 : Program := ⸨prog|
ib_reduce_members__mem:
  testq %r13, %r13
  je ib_reduce_members__done
  movl 4(%rbp), %edi
  callq ib_pi_result
  cmpb $3, (%r15,%rax,4)
  je ib_reduce_members__next
  movl 0(%rbp), %eax
  cmpl 8592(%r14), %eax
  je cl_decline
  cmpl 8268(%r14), %eax
  je cl_decline
  cmpl 8272(%r14), %eax
  je cl_decline
  cmpl 8360(%r14), %eax
  je cl_decline
  cmpl 8572(%r14), %eax
  je cl_decline
  cmpl 8580(%r14), %eax
  je cl_decline
  cmpl 8588(%r14), %eax
  je cl_decline
  movl 0(%rbp), %edi
  movq 24(%rbp), %rsi
  movl 4(%rbp), %edx
  xorl %ecx, %ecx
  callq check_constant_val
  movl 4(%rbp), %edi
  movl 12(%rbp), %esi
  addq %r12, %rsi
  xorl %edx, %edx
  callq ib_whnf_tele
  movq %rdx, 8(%rsp)
  movl %eax, %edi
  callq st_mk_sort
  movq 8(%rsp), %rdi
  movl 12(%rbp), %esi
  addq %r12, %rsi
  xorl %edx, %edx
  movl %eax, %ecx
  callq ib_close_tele
  movq %rax, 16(%rsp)
  movl 4(%rbp), %edi
  movl %eax, %esi
  xorl %edx, %edx
  callq defeq
  testl %eax, %eax
  je cl_reject
  movl 16(%rsp), %eax
  movl %eax, 4(%rbp)⸩

/-- `ib_reduce_members__next:` (3 instructions). -/
def b5 : Program := ⸨prog|
ib_reduce_members__next:
  addq $40, %rbp
  decq %r13
  jmp ib_reduce_members__mem⸩

/-- `ib_reduce_members__done:` (7 instructions). -/
def b6 : Program := ⸨prog|
ib_reduce_members__done:
  movq 0(%rsp), %rax
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

end ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode
