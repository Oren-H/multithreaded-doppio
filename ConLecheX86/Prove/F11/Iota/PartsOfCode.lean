import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11IotaRead1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.Iota.PartsOfT

/-- `ib_iota_parts_of:` (34 instructions). -/
def b0 : Program := ⸨prog|
ib_iota_parts_of:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq 944(%r14), %rax
  movq %rax, 0(%rsp)
  movq %rdi, %r12
  movq %rdx, %r13
  movq %r8, 8(%rsp)
  cmpq 24(%r12), %rcx
  jae ib_iota_parts_of__none
  movq 16(%r12), %rax
  movl (%rax,%rcx,4), %eax
  subq %rax, %rsi
  movq %rsi, 16(%rsp)
  movq 0(%r12), %rcx
  movl (%rcx,%rax,4), %esi
  movq 8(%rsp), %rdi
  callq ib_strip_pis
  testq %rax, %rax
  je ib_iota_parts_of__none
  movq %rax, 32(%rsp)
  movq %rdx, 24(%rsp)
  movl $72, %edi
  callq ib_alloc
  movq %rax, %rbx
  movq 8(%rsp), %rdi
  leaq (,%rdi,4), %rdi
  callq ib_alloc
  movq %rax, 0(%rbx)
  movq 8(%rsp), %rax
  movq %rax, 8(%rbx)
  xorl %ebp, %ebp⸩

/-- `ib_iota_parts_of__fd:` (11 instructions). -/
def b1 : Program := ⸨prog|
ib_iota_parts_of__fd:
  cmpq 8(%rsp), %rbp
  jae ib_iota_parts_of__fddone
  movq 24(%rsp), %rax
  movl (%rax,%rbp,4), %edi
  movq 16(%rsp), %rsi
  movq %rbp, %rdx
  callq lift_loose
  movq 0(%rbx), %rcx
  movl %eax, (%rcx,%rbp,4)
  addq $1, %rbp
  jmp ib_iota_parts_of__fd⸩

/-- `ib_iota_parts_of__fddone:` (18 instructions). -/
def b2 : Program := ⸨prog|
ib_iota_parts_of__fddone:
  movl 32(%rsp), %edi
  callq ib_pi_tele
  movq %rax, 32(%rsp)
  movl %edx, %ebp
  movl %edx, %edi
  callq spine_len
  movq %rax, 24(%rsp)
  leaq (,%rax,4), %rdi
  callq ib_alloc
  movq %rax, 16(%rbx)
  movl %ebp, %edi
  movq %rax, %rsi
  movq 24(%rsp), %rdx
  callq spine_fill
  movq 24(%rsp), %rax
  cmpq %r13, %rax
  jbe ib_iota_parts_of__nidx
  movq %r13, %rax⸩

/-- `ib_iota_parts_of__nidx:` (2 instructions). -/
def b3 : Program := ⸨prog|
ib_iota_parts_of__nidx:
  movq %rax, 24(%rbx)
  xorl %ebp, %ebp⸩

/-- `ib_iota_parts_of__idx:` (14 instructions). -/
def b4 : Program := ⸨prog|
ib_iota_parts_of__idx:
  cmpq 24(%rbx), %rbp
  jae ib_iota_parts_of__idxdone
  movq 16(%rbx), %rax
  movl (%rax,%rbp,4), %esi
  movq 32(%rsp), %rdi
  callq ib_drop_vars
  movl %eax, %edi
  movq 16(%rsp), %rsi
  movq 8(%rsp), %rdx
  callq lift_loose
  movq 16(%rbx), %rcx
  movl %eax, (%rcx,%rbp,4)
  addq $1, %rbp
  jmp ib_iota_parts_of__idx⸩

/-- `ib_iota_parts_of__idxdone:` (10 instructions). -/
def b5 : Program := ⸨prog|
ib_iota_parts_of__idxdone:
  movq 32(%r12), %rax
  movq %rax, 32(%rbx)
  movq 40(%r12), %rax
  movq %rax, 40(%rbx)
  movq 48(%r12), %rax
  movq %rax, 48(%rbx)
  movq $0, 56(%rbx)
  movq $0, 64(%rbx)
  movq %rbx, %rax
  jmp ib_iota_parts_of__ret⸩

/-- `ib_iota_parts_of__none:` (3 instructions). -/
def b6 : Program := ⸨prog|
ib_iota_parts_of__none:
  movq 0(%rsp), %rax
  movq %rax, 944(%r14)
  xorl %eax, %eax⸩

/-- `ib_iota_parts_of__ret:` (6 instructions). -/
def b7 : Program := ⸨prog|
ib_iota_parts_of__ret:
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

end ConLecheX86.Prove.F11.Iota.PartsOfT
