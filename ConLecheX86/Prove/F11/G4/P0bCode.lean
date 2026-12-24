import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP

namespace ConLecheX86.Prove.F11.G4.P0bCode

def c0 : Program := ⸨prog|
ib_close_lams:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  movl %ecx, 16(%rsp)
  movq 944(%r14), %rax
  movq %rax, 0(%rsp)
  movq %rbp, %rdi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 8(%rsp)
  xorl %r13d, %r13d⸩

def c1 : Program := ⸨prog|
ib_close_lams__dom:
  cmpq %rbp, %r13
  je ib_close_lams__body
  movl 0(%rbx,%r13,4), %edi
  movq %r12, %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq abs_range
  movq 8(%rsp), %rdx
  movl %eax, 0(%rdx,%r13,4)
  addq $1, %r13
  jmp ib_close_lams__dom⸩

def c2 : Program := ⸨prog|
ib_close_lams__body:
  movl 16(%rsp), %edi
  movq %r12, %rsi
  movq %rbp, %rdx
  xorl %ecx, %ecx
  callq abs_range⸩

def c3 : Program := ⸨prog|
ib_close_lams__lams:
  testq %r13, %r13
  je ib_close_lams__done
  subq $1, %r13
  movq 8(%rsp), %rdx
  movl 0(%rdx,%r13,4), %edi
  movl %eax, %esi
  callq st_mk_lam
  jmp ib_close_lams__lams⸩

def c4 : Program := ⸨prog|
ib_close_lams__done:
  movq 0(%rsp), %rcx
  movq %rcx, 944(%r14)
  movl %eax, %eax
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

end ConLecheX86.Prove.F11.G4.P0bCode
