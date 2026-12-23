import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11Nest2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.Nest.Code.IbNestFrameSorts

/-- `ib_nest_frame_sorts:` (13 instructions). -/
def b0 : Program := ⸨prog|
ib_nest_frame_sorts:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movl 56(%rdi), %eax
  movq %rax, 0(%rsp)
  movq 0(%rdx), %rax
  movq %rax, 8(%rsp)
  leaq 8(%rdx), %rbx
  movq %rcx, %rbp
  movq %rsi, %r12
  xorl %r13d, %r13d⸩

/-- `ib_nest_frame_sorts__loop:` (21 instructions). -/
def b1 : Program := ⸨prog|
ib_nest_frame_sorts__loop:
  cmpq 8(%rsp), %r13
  jae ib_nest_frame_sorts__done
  movq %r13, %rax
  shlq $4, %rax
  movl 0(%rbp,%rax), %esi
  leaq (%r13,%r13,2), %rax
  movl 8(%rbx,%rax,8), %edi
  movq %r12, %rdx
  callq ib_open_pis
  testq %rax, %rax
  je cl_exhausted
  movq %rdx, %rdi
  leaq (%r13,%r13,2), %rax
  movl 8(%rbx,%rax,8), %esi
  movq %r12, %rdx
  movq 0(%rsp), %rcx
  xorl %r8d, %r8d
  xorl %r9d, %r9d
  callq ib_field_sorts
  addq $1, %r13
  jmp ib_nest_frame_sorts__loop⸩

/-- `ib_nest_frame_sorts__done:` (6 instructions). -/
def b2 : Program := ⸨prog|
ib_nest_frame_sorts__done:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- The code of `ib_nest_frame_sorts`. -/
def code_ib_nest_frame_sorts : Program := b0 ++ b1 ++ b2

def code : Program := code_ib_nest_frame_sorts

end ConLecheX86.Prove.F11.Nest.Code.IbNestFrameSorts
