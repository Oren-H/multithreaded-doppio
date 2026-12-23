import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Leaf.CtorResidCode

/-- `ib_struct_ctor_resid:` (19 instructions). -/
def b0 : Program := ⸨prog|
ib_struct_ctor_resid:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %r8, 0(%rsp)
  movl %edi, %edi
  movq %rdi, 8(%rsp)
  movq %rdx, %rbp
  movq %rcx, %r12
  movl %r9d, %r13d
  movq %rsi, %rdi
  callq ib_param_levels
  movq 8(%rsp), %rdi
  movl %eax, %esi
  callq st_mk_const
  movl %eax, %ebx
  leaq (%r12,%rbp), %rax
  movq %rax, 8(%rsp)⸩

/-- `ib_struct_ctor_resid__ps:` (7 instructions). -/
def b1 : Program := ⸨prog|
ib_struct_ctor_resid__ps:
  movq 8(%rsp), %rdi
  cmpq %r12, %rdi
  je ib_struct_ctor_resid__spine
  subq $1, %rdi
  movq %rdi, 8(%rsp)
  callq st_mk_bvar
  jmp ib_struct_ctor_resid__ps⸩

/-- `ib_struct_ctor_resid__spine:` (9 instructions). -/
def b2 : Program := ⸨prog|
ib_struct_ctor_resid__spine:
  movl %r13d, %edi
  callq spine_len
  cmpl %ebx, %edx
  jne ib_struct_ctor_resid__no
  movq 0(%rsp), %rcx
  addq %rbp, %rcx
  cmpq %rcx, %rax
  jne ib_struct_ctor_resid__no
  movl %r13d, %edx⸩

/-- `ib_struct_ctor_resid__args:` (14 instructions). -/
def b3 : Program := ⸨prog|
ib_struct_ctor_resid__args:
  testq %rax, %rax
  je ib_struct_ctor_resid__yes
  subq $1, %rax
  movl 8(%r15,%rdx,4), %ecx
  movl 4(%r15,%rdx,4), %edx
  cmpq %rbp, %rax
  jae ib_struct_ctor_resid__args
  cmpb $1, (%r15,%rcx,4)
  jne ib_struct_ctor_resid__no
  leaq -1(%r12,%rbp), %rsi
  subq %rax, %rsi
  cmpq %rsi, 8(%r15,%rcx,4)
  jne ib_struct_ctor_resid__no
  jmp ib_struct_ctor_resid__args⸩

/-- `ib_struct_ctor_resid__yes:` (2 instructions). -/
def b4 : Program := ⸨prog|
ib_struct_ctor_resid__yes:
  movl $1, %eax
  jmp ib_struct_ctor_resid__out⸩

/-- `ib_struct_ctor_resid__no:` (1 instructions). -/
def b5 : Program := ⸨prog|
ib_struct_ctor_resid__no:
  xorl %eax, %eax⸩

/-- `ib_struct_ctor_resid__out:` (6 instructions). -/
def b6 : Program := ⸨prog|
ib_struct_ctor_resid__out:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_struct_ctor_resid := by rfl

end ConLecheX86.F2.Prove.F11.Leaf.CtorResidCode
