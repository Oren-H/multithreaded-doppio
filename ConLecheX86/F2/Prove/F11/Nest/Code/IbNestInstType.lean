import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Nest.Code.IbNestInstType

/-- `ib_nest_inst_type:` (56 instructions). -/
def b0 : Program := ⸨prog|
ib_nest_inst_type:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq %rdi, %rbx
  movq %rsi, %r12
  movq %rdx, %rbp
  movl 0(%rbp), %edi
  callq env_find
  testq %rax, %rax
  je cl_exhausted
  cmpb $4, 0(%rax)
  jne cl_exhausted
  movq %rax, %r13
  movq %rdx, 0(%rsp)
  movl 12(%r13), %ecx
  movl 0(%rdx,%rcx,8), %ecx
  movl 4(%rbp), %eax
  movl 8(%r15,%rax,4), %eax
  cmpq %rcx, %rax
  jne cl_reject
  movq %r13, %rdi
  movq 0(%rsp), %rsi
  callq ib_family_telescope
  movl %eax, %eax
  movq %rax, 16(%rsp)
  movl 16(%rbp), %edi
  movl %eax, %esi
  callq ib_strip_pis_body
  testq %rax, %rax
  je cl_reject
  movl 12(%r13), %ecx
  movq 0(%rsp), %rdx
  leaq 4(%rdx,%rcx,8), %rdi
  movl 4(%rbp), %eax
  leaq 16(%r15,%rax,4), %rsi
  movl 8(%r15,%rax,4), %edx
  movq 16(%rsp), %rcx
  callq inst_lparams
  movq 8(%rbp), %rdi
  movl 16(%rbp), %esi
  movl %eax, %edx
  callq ib_inst_pis_with
  testq %rax, %rax
  je cl_reject
  movq %rax, 8(%rsp)
  movq %rax, %rdi
  callq ib_pi_binders
  cmpb $3, 0(%r15,%rax,4)
  jne cl_reject
  movl 8(%r15,%rax,4), %eax
  movq %rax, 16(%rsp)
  movq %rdx, 24(%rsp)
  movq %rcx, 32(%rsp)
  xorl %r13d, %r13d⸩

/-- `ib_nest_inst_type__occ:` (13 instructions). -/
def b1 : Program := ⸨prog|
ib_nest_inst_type__occ:
  cmpq 32(%rsp), %r13
  jae ib_nest_inst_type__sort
  movq 24(%rsp), %rax
  movl (%rax,%r13,4), %r8d
  movq 8(%rbx), %rdi
  movl 0(%rbx), %esi
  movl 4(%rbx), %edx
  movq %r12, %rcx
  callq ib_nest_occ
  testl %eax, %eax
  jne cl_reject
  addq $1, %r13
  jmp ib_nest_inst_type__occ⸩

/-- `ib_nest_inst_type__sort:` (8 instructions). -/
def b2 : Program := ⸨prog|
ib_nest_inst_type__sort:
  movq 16(%rsp), %rdi
  movl 56(%rbx), %esi
  callq lvl_equiv
  cmpl $1, %eax
  je ib_nest_inst_type__ok
  cmpl $2, %eax
  je cl_decline
  jmp cl_reject⸩

/-- `ib_nest_inst_type__ok:` (8 instructions). -/
def b3 : Program := ⸨prog|
ib_nest_inst_type__ok:
  movq 32(%rsp), %rax
  movq 8(%rsp), %rdx
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code_ib_nest_inst_type : Program := b0 ++ b1 ++ b2 ++ b3

def code : Program := code_ib_nest_inst_type

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_nest_inst_type := by rfl

end ConLecheX86.F2.Prove.F11.Nest.Code.IbNestInstType
