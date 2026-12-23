import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11Nroot1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.NestN.UniCode

/-- `ib_nest_uniform:` (8 instructions). -/
def b0 : Program := ⸨prog|
ib_nest_uniform:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12⸩

/-- `ib_nest_uniform__loop:` (40 instructions). -/
def b1 : Program := ⸨prog|
ib_nest_uniform__loop:
  testq %r12, %r12
  je ib_nest_uniform__done
  movq 8(%rbx), %rdi
  movl 0(%rbx), %esi
  movl 4(%rbx), %edx
  leaq (%rdx,%rsi), %rcx
  movq %rdx, %r8
  movl 4(%rbp), %r9d
  callq ib_pi_doms_occ
  testl %eax, %eax
  jne cl_reject
  movq 16(%rbp), %rax
  leaq 4(%rax), %rdi
  movl 0(%rax), %edx
  movl 60(%rbx), %ecx
  leaq 16(%r15,%rcx,8), %rsi
  movq 8(%r15,%rcx,8), %r8
  cmpq %r8, %rdx
  cmovaq %r8, %rdx
  movl 4(%rbp), %ecx
  callq inst_lparams
  movq 8(%rbx), %rdi
  movl 0(%rbx), %esi
  movl 60(%rbx), %edx
  movl 4(%rbx), %ecx
  movl %eax, %r8d
  callq ib_nest_canon_crest
  testq %rax, %rax
  je cl_reject
  movq 8(%rbx), %rdi
  movl 0(%rbx), %esi
  xorl %edx, %edx
  xorl %ecx, %ecx
  movl %eax, %r8d
  callq ib_nest_occ
  testl %eax, %eax
  jne cl_reject
  addq $24, %rbp
  subq $1, %r12
  jmp ib_nest_uniform__loop⸩

/-- `ib_nest_uniform__done:` (4 instructions). -/
def b2 : Program := ⸨prog|
ib_nest_uniform__done:
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_pi_doms_occ:` (13 instructions). -/
def b3 : Program := ⸨prog|
ib_pi_doms_occ:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  movq %rcx, %r13
  movq %r8, 0(%rsp)
  movq %r9, 8(%rsp)⸩

/-- `ib_pi_doms_occ__loop:` (19 instructions). -/
def b4 : Program := ⸨prog|
ib_pi_doms_occ__loop:
  movq 0(%rsp), %rax
  testq %rax, %rax
  je ib_pi_doms_occ__no
  movq 8(%rsp), %rax
  movzbl 0(%r15,%rax,8), %ecx
  cmpl $7, %ecx
  jne ib_pi_doms_occ__no
  movl 12(%r15,%rax,8), %ecx
  movq %rcx, 8(%rsp)
  movl 8(%r15,%rax,8), %r8d
  movq %rbx, %rdi
  movq %rbp, %rsi
  movq %r12, %rdx
  movq %r13, %rcx
  callq ib_nest_occ
  testl %eax, %eax
  jne ib_pi_doms_occ__yes
  subq $1, 0(%rsp)
  jmp ib_pi_doms_occ__loop⸩

/-- `ib_pi_doms_occ__no:` (2 instructions). -/
def b5 : Program := ⸨prog|
ib_pi_doms_occ__no:
  xorl %eax, %eax
  jmp ib_pi_doms_occ__ret⸩

/-- `ib_pi_doms_occ__yes:` (1 instructions). -/
def b6 : Program := ⸨prog|
ib_pi_doms_occ__yes:
  movl $1, %eax⸩

/-- `ib_pi_doms_occ__ret:` (6 instructions). -/
def b7 : Program := ⸨prog|
ib_pi_doms_occ__ret:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

theorem code_eq_text : code = ConLecheX86.Text.F11Nroot1.fn.ib_nest_uniform := by rfl

end ConLecheX86.Prove.F11.NestN.UniCode
