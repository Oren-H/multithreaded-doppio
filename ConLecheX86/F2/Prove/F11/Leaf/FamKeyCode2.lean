import ConLecheX86Text.Version14
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Leaf.FamKeyCode
open_if_ns ConLecheX86.Prove.F11.Leaf.FamKeyCode ConLecheX86.Prove.F11.Leaf ConLecheX86.Prove.F11 ConLecheX86.Prove

/-- `ib_family_key_checks:` (11 instructions). -/
def b0 : Program := ⸨prog|
ib_family_key_checks:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $56, %rsp
  movq %rdi, 0(%rsp)
  movq %rsi, 8(%rsp)
  movq %rdx, 16(%rsp)
  movq %rcx, 24(%rsp)
  movq %r8, 32(%rsp)
  movq %r9, 40(%rsp)⸩

/-- `ib_family_key_checks__c:` (29 instructions). -/
def b1 : Program := ⸨prog|
ib_family_key_checks__c:
  cmpq $0, 40(%rsp)
  je ib_family_key_checks__done
  movq 32(%rsp), %rax
  movl (%rax), %edi
  callq env_find
  testq %rax, %rax
  je cl_reject
  cmpb $4, 0(%rax)
  jne cl_reject
  movq %rax, %rbx
  movq %rdx, %rbp
  movl 12(%rbx), %eax
  leaq (%rbp,%rax,8), %r12
  movq 8(%rsp), %rcx
  movl 8(%r15,%rcx,4), %edx
  movl 0(%r12), %eax
  cmpq %rax, %rdx
  jne cl_reject
  movq %rbx, %rdi
  movq %rbp, %rsi
  callq ib_family_telescope
  movl %eax, %ecx
  leaq 4(%r12), %rdi
  movq 8(%rsp), %rax
  leaq 16(%r15,%rax,4), %rsi
  movl 0(%r12), %edx
  callq inst_lparams
  movl %eax, %r12d
  xorl %r13d, %r13d⸩

/-- `ib_family_key_checks__spine:` (23 instructions). -/
def b2 : Program := ⸨prog|
ib_family_key_checks__spine:
  cmpq 24(%rsp), %r13
  je ib_family_key_checks__cnext
  cmpb $7, 0(%r15,%r12,4)
  jne cl_reject
  movq 16(%rsp), %rax
  movl (%rax,%r13,4), %edi
  xorl %esi, %esi
  movq 0(%rsp), %rdx
  callq infer
  movl %eax, %edi
  movl 4(%r15,%r12,4), %esi
  movq 0(%rsp), %rdx
  callq defeq
  testl %eax, %eax
  je cl_reject
  movl 8(%r15,%r12,4), %edi
  movq 16(%rsp), %rax
  movl (%rax,%r13,4), %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %r12d
  incq %r13
  jmp ib_family_key_checks__spine⸩

/-- `ib_family_key_checks__cnext:` (3 instructions). -/
def b3 : Program := ⸨prog|
ib_family_key_checks__cnext:
  addq $4, 32(%rsp)
  decq 40(%rsp)
  jmp ib_family_key_checks__c⸩

/-- `ib_family_key_checks__done:` (6 instructions). -/
def b4 : Program := ⸨prog|
ib_family_key_checks__done:
  addq $56, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.ib_family_key_checks := by rfl

end ConLecheX86.F2.Prove.F11.Leaf.FamKeyCode
