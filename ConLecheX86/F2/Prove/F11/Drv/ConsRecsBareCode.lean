import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv

/-- `ib_cons_recs_bare:` (11 instructions). -/
def b0 : Program := ⸨prog|
ib_cons_recs_bare:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq 0(%rsi), %rbp
  leaq 8(%rsi), %rbx
  movq 64(%rdi), %r12
  movl 8(%rdi), %r13d
  testq %rbp, %rbp
  je ib_cons_recs_bare__done⸩

/-- `ib_cons_recs_bare__loop:` (9 instructions). -/
def b1 : Program := ⸨prog|
ib_cons_recs_bare__loop:
  movl $64, %edi
  callq ib_alloc
  xorl %edx, %edx
  testq %r13, %r13
  je ib_cons_recs_bare__c3
  movl 8(%r12), %edx
  movl 12(%r12), %ecx
  shlq $32, %rcx
  orq %rcx, %rdx⸩

/-- `ib_cons_recs_bare__c3:` (22 instructions). -/
def b2 : Program := ⸨prog|
ib_cons_recs_bare__c3:
  movq $6, 0(%rax)
  movl 0(%rbx), %ecx
  movl %ecx, 8(%rax)
  movl 4(%rbx), %ecx
  movl %ecx, 12(%rax)
  movq 8(%rbx), %rcx
  movq %rcx, 16(%rax)
  movq %rdx, 24(%rax)
  movq $0, 32(%rax)
  movq $0, 40(%rax)
  movq $0, 48(%rax)
  movq $0, 56(%rax)
  xorl %edi, %edi
  movq %rax, %rsi
  callq ib_crec_make
  movq %rax, %rdi
  callq ovl_push
  addq $32, %rbx
  testq %r13, %r13
  je ib_cons_recs_bare__step
  addq $48, %r12
  decq %r13⸩

/-- `ib_cons_recs_bare__step:` (2 instructions). -/
def b3 : Program := ⸨prog|
ib_cons_recs_bare__step:
  decq %rbp
  jne ib_cons_recs_bare__loop⸩

/-- `ib_cons_recs_bare__done:` (6 instructions). -/
def b4 : Program := ⸨prog|
ib_cons_recs_bare__done:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_cons_recs_bare := by rfl

end ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
