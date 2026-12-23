import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.IbTpd1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq

/-- `ib_target_params_defeq:` (24 instructions). -/
def b0 : Program := ⸨prog|
ib_target_params_defeq:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $88, %rsp
  movq %rdi, %r12
  movq %rdx, %rbx
  movq %rsi, 40(%rsp)
  movq %rcx, 48(%rsp)
  movq %r8, 56(%rsp)
  movq $3, 0(%rsp)
  movq 48(%rbx), %rax
  movq %rax, 8(%rsp)
  movl 20(%rbx), %eax
  movq %rax, 16(%rsp)
  movq $0, 24(%rsp)
  movq $0, 32(%rsp)
  movl 0(%r12), %ecx
  addq %rcx, %rax
  movq %rax, 72(%rsp)
  movl 8(%rbx), %r13d
  cmpq %r8, %r13
  jbe ib_target_params_defeq__min
  movq %r8, %r13⸩

/-- `ib_target_params_defeq__min:` (1 instructions). -/
def b1 : Program := ⸨prog|
ib_target_params_defeq__min:
  xorl %ebp, %ebp⸩

/-- `ib_target_params_defeq__loop:` (9 instructions). -/
def b2 : Program := ⸨prog|
ib_target_params_defeq__loop:
  cmpq %r13, %rbp
  je ib_target_params_defeq__end
  movq 24(%rbx), %rax
  movl 0(%rax,%rbp,4), %edx
  xorl %edi, %edi
  movl $4294967295, %esi
  callq has_loose_bvar_in
  testl %eax, %eax
  jne ib_target_params_defeq__false⸩

/-- `ib_target_params_defeq__c1:` (7 instructions). -/
def b3 : Program := ⸨prog|
ib_target_params_defeq__c1:
  movq 48(%rsp), %rax
  movl 0(%rax,%rbp,4), %edx
  xorl %edi, %edi
  movl $4294967295, %esi
  callq has_loose_bvar_in
  testl %eax, %eax
  jne ib_target_params_defeq__false⸩

/-- `ib_target_params_defeq__c2:` (5 instructions). -/
def b4 : Program := ⸨prog|
ib_target_params_defeq__c2:
  movq 24(%rbx), %rax
  movl 0(%rax,%rbp,4), %edi
  callq ib_fvar_range
  cmpq 16(%rsp), %rax
  ja ib_target_params_defeq__false⸩

/-- `ib_target_params_defeq__c3:` (5 instructions). -/
def b5 : Program := ⸨prog|
ib_target_params_defeq__c3:
  movq 48(%rsp), %rax
  movl 0(%rax,%rbp,4), %edi
  callq ib_fvar_range
  cmpq 16(%rsp), %rax
  ja ib_target_params_defeq__false⸩

/-- `ib_target_params_defeq__c4:` (9 instructions). -/
def b6 : Program := ⸨prog|
ib_target_params_defeq__c4:
  movq 24(%rbx), %rax
  movl 0(%rax,%rbp,4), %esi
  movq %rsp, %rdi
  callq ib_replace_fvars
  movl %eax, %edi
  movq %r12, %rsi
  movq 40(%rsp), %rdx
  movl 0(%r12), %ecx
  callq ib_target_abs⸩

/-- `ib_target_params_defeq__c5:` (10 instructions). -/
def b7 : Program := ⸨prog|
ib_target_params_defeq__c5:
  movq %rax, 64(%rsp)
  movq 48(%rsp), %rax
  movl 0(%rax,%rbp,4), %esi
  movq %rsp, %rdi
  callq ib_replace_fvars
  movl %eax, %edi
  movq %r12, %rsi
  movq 40(%rsp), %rdx
  movl 0(%r12), %ecx
  callq ib_target_abs⸩

/-- `ib_target_params_defeq__c6:` (3 instructions). -/
def b8 : Program := ⸨prog|
ib_target_params_defeq__c6:
  movl %eax, %eax
  cmpq 64(%rsp), %rax
  je ib_target_params_defeq__next⸩

/-- `ib_target_params_defeq__c7:` (9 instructions). -/
def b9 : Program := ⸨prog|
ib_target_params_defeq__c7:
  movq %rax, 80(%rsp)
  movl 64(%rsp), %edi
  xorl %esi, %esi
  movq 72(%rsp), %rdx
  callq infer
  movl 80(%rsp), %edi
  xorl %esi, %esi
  movq 72(%rsp), %rdx
  callq infer⸩

/-- `ib_target_params_defeq__c8:` (6 instructions). -/
def b10 : Program := ⸨prog|
ib_target_params_defeq__c8:
  movl 64(%rsp), %edi
  movl 80(%rsp), %esi
  movq 72(%rsp), %rdx
  callq defeq
  testl %eax, %eax
  je ib_target_params_defeq__false⸩

/-- `ib_target_params_defeq__next:` (2 instructions). -/
def b11 : Program := ⸨prog|
ib_target_params_defeq__next:
  addq $1, %rbp
  jmp ib_target_params_defeq__loop⸩

/-- `ib_target_params_defeq__end:` (5 instructions). -/
def b12 : Program := ⸨prog|
ib_target_params_defeq__end:
  xorl %eax, %eax
  movl 8(%rbx), %ecx
  cmpq 56(%rsp), %rcx
  sete %al
  jmp ib_target_params_defeq__ret⸩

/-- `ib_target_params_defeq__false:` (1 instructions). -/
def b13 : Program := ⸨prog|
ib_target_params_defeq__false:
  xorl %eax, %eax⸩

/-- `ib_target_params_defeq__ret:` (6 instructions). -/
def b14 : Program := ⸨prog|
ib_target_params_defeq__ret:
  addq $88, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14

set_option maxRecDepth 16384 in
/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.IbTpd1.fn.ib_target_params_defeq := by rfl

end ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq
