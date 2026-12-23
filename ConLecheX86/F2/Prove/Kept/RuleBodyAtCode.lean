import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Kept.RBACode

set_option maxRecDepth 8192

/-- `rule_body_at:` (20 instructions). -/
def b0 : Program := ⸨prog|
rule_body_at:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movl %edi, %ebx
  movl %esi, %ebp
  movl %edx, %r12d
  callq rule_get
  testl %eax, %eax
  jne rule_body_at__done
  movl %ebx, %edi
  callq env_find
  testq %rax, %rax
  je cl_exhausted
  cmpb $6, 0(%rax)
  jne cl_exhausted
  movl 32(%rax), %ecx
  testl %ecx, %ecx
  je cl_exhausted
  movl 36(%rax), %esi
  leaq (%rdx,%rsi,8), %rsi⸩

/-- `rule_body_at__scan:` (6 instructions). -/
def b1 : Program := ⸨prog|
rule_body_at__scan:
  cmpl %ebp, 0(%rsi)
  je rule_body_at__found
  addq $16, %rsi
  subl $1, %ecx
  jne rule_body_at__scan
  jmp cl_exhausted⸩

/-- `rule_body_at__found:` (6 instructions). -/
def b2 : Program := ⸨prog|
rule_body_at__found:
  movl 4(%rsi), %r8d
  movl 28(%rax), %r9d
  addq %r9, %r8
  movl 8(%rsi), %ecx
  testq %r8, %r8
  je rule_body_at__walked⸩

/-- `rule_body_at__lam:` (5 instructions). -/
def b3 : Program := ⸨prog|
rule_body_at__lam:
  cmpb $6, (%r15,%rcx,4)
  jne rule_body_at__walked
  movl 8(%r15,%rcx,4), %ecx
  subq $1, %r8
  jne rule_body_at__lam⸩

/-- `rule_body_at__walked:` (9 instructions). -/
def b4 : Program := ⸨prog|
rule_body_at__walked:
  movl 12(%rax), %esi
  leaq (%rdx,%rsi,8), %rdi
  movl (%rdi), %r8d
  addq $4, %rdi
  movq 8(%r15,%r12,4), %rdx
  leaq 16(%r15,%r12,4), %rsi
  cmpq %r8, %rdx
  jbe rule_body_at__m
  movq %r8, %rdx⸩

/-- `rule_body_at__m:` (8 instructions). -/
def b5 : Program := ⸨prog|
rule_body_at__m:
  callq inst_lparams
  movl %ebx, %edi
  movl %eax, %ebx
  movl %ebp, %esi
  movl %r12d, %edx
  movl %eax, %ecx
  callq rule_put
  movl %ebx, %eax⸩

/-- `rule_body_at__done:` (4 instructions). -/
def b6 : Program := ⸨prog|
rule_body_at__done:
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.rule_body_at := by rfl

end ConLecheX86.F2.Prove.Kept.RBACode
