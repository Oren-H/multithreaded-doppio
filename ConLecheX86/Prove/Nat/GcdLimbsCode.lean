import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.Node1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.Nat.GcdLimbs

/-- `nat_gcd_limbs:` (9 instructions). -/
def b0 : Program := ⸨prog|
nat_gcd_limbs:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rsi, %rax
  cmpq %rcx, %rsi
  jae nat_gcd_limbs__max
  movq %rcx, %rax⸩

/-- `nat_gcd_limbs__max:` (27 instructions). -/
def b1 : Program := ⸨prog|
nat_gcd_limbs__max:
  incq %rax
  movq %rax, 16(%rsp)
  leaq (,%rax,4), %r10
  cmpq %r9, %r10
  ja nat_gcd_limbs__exhausted
  movq %r8, %rbx
  leaq (%r8,%rax,8), %rbp
  leaq (%rbp,%rax,8), %r10
  movq %r10, (%rsp)
  leaq (%r10,%rax,8), %r10
  movq %r10, 8(%rsp)
  movq %rdx, %r12
  movq %rcx, %r13
  movq %rdi, %rdx
  xorl %ecx, %ecx
  movq %rbx, %r8
  movq %rax, %r9
  callq pilot_nat_add
  movq %r12, %rdi
  movq %r13, %rsi
  movq %rax, %r12
  movq %rdi, %rdx
  xorl %ecx, %ecx
  movq %rbp, %r8
  movq 16(%rsp), %r9
  callq pilot_nat_add
  movq %rax, %r13⸩

/-- `nat_gcd_limbs__loop:` (16 instructions). -/
def b2 : Program := ⸨prog|
nat_gcd_limbs__loop:
  testq %r12, %r12
  je nat_gcd_limbs__done
  movq %rbp, %rdi
  movq %r13, %rsi
  movq %rbx, %rdx
  movq %r12, %rcx
  movq 8(%rsp), %r8
  movq (%rsp), %r9
  callq nat_divmod
  movq (%rsp), %rax
  movq %rbp, (%rsp)
  movq %rbx, %rbp
  movq %r12, %r13
  movq %rax, %rbx
  movq %rdx, %r12
  jmp nat_gcd_limbs__loop⸩

/-- `nat_gcd_limbs__done:` (8 instructions). -/
def b3 : Program := ⸨prog|
nat_gcd_limbs__done:
  movq %rbp, %rax
  movq %r13, %rdx
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `nat_gcd_limbs__exhausted:` (1 instructions). -/
def b4 : Program := ⸨prog|
nat_gcd_limbs__exhausted:
  jmp cl_exhausted⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Node1.fn.nat_gcd_limbs := by rfl

end ConLecheX86.Prove.Nat.GcdLimbs
