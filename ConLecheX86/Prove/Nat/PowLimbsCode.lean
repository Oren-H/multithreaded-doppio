import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.Node1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.Nat.PowLimbs

/-- `nat_pow_limbs:` (25 instructions). -/
def b0 : Program := ⸨prog|
nat_pow_limbs:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdx, (%rsp)
  movq %rsi, %rax
  imulq %rdx, %rax
  incq %rax
  movq %rax, 8(%rsp)
  leaq (%rax,%rax,2), %r9
  cmpq %r8, %r9
  ja nat_pow_limbs__exhausted
  movq %rcx, %rbx
  leaq (%rcx,%rax,8), %rbp
  leaq (%rbp,%rax,8), %r9
  movq %r9, 16(%rsp)
  movq $1, (%rbx)
  movl $1, %r12d
  movq %rdi, %rdx
  xorl %ecx, %ecx
  movq %rbp, %r8
  movq %rax, %r9
  callq pilot_nat_add
  movq %rax, %r13⸩

/-- `nat_pow_limbs__loop:` (13 instructions). -/
def b1 : Program := ⸨prog|
nat_pow_limbs__loop:
  testl $1, (%rsp)
  je nat_pow_limbs__square
  movq %rbx, %rdi
  movq %r12, %rsi
  movq %rbp, %rdx
  movq %r13, %rcx
  movq 16(%rsp), %r8
  movq 8(%rsp), %r9
  callq nat_mul
  movq %rax, %r12
  movq 16(%rsp), %rax
  movq %rbx, 16(%rsp)
  movq %rax, %rbx⸩

/-- `nat_pow_limbs__square:` (15 instructions). -/
def b2 : Program := ⸨prog|
nat_pow_limbs__square:
  shrq (%rsp)
  cmpq $0, (%rsp)
  je nat_pow_limbs__done
  movq %rbp, %rdi
  movq %r13, %rsi
  movq %rbp, %rdx
  movq %r13, %rcx
  movq 16(%rsp), %r8
  movq 8(%rsp), %r9
  callq nat_mul
  movq %rax, %r13
  movq 16(%rsp), %rax
  movq %rbp, 16(%rsp)
  movq %rax, %rbp
  jmp nat_pow_limbs__loop⸩

/-- `nat_pow_limbs__done:` (8 instructions). -/
def b3 : Program := ⸨prog|
nat_pow_limbs__done:
  movq %rbx, %rax
  movq %r12, %rdx
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `nat_pow_limbs__exhausted:` (1 instructions). -/
def b4 : Program := ⸨prog|
nat_pow_limbs__exhausted:
  jmp cl_exhausted⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Node1.fn.nat_pow_limbs := by rfl

end ConLecheX86.Prove.Nat.PowLimbs
