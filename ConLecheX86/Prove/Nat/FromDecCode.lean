import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.Node1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.Nat.FromDec

/-- `nat_from_dec:` (5 instructions). -/
def b0 : Program := ⸨prog|
nat_from_dec:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp⸩

/-- `nat_from_dec__zeros:` (7 instructions). -/
def b1 : Program := ⸨prog|
nat_from_dec__zeros:
  testq %rbp, %rbp
  je nat_from_dec__small
  cmpb $48, (%rbx)
  jne nat_from_dec__sig
  incq %rbx
  decq %rbp
  jmp nat_from_dec__zeros⸩

/-- `nat_from_dec__sig:` (12 instructions). -/
def b2 : Program := ⸨prog|
nat_from_dec__sig:
  cmpq $19, %rbp
  jbe nat_from_dec__small
  cmpq $65536, %rbp
  ja nat_from_dec__decline
  movq %rbp, %rax
  xorl %edx, %edx
  movl $19, %ecx
  divq %rcx
  movq %rdx, %rcx
  testq %rcx, %rcx
  jne nat_from_dec__first
  movl $19, %ecx⸩

/-- `nat_from_dec__first:` (1 instructions). -/
def b3 : Program := ⸨prog|
nat_from_dec__first:
  xorl %r12d, %r12d⸩

/-- `nat_from_dec__chunk:` (2 instructions). -/
def b4 : Program := ⸨prog|
nat_from_dec__chunk:
  subq %rcx, %rbp
  xorl %eax, %eax⸩

/-- `nat_from_dec__digit:` (24 instructions). -/
def b5 : Program := ⸨prog|
nat_from_dec__digit:
  movzbl (%rbx), %edx
  subl $48, %edx
  leaq (%rax,%rax,4), %rax
  leaq (%rdx,%rax,2), %rax
  incq %rbx
  decq %rcx
  jne nat_from_dec__digit
  movq 712(%r14), %rdi
  movq %r12, %rsi
  movabsq $10000000000000000000, %rdx
  movq %rax, %rcx
  movq %rdi, %r8
  movq 720(%r14), %r9
  callq nat_mul1add
  cmpq $-1, %rax
  je nat_from_dec__exhausted
  movq %rax, %r12
  movl $19, %ecx
  testq %rbp, %rbp
  jne nat_from_dec__chunk
  movq 712(%r14), %rdi
  movq %r12, %rsi
  callq nat_make
  jmp nat_from_dec__ret⸩

/-- `nat_from_dec__small:` (3 instructions). -/
def b6 : Program := ⸨prog|
nat_from_dec__small:
  xorl %eax, %eax
  testq %rbp, %rbp
  je nat_from_dec__mk⸩

/-- `nat_from_dec__sdigit:` (7 instructions). -/
def b7 : Program := ⸨prog|
nat_from_dec__sdigit:
  movzbl (%rbx), %edx
  subl $48, %edx
  leaq (%rax,%rax,4), %rax
  leaq (%rdx,%rax,2), %rax
  incq %rbx
  decq %rbp
  jne nat_from_dec__sdigit⸩

/-- `nat_from_dec__mk:` (2 instructions). -/
def b8 : Program := ⸨prog|
nat_from_dec__mk:
  movq %rax, %rdi
  callq st_mk_natlit⸩

/-- `nat_from_dec__ret:` (4 instructions). -/
def b9 : Program := ⸨prog|
nat_from_dec__ret:
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `nat_from_dec__decline:` (1 instructions). -/
def b10 : Program := ⸨prog|
nat_from_dec__decline:
  jmp cl_decline⸩

/-- `nat_from_dec__exhausted:` (1 instructions). -/
def b11 : Program := ⸨prog|
nat_from_dec__exhausted:
  jmp cl_exhausted⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Node1.fn.nat_from_dec := by rfl

end ConLecheX86.Prove.Nat.FromDec
