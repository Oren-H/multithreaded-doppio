import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Ctx.PlaceCode

/-- `ctx_place:` (14 instructions). -/
def p0 : Program := ⸨prog|
ctx_place:
  movl 0(%r15,%rdi,4), %eax
  cmpb $2, %al
  je ctx_place__fvar
  imull $-1640531535, %edi, %ecx
  shrl $16, %ecx
  shlq $4, %rcx
  addq %r14, %rcx
  cmpl %edi, 55050240(%rcx)
  jne ctx_place__miss
  movl 55050244(%rcx), %eax
  movq 55050248(%rcx), %rdx
  cmpq %rdx, 54525952(%r14,%rax,8)
  jne ctx_place__old
  retq⸩

/-- `ctx_place__old:` (1 instruction). -/
def p1 : Program := ⸨prog|
ctx_place__old:
  movl 0(%r15,%rdi,4), %eax⸩

/-- `ctx_place__miss:` (19 instructions). -/
def p2 : Program := ⸨prog|
ctx_place__miss:
  cmpq 56(%r14), %rsp
  jb ctx_place__none
  pushq %rcx
  pushq %rdi
  cmpb $8, %al
  je ctx_place__let
  cmpb $11, %al
  je ctx_place__proj
  movl 4(%r15,%rdi,4), %esi
  movl 8(%r15,%rdi,4), %edi
  xorl %eax, %eax
  testl $256, 0(%r15,%rsi,4)
  je ctx_place__last
  pushq %rdi
  movl %esi, %edi
  callq ctx_place
  popq %rdi
  testl %eax, %eax
  js ctx_place__none2⸩

/-- `ctx_place__last:` (9 instructions). -/
def p3 : Program := ⸨prog|
ctx_place__last:
  testl $256, 0(%r15,%rdi,4)
  je ctx_place__put
  pushq %rax
  callq ctx_place
  popq %rdx
  testl %eax, %eax
  js ctx_place__none2
  cmpl %edx, %eax
  cmovbl %edx, %eax⸩

/-- `ctx_place__put:` (5 instructions). -/
def p4 : Program := ⸨prog|
ctx_place__put:
  popq %rdi
  popq %rcx
  movq 54525952(%r14,%rax,8), %rdx
  testq %rdx, %rdx
  je ctx_place__number⸩

/-- `ctx_place__write:` (4 instructions). -/
def p5 : Program := ⸨prog|
ctx_place__write:
  movl %edi, 55050240(%rcx)
  movl %eax, 55050244(%rcx)
  movq %rdx, 55050248(%rcx)
  retq⸩

/-- `ctx_place__number:` (6 instructions). -/
def p6 : Program := ⸨prog|
ctx_place__number:
  movq 3664(%r14), %rdx
  addq $1, %rdx
  jb ctx_place__none
  movq %rdx, 3664(%r14)
  movq %rdx, 54525952(%r14,%rax,8)
  jmp ctx_place__write⸩

/-- `ctx_place__let:` (7 instructions). -/
def p7 : Program := ⸨prog|
ctx_place__let:
  movl 8(%r15,%rdi,4), %edi
  xorl %eax, %eax
  testl $256, 0(%r15,%rdi,4)
  je ctx_place__let_v
  callq ctx_place
  testl %eax, %eax
  js ctx_place__none2⸩

/-- `ctx_place__let_v:` (11 instructions). -/
def p8 : Program := ⸨prog|
ctx_place__let_v:
  movq (%rsp), %rdi
  movl 12(%r15,%rdi,4), %edi
  testl $256, 0(%r15,%rdi,4)
  je ctx_place__let_b
  pushq %rax
  callq ctx_place
  popq %rdx
  testl %eax, %eax
  js ctx_place__none2
  cmpl %edx, %eax
  cmovbl %edx, %eax⸩

/-- `ctx_place__let_b:` (3 instructions). -/
def p9 : Program := ⸨prog|
ctx_place__let_b:
  movq (%rsp), %rdi
  movl 24(%r15,%rdi,4), %edi
  jmp ctx_place__last⸩

/-- `ctx_place__proj:` (3 instructions). -/
def p10 : Program := ⸨prog|
ctx_place__proj:
  movl 12(%r15,%rdi,4), %edi
  xorl %eax, %eax
  jmp ctx_place__last⸩

/-- `ctx_place__fvar:` (8 instructions). -/
def p11 : Program := ⸨prog|
ctx_place__fvar:
  movl 20(%r15,%rdi,4), %eax
  cmpq 3672(%r14), %rax
  jae ctx_place__num
  movq %rax, %rdx
  shlq $4, %rdx
  cmpl %edi, 277872640(%r14,%rdx)
  jne ctx_place__num
  retq⸩

/-- `ctx_place__num:` (5 instructions). -/
def p12 : Program := ⸨prog|
ctx_place__num:
  movl 8(%r15,%rdi,4), %eax
  cmpl $65536, %eax
  jae ctx_place__none
  xorl %eax, %eax
  retq⸩

/-- `ctx_place__none2:` (2 instructions). -/
def p13 : Program := ⸨prog|
ctx_place__none2:
  popq %rdi
  popq %rcx⸩

/-- `ctx_place__none:` (2 instructions). -/
def p14 : Program := ⸨prog|
ctx_place__none:
  movl $-1, %eax
  retq⸩

/-- `ctx_place`'s blocks. -/
def code : Program := p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8 ++ p9 ++ p10 ++ p11 ++ p12 ++ p13 ++ p14

end ConLecheX86.F2.Prove.Ctx.PlaceCode
