import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Ctx.PlaceCode

/-- `ctx_place:` (15 instructions). -/
def p0 : Program := ⸨prog|
ctx_place:
  movl 0(%r15,%rdi,4), %eax
  cmpb $2, %al
  je ctx_place__fvar
  imull $-1640531535, %edi, %ecx
  shrl $16, %ecx
  shlq $4, %rcx
  subq $1048576, %rcx
  cmpl %edi, 56098816(%r14,%rcx)
  jb ctx_place__miss
  ja ctx_place_over
  movzwl 56098820(%r14,%rcx), %eax
  movq 56098824(%r14,%rcx), %rdx
  cmpq %rdx, 54525952(%r14,%rax,8)
  jne ctx_place__old
  retq⸩

/-- `ctx_place__old:` (1 instruction). -/
def p1 : Program := ⸨prog|
ctx_place__old:
  movl 0(%r15,%rdi,4), %eax⸩

/-- `ctx_place__miss:` (21 instructions). -/
def p2 : Program := ⸨prog|
ctx_place__miss:
  cmpq 4000(%r14), %rsp
  jb ctx_place__low
  addq $1, 3976(%r14)
  js ctx_place__deep
  pushq %rcx
  pushq %rdi
  cmpb $8, %al
  je ctx_place__let
  cmpb $11, %al
  je ctx_place_proj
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

/-- `ctx_place__put:` (7 instructions). -/
def p4 : Program := ⸨prog|
ctx_place__put:
  popq %rdi
  popq %rcx
  cmpq $-1048576, %rcx
  jb ctx_place_keep
  movq 54525952(%r14,%rax,8), %rdx
  testq %rdx, %rdx
  je ctx_place_number⸩

/-- `ctx_place__write:` (6 instructions). -/
def p5 : Program := ⸨prog|
ctx_place__write:
  movl %edi, 56098816(%r14,%rcx)
  movl 3640(%r14), %r8d
  leal (%rax,%r8), %r8d
  movl %r8d, 56098820(%r14,%rcx)
  movq %rdx, 56098824(%r14,%rcx)
  retq⸩

/-- `ctx_place__let:` (7 instructions). -/
def p6 : Program := ⸨prog|
ctx_place__let:
  movl 8(%r15,%rdi,4), %edi
  xorl %eax, %eax
  testl $256, 0(%r15,%rdi,4)
  je ctx_place__let_v
  callq ctx_place
  testl %eax, %eax
  js ctx_place__none2⸩

/-- `ctx_place__let_v:` (11 instructions). -/
def p7 : Program := ⸨prog|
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
def p8 : Program := ⸨prog|
ctx_place__let_b:
  movq (%rsp), %rdi
  movl 24(%r15,%rdi,4), %edi
  jmp ctx_place__last⸩

/-- `ctx_place__fvar:` (8 instructions). -/
def p9 : Program := ⸨prog|
ctx_place__fvar:
  movl 20(%r15,%rdi,4), %eax
  cmpq 3672(%r14), %rax
  jae ctx_place_num
  movq %rax, %rdx
  shlq $4, %rdx
  cmpl %edi, 277872640(%r14,%rdx)
  jne ctx_place_num
  retq⸩

def p9n1 : Program := ⸨prog|
ctx_place__low:
  cmpq 56(%r14), %rsp
  jb ctx_place__none⸩

def pDeep : Program := ⸨prog|
ctx_place__deep:
  movq $1, 3944(%r14)
  movl $-1, 3908(%r14)
  jmp ctx_place__none⸩

/-- `ctx_place__none2:` (2 instructions). -/
def p10 : Program := ⸨prog|
ctx_place__none2:
  popq %rdi
  popq %rcx⸩

/-- `ctx_place__none:` (6 instructions). -/
def p11 : Program := ⸨prog|
ctx_place__none:
  movl $-1, %eax
  retq
  retq
  retq
  retq
  retq⸩

def p11F : Program := ⸨prog|
  movabsq $0, %rax
  retq
  retq
  retq
  movabsq $0, %rax
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax⸩

def code : Program := p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8 ++ p9 ++ p9n1 ++ pDeep ++ p10 ++ p11 ++ p11F

def q0 : Program := ⸨prog|
ctx_place_number:
  movq 3664(%r14), %rdx
  addq $1, %rdx
  jb ctx_place__none
  movq %rdx, 3664(%r14)
  movq %rdx, 54525952(%r14,%rax,8)
  jmp ctx_place__write⸩

def q1 : Program := ⸨prog|
ctx_place_proj:
  movl 12(%r15,%rdi,4), %edi
  xorl %eax, %eax
  jmp ctx_place__last⸩

def q2 : Program := ⸨prog|
ctx_place_num:
  movl 8(%r15,%rdi,4), %eax
  cmpl $65536, %eax
  jae ctx_place__none
  xorl %eax, %eax
  retq⸩

def q3 : Program := ⸨prog|
ctx_place_over:
  cmpq $1, 96(%r14)
  je ctx_place__miss
  movl 56098820(%r14,%rcx), %r8d
  movl 3640(%r14), %edx
  xorl %edx, %r8d
  shrl $16, %r8d
  jne ctx_place__miss
  subq $65534, %rdx
  shlq $32, %rdx
  addq %rdi, %rdx
  movl 3908(%r14), %eax
  movl %eax, 3912(%r14)
  addq $2, 3976(%r14)
  callq wk_look
  testl %eax, %eax
  je ctx_place_over__make
  subl $1, %eax
  retq⸩

def q4 : Program := ⸨prog|
ctx_place_over__make:
  cmpl $-1, 3908(%r14)
  jne ctx_place_over__miss
  movl 3912(%r14), %eax
  movl %eax, 3908(%r14)⸩

def q4n1 : Program := ⸨prog|
ctx_place_over__miss:
  movl 0(%r15,%rdi,4), %eax
  jmp ctx_place__miss⸩

def q4n1F : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  retq
  retq
  retq
  retq⸩

def q5 : Program := ⸨prog|
ctx_place_keep:
  movl 3640(%r14), %edx
  subq $65534, %rdx
  shlq $32, %rdx
  addq %rdi, %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  leal 1(%rax), %edx
  movl %edx, 278921224(%r14,%rcx,8)
  retq⸩

def codeK : Program := q0 ++ q1 ++ q2 ++ q3 ++ q4 ++ q4n1 ++ q4n1F ++ q5

end ConLecheX86.F2.Prove.Ctx.PlaceCode
