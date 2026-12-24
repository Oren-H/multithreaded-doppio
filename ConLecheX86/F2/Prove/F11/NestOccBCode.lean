import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.NestOccBCode

def b0 : Program := ⸨prog|
ib_nest_occ_b:
  addl $1, 532(%r14)
  jb ib_nest_occ_b__wrap⸩

def b1 : Program := ⸨prog|
ib_nest_occ_b__run:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  movq %rcx, %r13
  movl %r8d, %edi
  subq $8, %rsp
  callq ib_nest_occ_go_b
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def b2 : Program := ⸨prog|
ib_nest_occ_b__wrap:
  subq $8, %rsp
  callq walk_wrap
  addq $8, %rsp
  jmp ib_nest_occ_b__run⸩

def b3 : Program := ⸨prog|
ib_nest_occ_go_b:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  cmpb $2, %al
  je ib_nest_occ_go_b__fvar
  cmpb $4, %al
  je ib_nest_occ_go_b__const
  cmpb $5, %al
  je ib_nest_occ_go_b__memo
  cmpb $6, %al
  je ib_nest_occ_go_b__memo
  cmpb $7, %al
  je ib_nest_occ_go_b__memo
  cmpb $8, %al
  je ib_nest_occ_go_b__memo
  cmpb $11, %al
  je ib_nest_occ_go_b__memo
  xorl %eax, %eax
  retq⸩

def b4 : Program := ⸨prog|
ib_nest_occ_go_b__fvar:
  movl 8(%r15,%rdi,4), %ecx
  xorl %eax, %eax
  cmpq %r12, %rcx
  jb ib_nest_occ_go_b__ret
  cmpq %r13, %rcx
  jae ib_nest_occ_go_b__ret
  movl $1, %eax⸩

def b5 : Program := ⸨prog|
ib_nest_occ_go_b__ret:
  retq⸩

def b6 : Program := ⸨prog|
ib_nest_occ_go_b__const:
  movl 8(%r15,%rdi,4), %edx
  movq %rbx, %rdi
  movq %rbp, %rsi
  subq $8, %rsp
  callq lps_has
  addq $8, %rsp
  retq⸩

def b7 : Program := ⸨prog|
ib_nest_occ_go_b__memo:
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq 928(%r14), %rcx
  addq $8388608, %rcx
  cmpq %rdi, 0(%rcx)
  jne ib_nest_occ_go_b__miss
  movl 532(%r14), %edx
  cmpl %edx, 8(%rcx)
  jne ib_nest_occ_go_b__miss
  movl 12(%rcx), %eax
  retq⸩

def b8 : Program := ⸨prog|
ib_nest_occ_go_b__miss:
  pushq %rdi
  pushq %rcx
  subq $8, %rsp
  cmpb $8, %al
  je ib_nest_occ_go_b__let
  cmpb $11, %al
  je ib_nest_occ_go_b__proj
  movl 4(%r15,%rdi,4), %edi
  callq ib_nest_occ_go_b
  testl %eax, %eax
  jne ib_nest_occ_go_b__put
  movq 16(%rsp), %rdi
  movl 8(%r15,%rdi,4), %edi
  callq ib_nest_occ_go_b
  jmp ib_nest_occ_go_b__put⸩

def b9 : Program := ⸨prog|
ib_nest_occ_go_b__let:
  movl 8(%r15,%rdi,4), %edi
  callq ib_nest_occ_go_b
  testl %eax, %eax
  jne ib_nest_occ_go_b__put
  movq 16(%rsp), %rdi
  movl 12(%r15,%rdi,4), %edi
  callq ib_nest_occ_go_b
  testl %eax, %eax
  jne ib_nest_occ_go_b__put
  movq 16(%rsp), %rdi
  movl 24(%r15,%rdi,4), %edi
  callq ib_nest_occ_go_b
  jmp ib_nest_occ_go_b__put⸩

def b10 : Program := ⸨prog|
ib_nest_occ_go_b__proj:
  movl 12(%r15,%rdi,4), %edi
  callq ib_nest_occ_go_b⸩

def b11 : Program := ⸨prog|
ib_nest_occ_go_b__put:
  addq $8, %rsp
  popq %rcx
  popq %rdi
  movq %rdi, 0(%rcx)
  movl 532(%r14), %edx
  movl %edx, 8(%rcx)
  movl %eax, 12(%rcx)
  retq⸩

def code : Program :=
  b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11

end ConLecheX86.F2.Prove.F11.NestOccBCode
