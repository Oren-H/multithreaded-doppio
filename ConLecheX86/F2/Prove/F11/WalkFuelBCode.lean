import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.WalkFuelBCode

def b1 : Program := ⸨prog|
ib_depth_b:
  addl $1, 532(%r14)
  jb ib_depth_b__wrap⸩

def b2 : Program := ⸨prog|
ib_depth_b__run:
  subq $8, %rsp
  callq ib_depth_go_b
  addq $8, %rsp
  retq⸩

def b3 : Program := ⸨prog|
ib_depth_b__wrap:
  subq $8, %rsp
  callq walk_wrap
  addq $8, %rsp
  jmp ib_depth_b__run⸩

def b4 : Program := ⸨prog|
ib_depth_go_b:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  cmpb $5, %al
  je ib_depth_go_b__memo
  cmpb $6, %al
  je ib_depth_go_b__memo
  cmpb $7, %al
  je ib_depth_go_b__memo
  cmpb $8, %al
  je ib_depth_go_b__memo
  cmpb $11, %al
  je ib_depth_go_b__memo
  movl $1, %eax
  retq⸩

def b5 : Program := ⸨prog|
ib_depth_go_b__memo:
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq 928(%r14), %rcx
  addq $9437184, %rcx
  cmpq %rdi, 0(%rcx)
  jne ib_depth_go_b__miss
  movl 532(%r14), %edx
  cmpl %edx, 8(%rcx)
  jne ib_depth_go_b__miss
  movl 12(%rcx), %eax
  retq⸩

def b6 : Program := ⸨prog|
ib_depth_go_b__miss:
  pushq %rdi
  pushq %rcx
  pushq %r12
  cmpb $8, %al
  je ib_depth_go_b__let
  cmpb $11, %al
  je ib_depth_go_b__proj
  movl 4(%r15,%rdi,4), %edi
  callq ib_depth_go_b
  movl %eax, %r12d
  movq 16(%rsp), %rdi
  movl 8(%r15,%rdi,4), %edi
  callq ib_depth_go_b
  jmp ib_depth_go_b__max1⸩

def b7 : Program := ⸨prog|
ib_depth_go_b__let:
  movl 8(%r15,%rdi,4), %edi
  callq ib_depth_go_b
  movl %eax, %r12d
  movq 16(%rsp), %rdi
  movl 12(%r15,%rdi,4), %edi
  callq ib_depth_go_b
  cmpl %r12d, %eax
  jb ib_depth_go_b__let_b
  movl %eax, %r12d⸩

def b8 : Program := ⸨prog|
ib_depth_go_b__let_b:
  movq 16(%rsp), %rdi
  movl 24(%r15,%rdi,4), %edi
  callq ib_depth_go_b⸩

def b9 : Program := ⸨prog|
ib_depth_go_b__max1:
  cmpl %r12d, %eax
  jae ib_depth_go_b__inc
  movl %r12d, %eax⸩

def b10 : Program := ⸨prog|
ib_depth_go_b__inc:
  addl $1, %eax
  jmp ib_depth_go_b__put⸩

def b11 : Program := ⸨prog|
ib_depth_go_b__proj:
  movl 12(%r15,%rdi,4), %edi
  callq ib_depth_go_b
  addl $1, %eax⸩

def b12 : Program := ⸨prog|
ib_depth_go_b__put:
  popq %r12
  popq %rcx
  popq %rdi
  movq %rdi, 0(%rcx)
  movl 532(%r14), %edx
  movl %edx, 8(%rcx)
  movl %eax, 12(%rcx)
  retq⸩

def code : Program :=
  b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12

end ConLecheX86.F2.Prove.F11.WalkFuelBCode
