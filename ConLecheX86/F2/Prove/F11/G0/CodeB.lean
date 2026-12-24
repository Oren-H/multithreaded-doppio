import Kraken.X64.Parser
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.G0.CodeB

def b0 : Program := ⸨prog|
ib_fvar_range_b:
  movl %edi, %edi
  testl $256, 0(%r15,%rdi,4)
  je ib_fvar_range_b__zero
  pushq %rbx
  addl $1, 532(%r14)
  jb ib_fvar_range_b__wrap⸩

def b1 : Program := ⸨prog|
ib_fvar_range_b__go:
  movq 928(%r14), %rbx
  addq $7340032, %rbx
  callq ib_fvr_go_b
  popq %rbx
  retq⸩

def b2 : Program := ⸨prog|
ib_fvar_range_b__wrap:
  callq walk_wrap
  jmp ib_fvar_range_b__go⸩

def b3 : Program := ⸨prog|
ib_fvar_range_b__zero:
  xorl %eax, %eax
  retq⸩

def b4 : Program := ⸨prog|
ib_fvr_go_b:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  testl $256, %eax
  je ib_fvr_go_b__zero
  cmpb $2, %al
  je ib_fvr_go_b__fvar
  cmpb $5, %al
  je ib_fvr_go_b__c3
  cmpb $6, %al
  je ib_fvr_go_b__c3
  cmpb $7, %al
  je ib_fvr_go_b__c3
  cmpb $8, %al
  je ib_fvr_go_b__memo
  cmpb $11, %al
  je ib_fvr_go_b__memo⸩

def b5 : Program := ⸨prog|
ib_fvr_go_b__zero:
  xorl %eax, %eax
  retq⸩

def b6 : Program := ⸨prog|
ib_fvr_go_b__fvar:
  movl 8(%r15,%rdi,4), %eax
  addq $1, %rax
  retq⸩

def b7 : Program := ⸨prog|
ib_fvr_go_b__memo:
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq %rbx, %rcx
  cmpq %rdi, 0(%rcx)
  jne ib_fvr_go_b__miss
  movl 532(%r14), %edx
  cmpl %edx, 8(%rcx)
  jne ib_fvr_go_b__miss
  movl 12(%rcx), %eax
  addq $1, %rax
  retq⸩

def b8 : Program := ⸨prog|
ib_fvr_go_b__miss:
  pushq %rbp
  pushq %r12
  subq $8, %rsp
  movq %rdi, %rbp
  cmpb $11, %al
  je ib_fvr_go_b__proj
  movl 8(%r15,%rbp,4), %edi
  callq ib_fvr_go_b
  movq %rax, %r12
  movl 12(%r15,%rbp,4), %edi
  callq ib_fvr_go_b
  cmpq %r12, %rax
  cmovaq %rax, %r12
  cmpb $8, 0(%r15,%rbp,4)
  jne ib_fvr_go_b__write
  movl 24(%r15,%rbp,4), %edi
  callq ib_fvr_go_b
  cmpq %r12, %rax
  cmovaq %rax, %r12
  jmp ib_fvr_go_b__write⸩

def b9 : Program := ⸨prog|
ib_fvr_go_b__proj:
  movl 12(%r15,%rbp,4), %edi
  callq ib_fvr_go_b
  movq %rax, %r12
  jmp ib_fvr_go_b__write⸩

def b10 : Program := ⸨prog|
ib_fvr_go_b__c3:
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq %rbx, %rcx
  cmpq %rdi, 0(%rcx)
  jne ib_fvr_go_b__m3
  movl 532(%r14), %edx
  cmpl %edx, 8(%rcx)
  jne ib_fvr_go_b__m3
  movl 12(%rcx), %eax
  addq $1, %rax
  retq⸩

def b11 : Program := ⸨prog|
ib_fvr_go_b__m3:
  pushq %rbp
  pushq %r12
  subq $8, %rsp
  movq %rdi, %rbp
  movl 4(%r15,%rbp,4), %edi
  callq ib_fvr_go_b
  movq %rax, %r12
  movl 8(%r15,%rbp,4), %edi
  callq ib_fvr_go_b
  cmpq %r12, %rax
  cmovaq %rax, %r12⸩

def b12 : Program := ⸨prog|
ib_fvr_go_b__write:
  movabsq $11400714819323198485, %rcx
  imulq %rbp, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq %rbx, %rcx
  movq %rbp, 0(%rcx)
  movl 532(%r14), %edx
  movl %edx, 8(%rcx)
  leaq -1(%r12), %rdx
  movl %edx, 12(%rcx)
  movq %r12, %rax
  addq $8, %rsp
  popq %r12
  popq %rbp
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12

end ConLecheX86.F2.Prove.F11.G0.CodeB
