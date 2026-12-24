import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F9.CrBCode
open_if_ns ConLecheX86.Prove.F9.CrCode ConLecheX86.Prove.F9 ConLecheX86.Prove

set_option maxRecDepth 8192

def b0 : Program := ⸨prog|
consts_resolve_b:
  pushq %rbx
  pushq %r12
  subq $8, %rsp
  xorl %r12d, %r12d
  cmpq $0, 536(%r14)
  sete %r12b
  addl $1, 532(%r14)
  jb consts_resolve_b__wrap⸩

def b1 : Program := ⸨prog|
consts_resolve_b__go:
  movq 928(%r14), %rbx
  addq $5242880, %rbx
  movl %edi, %edi
  callq cr_go_b
  addq $8, %rsp
  popq %r12
  popq %rbx
  retq⸩

def b2 : Program := ⸨prog|
consts_resolve_b__wrap:
  callq walk_wrap
  jmp consts_resolve_b__go⸩

def b3 : Program := ⸨prog|
cr_go_b:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  testl $1024, %eax
  je cr_go_b__one
  cmpb $5, %al
  je cr_go_b__c3⸩

def b4t : Program := ⸨prog|
cr_go_b__t1:
  cmpb $4, %al
  je cr_go_b__const
  cmpb $6, %al
  je cr_go_b__c3
  cmpb $7, %al
  je cr_go_b__c3
  cmpb $1, %al
  je cr_go_b__one
  cmpb $3, %al
  je cr_go_b__one
  cmpb $2, %al
  je cr_go_b__compound
  cmpb $8, %al
  je cr_go_b__compound
  cmpb $11, %al
  je cr_go_b__compound
  cmpb $9, %al
  je cr_go_b__natlit
  cmpb $10, %al
  je cr_go_b__strlit
  jmp cl_exhausted⸩

def b5 : Program := ⸨prog|
cr_go_b__one:
  movl $1, %eax
  retq⸩

def b6 : Program := ⸨prog|
cr_go_b__const:
  movl 8(%r15,%rdi,4), %edi
  jmp cr_find⸩

def b7 : Program := ⸨prog|
cr_go_b__natlit:
  movl $8204, %edi
  movl $3, %esi
  jmp cr_names⸩

def b8 : Program := ⸨prog|
cr_go_b__strlit:
  jmp lit_stored⸩

def b9 : Program := ⸨prog|
cr_go_b__compound:
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq %rbx, %rcx
  cmpq %rdi, 0(%rcx)
  jne cr_go_b__miss
  movl 532(%r14), %edx
  cmpl %edx, 8(%rcx)
  je cr_go_b__one⸩

def b10 : Program := ⸨prog|
cr_go_b__miss:
  pushq %rbp
  movq %rdi, %rbp
  cmpb $2, %al
  je cr_go_b__second
  cmpb $11, %al
  je cr_go_b__proj
  movl 8(%r15,%rbp,4), %edi
  callq cr_go_b
  testl %eax, %eax
  je cr_go_b__pop⸩

def b11 : Program := ⸨prog|
cr_go_b__second:
  movl 12(%r15,%rbp,4), %edi
  callq cr_go_b
  testl %eax, %eax
  je cr_go_b__pop
  cmpb $8, 0(%r15,%rbp,4)
  jne cr_go_b__mark
  movl 24(%r15,%rbp,4), %edi
  callq cr_go_b
  testl %eax, %eax
  je cr_go_b__pop
  jmp cr_go_b__mark⸩

def b12 : Program := ⸨prog|
cr_go_b__c3:
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq %rbx, %rcx
  cmpq %rdi, 0(%rcx)
  jne cr_go_b__m3
  movl 532(%r14), %edx
  cmpl %edx, 8(%rcx)
  je cr_go_b__one⸩

def b13 : Program := ⸨prog|
cr_go_b__m3:
  pushq %rbp
  movq %rdi, %rbp
  movl 4(%r15,%rbp,4), %edi
  testl $1024, 0(%r15,%rdi,4)
  je cr_go_b__k1
  callq cr_go_set_b
  testl %eax, %eax
  je cr_go_b__pop⸩

def b13k : Program := ⸨prog|
cr_go_b__k1:
  movl 8(%r15,%rbp,4), %edi
  testl $1024, 0(%r15,%rdi,4)
  je cr_go_b__mark
  callq cr_go_set_b
  testl %eax, %eax
  je cr_go_b__pop⸩

def b14 : Program := ⸨prog|
cr_go_b__mark:
  movabsq $11400714819323198485, %rcx
  imulq %rbp, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq %rbx, %rcx
  movq %rbp, 0(%rcx)
  movl 532(%r14), %edx
  movl $1, %eax
  shlq $32, %rax
  orq %rdx, %rax
  movq %rax, 8(%rcx)
  movl $1, %eax⸩

def b15 : Program := ⸨prog|
cr_go_b__pop:
  popq %rbp
  retq⸩

def b16 : Program := ⸨prog|
cr_go_b__proj:
  movl 8(%r15,%rbp,4), %edi
  callq cr_find
  testl %eax, %eax
  je cr_go_b__pop
  jmp cr_go_b__second⸩

def bpad : Program := ⸨prog|
  movq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax⸩

def bset : Program := ⸨prog|
cr_go_set_b:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  cmpb $5, %al
  je cr_go_b__c3
  jmp cr_go_b__t1⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4t ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b13k ++ b14 ++ b15 ++ b16 ++ bpad ++ bset

end ConLecheX86.F2.Prove.F9.CrBCode
