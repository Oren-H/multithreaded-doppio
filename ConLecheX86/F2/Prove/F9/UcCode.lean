import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F9.UcCode

set_option maxRecDepth 8192

/-- `cv_resolve__fail:` (3 instructions). -/
def b1 : Program := ⸨prog|
cv_resolve__fail:
  movq %rbx, %rdi
  popq %rbx
  jmp unres_class⸩

/-- `unres_class:` (21 instructions). -/
def b2 : Program := ⸨prog|
unres_class:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movl %edi, %ebp
  xorl %r12d, %r12d
  cmpq $0, 536(%r14)
  sete %r12b
  movq 928(%r14), %rbx
  addq $5242880, %rbx
  movl $2, %edi
  callq lit_ok
  testl %eax, %eax
  jne unres_class__sorry⸩

/-- `unres_class__str:` (2 instructions). -/
def b3 : Program := ⸨prog|
unres_class__str:
  addl $1, 532(%r14)
  jb unres_class__wrap1⸩

/-- `unres_class__go1:` (5 instructions). -/
def b4 : Program := ⸨prog|
unres_class__go1:
  xorl %r13d, %r13d
  movq %rbp, %rdi
  callq uc_go
  testl %eax, %eax
  je cl_decline⸩

/-- `unres_class__sorry:` (2 instructions). -/
def b5 : Program := ⸨prog|
unres_class__sorry:
  addl $1, 532(%r14)
  jb unres_class__wrap2⸩

/-- `unres_class__go2:` (6 instructions). -/
def b6 : Program := ⸨prog|
unres_class__go2:
  movl 8288(%r14), %r13d
  movq %rbp, %rdi
  callq uc_go
  testl %eax, %eax
  je cl_decline
  jmp cl_reject⸩

/-- `unres_class__wrap1:` (2 instructions). -/
def b7 : Program := ⸨prog|
unres_class__wrap1:
  callq walk_wrap
  jmp unres_class__go1⸩

/-- `unres_class__wrap2:` (2 instructions). -/
def b8 : Program := ⸨prog|
unres_class__wrap2:
  callq walk_wrap
  jmp unres_class__go2⸩

/-- `uc_go:` (26 instructions). -/
def b9 : Program := ⸨prog|
uc_go:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  cmpb $5, %al
  je uc_go__c3
  cmpb $4, %al
  je uc_go__const
  cmpb $6, %al
  je uc_go__c3
  cmpb $7, %al
  je uc_go__c3
  cmpb $1, %al
  je uc_go__one
  cmpb $3, %al
  je uc_go__one
  cmpb $2, %al
  je uc_go__compound
  cmpb $8, %al
  je uc_go__compound
  cmpb $11, %al
  je uc_go__compound
  cmpb $9, %al
  je uc_go__one
  cmpb $10, %al
  je uc_go__strlit
  jmp cl_exhausted⸩

/-- `uc_go__one:` (2 instructions). -/
def b10 : Program := ⸨prog|
uc_go__one:
  movl $1, %eax
  retq⸩

/-- `uc_go__const:` (5 instructions). -/
def b11 : Program := ⸨prog|
uc_go__const:
  movl 8(%r15,%rdi,4), %ecx
  xorl %eax, %eax
  cmpl %r13d, %ecx
  setne %al
  retq⸩

/-- `uc_go__strlit:` (6 instructions). -/
def b12 : Program := ⸨prog|
uc_go__strlit:
  cmpl $0, 12(%r15,%rdi,4)
  jne uc_go__one
  xorl %eax, %eax
  testl %r13d, %r13d
  setne %al
  retq⸩

/-- `uc_go__compound:` (10 instructions). -/
def b13 : Program := ⸨prog|
uc_go__compound:
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq %rbx, %rcx
  cmpq %rdi, 0(%rcx)
  jne uc_go__miss
  movl 532(%r14), %edx
  cmpl %edx, 8(%rcx)
  je uc_go__one⸩

/-- `uc_go__miss:` (10 instructions). -/
def b14 : Program := ⸨prog|
uc_go__miss:
  pushq %rbp
  movq %rdi, %rbp
  cmpb $2, %al
  je uc_go__second
  cmpb $11, %al
  je uc_go__proj
  movl 8(%r15,%rbp,4), %edi
  callq uc_go
  testl %eax, %eax
  je uc_go__pop⸩

/-- `uc_go__second:` (10 instructions). -/
def b15 : Program := ⸨prog|
uc_go__second:
  movl 12(%r15,%rbp,4), %edi
  callq uc_go
  testl %eax, %eax
  je uc_go__pop
  cmpb $8, 0(%r15,%rbp,4)
  jne uc_go__mark
  movl 24(%r15,%rbp,4), %edi
  callq uc_go
  testl %eax, %eax
  je uc_go__pop
  jmp uc_go__mark⸩

/-- `uc_go__c3:`. -/
def bc3 : Program := ⸨prog|
uc_go__c3:
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq %rbx, %rcx
  cmpq %rdi, 0(%rcx)
  jne uc_go__m3
  movl 532(%r14), %edx
  cmpl %edx, 8(%rcx)
  je uc_go__one⸩

/-- `uc_go__m3:`. -/
def bm3 : Program := ⸨prog|
uc_go__m3:
  pushq %rbp
  movq %rdi, %rbp
  movl 4(%r15,%rbp,4), %edi
  callq uc_go
  testl %eax, %eax
  je uc_go__pop
  movl 8(%r15,%rbp,4), %edi
  callq uc_go
  testl %eax, %eax
  je uc_go__pop⸩

/-- `uc_go__mark:` (12 instructions). -/
def b16 : Program := ⸨prog|
uc_go__mark:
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

/-- `uc_go__pop:` (2 instructions). -/
def b17 : Program := ⸨prog|
uc_go__pop:
  popq %rbp
  retq⸩

/-- `uc_go__proj:` (4 instructions). -/
def b18 : Program := ⸨prog|
uc_go__proj:
  xorl %eax, %eax
  cmpl %r13d, 8(%r15,%rbp,4)
  je uc_go__pop
  jmp uc_go__second⸩

end ConLecheX86.F2.Prove.F9.UcCode
