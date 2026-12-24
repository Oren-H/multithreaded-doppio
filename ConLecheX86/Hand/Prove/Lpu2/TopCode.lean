import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.Prove.Lpu2.TopCode

set_option maxRecDepth 8192

/-- `all_lparams_defined:` (14 instructions). -/
def a0 : Program := ⸨prog|
all_lparams_defined:
  movl %esi, %esi
  movl $1, %eax
  testl $512, 0(%r15,%rsi,4)
  je all_lparams_defined__ret
  pushq %rbx
  pushq %r12
  subq $8, %rsp
  movq %rdi, %r12
  movq %rsi, 0(%rsp)
  cmpq $0, 58265664(%r14)
  je all_lparams_defined__ask
  callq names_first
  cmpl $2, %eax
  jne all_lparams_defined__out⸩

/-- `all_lparams_defined__ask:` (9 instructions). -/
def a1 : Program := ⸨prog|
all_lparams_defined__ask:
  leaq 276824064(%r14), %rbx
  movq 0(%rsp), %rdi
  callq lpu_go_set
  testq %rax, %rax
  js all_lparams_defined__other
  movq %r12, %rdi
  movq %rax, %rsi
  callq lpu_subset
  jmp all_lparams_defined__out⸩

/-- `all_lparams_defined__other:` (8 instructions). -/
def a2 : Program := ⸨prog|
all_lparams_defined__other:
  movq 0(%rsp), %rdi
  callq lpu2_go
  testq %rdx, %rdx
  js all_lparams_defined__fall
  movq %r12, %rdi
  movq %rax, %rsi
  callq lpu2_subset
  jmp all_lparams_defined__out⸩

/-- `all_lparams_defined__fall:` (2 instructions). -/
def a3 : Program := ⸨prog|
all_lparams_defined__fall:
  movq %r12, %rdi
  movq 0(%rsp), %rsi⸩

/-- `all_lparams_defined__base:` (2 instructions). -/
def a4 : Program := ⸨prog|
all_lparams_defined__base:
  addl $1, 532(%r14)
  jb all_lparams_defined__wrap⸩

/-- `all_lparams_defined__go:` (10 instructions). -/
def a5 : Program := ⸨prog|
all_lparams_defined__go:
  movq 928(%r14), %rbx
  addq $6291456, %rbx
  movq %rdi, %r12
  movq %rsi, %rdi
  movq $-1, %r10
  callq lp_go
  testl %eax, %eax
  jne all_lparams_defined__out
  testq %r10, %r10
  je cl_exhausted⸩

/-- `all_lparams_defined__out:` (3 instructions). -/
def a6 : Program := ⸨prog|
all_lparams_defined__out:
  addq $8, %rsp
  popq %r12
  popq %rbx⸩

/-- `all_lparams_defined__ret:` (1 instruction). -/
def a7 : Program := ⸨prog|
all_lparams_defined__ret:
  retq⸩

/-- `all_lparams_defined__wrap:` (2 instructions). -/
def a8 : Program := ⸨prog|
all_lparams_defined__wrap:
  callq walk_wrap
  jmp all_lparams_defined__go⸩

/-- `lp_go:` (7 instructions). -/
def a9 : Program := ⸨prog|
lp_go:
  cmpq 56(%r14), %rsp
  jb lp_go__out
  movl 0(%r15,%rdi,4), %eax
  testl $512, %eax
  je lp_go__one
  cmpb $5, %al
  je lp_go__c3⸩

/-- `lp_go__t1:` (33 instructions). -/
def a10 : Program := ⸨prog|
lp_go__t1:
  cmpb $4, %al
  je lp_go__compound
  cmpb $6, %al
  je lp_go__c3
  cmpb $7, %al
  je lp_go__c3
  cmpb $3, %al
  je lp_go__compound
  cmpb $20, %al
  je lp_go__param
  cmpb $21, %al
  je lp_go__compound
  cmpb $17, %al
  je lp_go__compound
  cmpb $18, %al
  je lp_go__compound
  cmpb $19, %al
  je lp_go__compound
  cmpb $2, %al
  je lp_go__compound
  cmpb $8, %al
  je lp_go__compound
  cmpb $11, %al
  je lp_go__compound
  cmpb $1, %al
  je lp_go__one
  cmpb $9, %al
  je lp_go__one
  cmpb $10, %al
  je lp_go__one
  cmpb $16, %al
  je lp_go__one
  jmp cl_exhausted⸩

/-- `lp_go__one:` (2 instructions). -/
def a11 : Program := ⸨prog|
lp_go__one:
  movl $1, %eax
  retq⸩

/-- `lp_go__param:` (5 instructions). -/
def a12 : Program := ⸨prog|
lp_go__param:
  movl 8(%r15,%rdi,4), %edx
  movl (%r12), %ecx
  subq %rcx, %r10
  jb lp_go__out
  xorl %esi, %esi⸩

/-- `lp_go__scan:` (6 instructions). -/
def a13 : Program := ⸨prog|
lp_go__scan:
  cmpq %rcx, %rsi
  je lp_go__zero
  cmpl %edx, 4(%r12,%rsi,4)
  je lp_go__one
  addq $1, %rsi
  jmp lp_go__scan⸩

/-- `lp_go__out:` (1 instruction). -/
def a14 : Program := ⸨prog|
lp_go__out:
  xorl %r10d, %r10d⸩

/-- `lp_go__zero:` (2 instructions). -/
def a15 : Program := ⸨prog|
lp_go__zero:
  xorl %eax, %eax
  retq⸩

/-- `lp_go__compound:` (10 instructions). -/
def a16 : Program := ⸨prog|
lp_go__compound:
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq %rbx, %rcx
  cmpq %rdi, 0(%rcx)
  jne lp_go__miss
  movl 532(%r14), %edx
  cmpl %edx, 8(%rcx)
  je lp_go__one⸩

/-- `lp_go__miss:` (22 instructions). -/
def a17 : Program := ⸨prog|
lp_go__miss:
  subq $1, %r10
  jb lp_go__out
  pushq %rbp
  pushq %r13
  pushq %rcx
  movq %rdi, %rbp
  cmpb $21, %al
  je lp_go__list
  cmpb $4, %al
  je lp_go__second
  cmpb $2, %al
  je lp_go__second
  cmpb $11, %al
  je lp_go__second
  movl 8(%r15,%rbp,4), %edi
  callq lp_go
  testl %eax, %eax
  je lp_go__pop
  cmpb $3, 0(%r15,%rbp,4)
  je lp_go__mark
  cmpb $17, 0(%r15,%rbp,4)
  je lp_go__mark⸩

/-- `lp_go__second:` (11 instructions). -/
def a18 : Program := ⸨prog|
lp_go__second:
  movl 12(%r15,%rbp,4), %edi
  callq lp_go
  testl %eax, %eax
  je lp_go__pop
  cmpb $8, 0(%r15,%rbp,4)
  jne lp_go__mark
  movl 24(%r15,%rbp,4), %edi
  callq lp_go
  testl %eax, %eax
  je lp_go__pop
  jmp lp_go__mark⸩

/-- `lp_go__c3:` (10 instructions). -/
def a19 : Program := ⸨prog|
lp_go__c3:
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq %rbx, %rcx
  cmpq %rdi, 0(%rcx)
  jne lp_go__m3
  movl 532(%r14), %edx
  cmpl %edx, 8(%rcx)
  je lp_go__one⸩

/-- `lp_go__m3:` (12 instructions). -/
def a20 : Program := ⸨prog|
lp_go__m3:
  subq $1, %r10
  jb lp_go__out
  pushq %rbp
  pushq %r13
  pushq %rcx
  movq %rdi, %rbp
  movl 4(%r15,%rbp,4), %edi
  testl $512, 0(%r15,%rdi,4)
  je lp_go__k1
  callq lp_go_set
  testl %eax, %eax
  je lp_go__pop⸩

/-- `lp_go__k1:` (6 instructions). -/
def a21 : Program := ⸨prog|
lp_go__k1:
  movl 8(%r15,%rbp,4), %edi
  testl $512, 0(%r15,%rdi,4)
  je lp_go__mark
  callq lp_go_set
  testl %eax, %eax
  je lp_go__pop⸩

/-- `lp_go__mark:` (6 instructions). -/
def a22 : Program := ⸨prog|
lp_go__mark:
  movq 0(%rsp), %rcx
  movq %rbp, 0(%rcx)
  movl 532(%r14), %edx
  movl %edx, 8(%rcx)
  movl $1, %eax
  movl %eax, 12(%rcx)⸩

/-- `lp_go__pop:` (4 instructions). -/
def a23 : Program := ⸨prog|
lp_go__pop:
  addq $8, %rsp
  popq %r13
  popq %rbp
  retq⸩

/-- `lp_go__list:` (3 instructions). -/
def a24 : Program := ⸨prog|
lp_go__list:
  subq 8(%r15,%rbp,4), %r10
  jb lp_go__late
  xorl %r13d, %r13d⸩

/-- `lp_go__lloop:` (9 instructions). -/
def a25 : Program := ⸨prog|
lp_go__lloop:
  cmpq 8(%r15,%rbp,4), %r13
  je lp_go__mark
  leaq (%r15,%rbp,4), %rcx
  movl 16(%rcx,%r13,4), %edi
  callq lp_go
  testl %eax, %eax
  je lp_go__pop
  addq $1, %r13
  jmp lp_go__lloop⸩

/-- `lp_go__late:` (3 instructions). -/
def a26 : Program := ⸨prog|
lp_go__late:
  xorl %r10d, %r10d
  xorl %eax, %eax
  jmp lp_go__pop⸩

/-- `lp_go_set:` (6 instructions). -/
def a27 : Program := ⸨prog|
lp_go_set:
  cmpq 56(%r14), %rsp
  jb lp_go__out
  movl 0(%r15,%rdi,4), %eax
  cmpb $5, %al
  je lp_go__c3
  jmp lp_go__t1⸩

def codeTop : Program := a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8
def codeGo : Program := a9 ++ a10 ++ a11 ++ a12 ++ a13 ++ a14 ++ a15 ++ a16 ++ a17 ++ a18 ++ a19 ++ a20 ++ a21 ++ a22 ++ a23 ++ a24 ++ a25 ++ a26
def codeSet : Program := a27

end ConLecheX86.Hand.Prove.Lpu2.TopCode
