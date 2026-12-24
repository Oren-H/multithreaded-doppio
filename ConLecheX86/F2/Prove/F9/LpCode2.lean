import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.Hand.Prove.Lpu2.TopCode

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F9.LpCode

set_option maxRecDepth 8192

/-- `lp_go:` (7 instructions). -/
def g0 : Program := ⸨prog|
lp_go:
  cmpq 56(%r14), %rsp
  jb lp_go__out
  movl 0(%r15,%rdi,4), %eax
  testl $512, %eax
  je lp_go__one
  cmpb $5, %al
  je lp_go__c3⸩

/-- `lp_go__t1:` (33 instructions). -/
def g1 : Program := ⸨prog|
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
def g2 : Program := ⸨prog|
lp_go__one:
  movl $1, %eax
  retq⸩

/-- `lp_go__param:` (5 instructions). -/
def g3 : Program := ⸨prog|
lp_go__param:
  movl 8(%r15,%rdi,4), %edx
  movl (%r12), %ecx
  subq %rcx, %r10
  jb lp_go__out
  xorl %esi, %esi⸩

/-- `lp_go__scan:` (6 instructions). -/
def g4 : Program := ⸨prog|
lp_go__scan:
  cmpq %rcx, %rsi
  je lp_go__zero
  cmpl %edx, 4(%r12,%rsi,4)
  je lp_go__one
  addq $1, %rsi
  jmp lp_go__scan⸩

/-- `lp_go__out:` (1 instructions). -/
def g5a : Program := ⸨prog|
lp_go__out:
  xorl %r10d, %r10d⸩

/-- `lp_go__zero:` (2 instructions). -/
def g5 : Program := ⸨prog|
lp_go__zero:
  xorl %eax, %eax
  retq⸩

/-- `lp_go__compound:` (10 instructions). -/
def g6 : Program := ⸨prog|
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
def g7 : Program := ⸨prog|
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
def g8 : Program := ⸨prog|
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
def g9 : Program := ⸨prog|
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
def g10 : Program := ⸨prog|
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
def g11 : Program := ⸨prog|
lp_go__k1:
  movl 8(%r15,%rbp,4), %edi
  testl $512, 0(%r15,%rdi,4)
  je lp_go__mark
  callq lp_go_set
  testl %eax, %eax
  je lp_go__pop⸩

/-- `lp_go__mark:` (6 instructions). -/
def g12 : Program := ⸨prog|
lp_go__mark:
  movq 0(%rsp), %rcx
  movq %rbp, 0(%rcx)
  movl 532(%r14), %edx
  movl %edx, 8(%rcx)
  movl $1, %eax
  movl %eax, 12(%rcx)⸩

/-- `lp_go__pop:` (4 instructions). -/
def g13 : Program := ⸨prog|
lp_go__pop:
  addq $8, %rsp
  popq %r13
  popq %rbp
  retq⸩

/-- `lp_go__list:` (3 instructions). -/
def g14 : Program := ⸨prog|
lp_go__list:
  subq 8(%r15,%rbp,4), %r10
  jb lp_go__late
  xorl %r13d, %r13d⸩

/-- `lp_go__lloop:` (9 instructions). -/
def g15 : Program := ⸨prog|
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
def g16 : Program := ⸨prog|
lp_go__late:
  xorl %r10d, %r10d
  xorl %eax, %eax
  jmp lp_go__pop⸩

/-- `lp_go_set:` (6 instructions). -/
def s0 : Program := ⸨prog|
lp_go_set:
  cmpq 56(%r14), %rsp
  jb lp_go__out
  movl 0(%r15,%rdi,4), %eax
  cmpb $5, %al
  je lp_go__c3
  jmp lp_go__t1⸩

/-- `lp_go`'s blocks. -/
def codeGo : Program := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5a ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16
/-- `lp_go_set`'s block. -/
def codeSet : Program := s0
/-- Both routines' blocks: `lp_go_set` jumps into `lp_go`'s. -/
def codeWalk : Program := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5a ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ s0

theorem codeWalk_eq : codeGo ++ codeSet = codeWalk := rfl

end ConLecheX86.F2.Prove.F9.LpCode
