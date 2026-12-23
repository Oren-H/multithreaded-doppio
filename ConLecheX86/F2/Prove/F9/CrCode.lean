import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F9.CrCode
open_if_ns ConLecheX86.Prove.F9.CrCode ConLecheX86.Prove.F9 ConLecheX86.Prove

set_option maxRecDepth 8192

/-- `consts_resolve:` (8 instructions). -/
def b0 : Program := ⸨prog|
consts_resolve:
  pushq %rbx
  pushq %r12
  subq $8, %rsp
  xorl %r12d, %r12d
  cmpq $0, 536(%r14)
  sete %r12b
  addl $1, 532(%r14)
  jb consts_resolve__wrap⸩

/-- `consts_resolve__go:` (8 instructions). -/
def b1 : Program := ⸨prog|
consts_resolve__go:
  movq 928(%r14), %rbx
  addq $5242880, %rbx
  movl %edi, %edi
  callq cr_go
  addq $8, %rsp
  popq %r12
  popq %rbx
  retq⸩

/-- `consts_resolve__wrap:` (2 instructions). -/
def b2 : Program := ⸨prog|
consts_resolve__wrap:
  callq walk_wrap
  jmp consts_resolve__go⸩

/-- `cr_go:` (7 instructions). -/
def b3 : Program := ⸨prog|
cr_go:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  testq %r12, %r12
  je cr_go__nobase
  testl $1024, %eax
  je cr_go__one⸩

/-- `cr_go__nobase:` (2 instructions). -/
def b4 : Program := ⸨prog|
cr_go__nobase:
  cmpb $5, %al
  je cr_go__c3⸩

/-- `cr_go__t1:` (21 instructions). -/
def b4t : Program := ⸨prog|
cr_go__t1:
  cmpb $4, %al
  je cr_go__const
  cmpb $6, %al
  je cr_go__c3
  cmpb $7, %al
  je cr_go__c3
  cmpb $1, %al
  je cr_go__one
  cmpb $3, %al
  je cr_go__one
  cmpb $2, %al
  je cr_go__compound
  cmpb $8, %al
  je cr_go__compound
  cmpb $11, %al
  je cr_go__compound
  cmpb $9, %al
  je cr_go__natlit
  cmpb $10, %al
  je cr_go__strlit
  jmp cl_exhausted⸩

/-- `cr_go__one:` (2 instructions). -/
def b5 : Program := ⸨prog|
cr_go__one:
  movl $1, %eax
  retq⸩

/-- `cr_go__const:` (2 instructions). -/
def b6 : Program := ⸨prog|
cr_go__const:
  movl 8(%r15,%rdi,4), %edi
  jmp cr_find⸩

/-- `cr_go__natlit:` (3 instructions). -/
def b7 : Program := ⸨prog|
cr_go__natlit:
  movl $8204, %edi
  movl $3, %esi
  jmp cr_names⸩

/-- `cr_go__strlit:` (1 instruction): a literal over bytes, of either kind. -/
def b8 : Program := ⸨prog|
cr_go__strlit:
  jmp lit_stored⸩

/-- `cr_go__compound:` (10 instructions). -/
def b9 : Program := ⸨prog|
cr_go__compound:
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq %rbx, %rcx
  cmpq %rdi, 0(%rcx)
  jne cr_go__miss
  movl 532(%r14), %edx
  cmpl %edx, 8(%rcx)
  je cr_go__one⸩

/-- `cr_go__miss:` (10 instructions). -/
def b10 : Program := ⸨prog|
cr_go__miss:
  pushq %rbp
  movq %rdi, %rbp
  cmpb $2, %al
  je cr_go__second
  cmpb $11, %al
  je cr_go__proj
  movl 8(%r15,%rbp,4), %edi
  callq cr_go
  testl %eax, %eax
  je cr_go__pop⸩

/-- `cr_go__second:` (11 instructions). -/
def b11 : Program := ⸨prog|
cr_go__second:
  movl 12(%r15,%rbp,4), %edi
  callq cr_go
  testl %eax, %eax
  je cr_go__pop
  cmpb $8, 0(%r15,%rbp,4)
  jne cr_go__mark
  movl 24(%r15,%rbp,4), %edi
  callq cr_go
  testl %eax, %eax
  je cr_go__pop
  jmp cr_go__mark⸩

/-- `cr_go__c3:` (10 instructions). -/
def b12 : Program := ⸨prog|
cr_go__c3:
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq %rbx, %rcx
  cmpq %rdi, 0(%rcx)
  jne cr_go__m3
  movl 532(%r14), %edx
  cmpl %edx, 8(%rcx)
  je cr_go__one⸩

/-- `cr_go__m3:` (10 instructions). -/
def b13 : Program := ⸨prog|
cr_go__m3:
  pushq %rbp
  movq %rdi, %rbp
  testq %r12, %r12
  je cr_go__m3p
  movl 4(%r15,%rbp,4), %edi
  testl $1024, 0(%r15,%rdi,4)
  je cr_go__k1
  callq cr_go_set
  testl %eax, %eax
  je cr_go__pop⸩

/-- `cr_go__k1:` (7 instructions). -/
def b13k : Program := ⸨prog|
cr_go__k1:
  movl 8(%r15,%rbp,4), %edi
  testl $1024, 0(%r15,%rdi,4)
  je cr_go__mark
  callq cr_go_set
  testl %eax, %eax
  je cr_go__pop
  jmp cr_go__mark⸩

/-- `cr_go__m3p:` (8 instructions). -/
def b13p : Program := ⸨prog|
cr_go__m3p:
  movl 4(%r15,%rbp,4), %edi
  callq cr_go_set
  testl %eax, %eax
  je cr_go__pop
  movl 8(%r15,%rbp,4), %edi
  callq cr_go_set
  testl %eax, %eax
  je cr_go__pop⸩

/-- `cr_go__mark:` (12 instructions). -/
def b14 : Program := ⸨prog|
cr_go__mark:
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

/-- `cr_go__pop:` (2 instructions). -/
def b15 : Program := ⸨prog|
cr_go__pop:
  popq %rbp
  retq⸩

/-- `cr_go__proj:` (5 instructions). -/
def b16 : Program := ⸨prog|
cr_go__proj:
  movl 8(%r15,%rbp,4), %edi
  callq cr_find
  testl %eax, %eax
  je cr_go__pop
  jmp cr_go__second⸩

/-- `cr_go_set:` (6 instructions). -/
def bset : Program := ⸨prog|
cr_go_set:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  cmpb $5, %al
  je cr_go__c3
  jmp cr_go__t1⸩

/-- `cr_find:` (11 instructions). -/
def b17 : Program := ⸨prog|
cr_find:
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  jne cr_find__one
  testq %r12, %r12
  jne cr_find__ret
  subq $8, %rsp
  callq env_find
  addq $8, %rsp
  testq %rax, %rax
  setne %al
  movzbl %al, %eax⸩

/-- `cr_find__ret:` (1 instructions). -/
def b18 : Program := ⸨prog|
cr_find__ret:
  retq⸩

/-- `cr_find__one:` (2 instructions). -/
def b19 : Program := ⸨prog|
cr_find__one:
  movl $1, %eax
  retq⸩

/-- `cr_names:` (5 instructions). -/
def b20 : Program := ⸨prog|
cr_names:
  pushq %rbp
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbp
  movq %rsi, %r13⸩

/-- `cr_names__loop:` (7 instructions). -/
def b21 : Program := ⸨prog|
cr_names__loop:
  movl (%r14,%rbp), %edi
  callq cr_find
  testl %eax, %eax
  je cr_names__done
  addq $4, %rbp
  subq $1, %r13
  jne cr_names__loop⸩

/-- `cr_names__done:` (4 instructions). -/
def b22 : Program := ⸨prog|
cr_names__done:
  addq $8, %rsp
  popq %r13
  popq %rbp
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b4t ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b13k ++ b13p ++ b14 ++ b15 ++ b16 ++ bset ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22

end ConLecheX86.F2.Prove.F9.CrCode
