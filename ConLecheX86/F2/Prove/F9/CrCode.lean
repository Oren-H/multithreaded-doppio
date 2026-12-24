import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F9.CrCode
open_if_ns ConLecheX86.Prove.F9.CrCode ConLecheX86.Prove.F9 ConLecheX86.Prove

set_option maxRecDepth 8192

def t0 : Program := ⸨prog|
consts_resolve:
  testb $1, 96(%r14)
  jne consts_resolve_b⸩

def b0 : Program := ⸨prog|
consts_resolve__door:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  pushq %rdi
  xorl %r12d, %r12d
  cmpq $0, 536(%r14)
  sete %r12b
  movl %edi, %edi
  addl $65536, 3640(%r14)
  jb consts_resolve__wrap⸩

def b1 : Program := ⸨prog|
consts_resolve__go:
  movl 3908(%r14), %eax
  movl %eax, 3912(%r14)
  movl $0, 3908(%r14)
  leaq -8(%rsp), %rax
  movq %rax, 3920(%r14)
  callq cr_go
  cmpq $0, 3920(%r14)
  je consts_resolve__full
  movl 3912(%r14), %ecx
  movl %ecx, 3908(%r14)
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def b1n1 : Program := ⸨prog|
consts_resolve__full:
  movl 3912(%r14), %ecx
  movl %ecx, 3908(%r14)
  subq $1, 96(%r14)
  popq %rdi
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  jmp consts_resolve_b⸩

/-- `consts_resolve__wrap:` (2 instructions). -/
def b2 : Program := ⸨prog|
consts_resolve__wrap:
  callq wk_clear
  jmp consts_resolve__go⸩

def b2F : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  retq⸩

/-- `cr_go:` (7 instructions). -/
def b3 : Program := ⸨prog|
cr_go:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  testl $1024, %eax
  je cr_go__one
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

/-- `cr_go__compound:` (9 instructions). -/
def b9 : Program := ⸨prog|
cr_go__compound:
  movl 3640(%r14), %edx
  shlq $32, %rdx
  addq %rdi, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $29, %rcx
  andl $262142, %ecx
  cmpq %rdx, 278921216(%r14,%rcx,8)
  je cr_go__one
  ja cr_go__over⸩

/-- `cr_go__miss:` (11 instructions). -/
def b10 : Program := ⸨prog|
cr_go__miss:
  pushq %rbp
  shlq $31, %rcx
  leaq (%rcx,%rdi), %rbp
  cmpb $2, %al
  je cr_go__second
  cmpb $11, %al
  je cr_go__proj
  movl 8(%r15,%rdi,4), %edi
  callq cr_go
  testl %eax, %eax
  je cr_go__pop⸩

/-- `cr_go__second:` (13 instructions). -/
def b11 : Program := ⸨prog|
cr_go__second:
  movl %ebp, %edi
  movl 12(%r15,%rdi,4), %edi
  callq cr_go
  testl %eax, %eax
  je cr_go__pop
  movl %ebp, %edi
  cmpb $8, 0(%r15,%rdi,4)
  jne cr_go__mark
  movl 24(%r15,%rdi,4), %edi
  callq cr_go
  testl %eax, %eax
  je cr_go__pop
  jmp cr_go__mark⸩

/-- `cr_go__c3:` (9 instructions). -/
def b12 : Program := ⸨prog|
cr_go__c3:
  movl 3640(%r14), %edx
  shlq $32, %rdx
  addq %rdi, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $29, %rcx
  andl $262142, %ecx
  cmpq %rdx, 278921216(%r14,%rcx,8)
  je cr_go__one
  ja cr_go__over3⸩

/-- `cr_go__m3:` (9 instructions). -/
def b13 : Program := ⸨prog|
cr_go__m3:
  pushq %rbp
  shlq $31, %rcx
  leaq (%rcx,%rdi), %rbp
  movl 4(%r15,%rdi,4), %edi
  testl $1024, 0(%r15,%rdi,4)
  je cr_go__k1
  callq cr_go_set
  testl %eax, %eax
  je cr_go__pop⸩

/-- `cr_go__k1:` (7 instructions). -/
def b13k : Program := ⸨prog|
cr_go__k1:
  movl %ebp, %edi
  movl 8(%r15,%rdi,4), %edi
  testl $1024, 0(%r15,%rdi,4)
  je cr_go__mark
  callq cr_go_set
  testl %eax, %eax
  je cr_go__pop⸩

/-- `cr_go__mark:` (10 instructions). -/
def b14 : Program := ⸨prog|
cr_go__mark:
  movl %ebp, %edx
  movq %rbp, %rcx
  sarq $31, %rcx
  andq $-2, %rcx
  movl 3640(%r14), %eax
  shlq $32, %rax
  addq %rax, %rdx
  movl $1, %eax
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)⸩

/-- `cr_go__pop:` (2 instructions). -/
def b15 : Program := ⸨prog|
cr_go__pop:
  popq %rbp
  retq⸩

def bov : Program := ⸨prog|
cr_go__over:
  callq wk_look
  testl %eax, %eax
  jne cr_go__one
  cmpl $-1, 3908(%r14)
  jae wk_own_full
  movl 0(%r15,%rdi,4), %eax
  jmp cr_go__miss⸩

def bov3 : Program := ⸨prog|
cr_go__over3:
  callq wk_look
  testl %eax, %eax
  jne cr_go__one
  cmpl $-1, 3908(%r14)
  jae wk_own_full
  jmp cr_go__m3⸩

/-- `cr_go__proj:` (6 instructions). -/
def b16 : Program := ⸨prog|
cr_go__proj:
  movl %ebp, %edi
  movl 8(%r15,%rdi,4), %edi
  callq cr_find
  testl %eax, %eax
  je cr_go__pop
  jmp cr_go__second⸩

def bpad : Program := ⸨prog|
  movq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax⸩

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

def code : Program := t0 ++ b0 ++ b1 ++ b1n1 ++ b2 ++ b2F ++ b3 ++ b4t ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b13k ++ b14 ++ b15 ++ bov ++ bov3 ++ b16 ++ bpad ++ bset ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22

end ConLecheX86.F2.Prove.F9.CrCode
