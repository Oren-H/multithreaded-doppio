import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.AbsCode

set_option maxRecDepth 8192

/-- `abs_range:` (17 instructions). -/
def b0 : Program := ⸨prog|
abs_range:
  movl %edi, %eax
  testq %rdx, %rdx
  je abs_range__ret
  movl $256, %r9d
  movl $2048, %r10d
  cmpq $8, %rsi
  cmovaeq %r10, %r9
  testl %r9d, 0(%r15,%rdi,4)
  je abs_range__ret
  movq %rsi, %r8
  orq %rdx, %r8
  shrq $28, %r8
  jne cl_exhausted
  cmpq $2147483647, %rcx
  jae cl_exhausted
  addl $1, 532(%r14)
  jb abs_range__wrap⸩

/-- `abs_range__run:` (6 instructions). -/
def b1 : Program := ⸨prog|
abs_range__run:
  cmpq $65533, %rcx
  ja abs_range__old
  testb $1, 96(%r14)
  jne abs_range__old
  addl $65536, 3640(%r14)
  jb abs_range__turn⸩

def bNum : Program := ⸨prog|
abs_range__num:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  pushq %rdi
  pushq %rsi
  pushq %rdx
  pushq %rcx
  subq $8, %rsp
  movl 3908(%r14), %eax
  movl %eax, 3912(%r14)
  movl $0, 3908(%r14)
  leaq -8(%rsp), %rax
  movq %rax, 3920(%r14)
  shlq $32, %rdx
  orq %rdx, %rsi
  movq %rsi, %r13
  movq %rcx, %rsi
  cmpl $8, %r13d
  jae abs_range__numh
  callq abs_gn⸩

def bNumn1 : Program := ⸨prog|
abs_range__came:
  cmpq $0, 3920(%r14)
  je abs_range__full
  movl 3912(%r14), %ecx
  movl %ecx, 3908(%r14)
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def bNumh : Program := ⸨prog|
abs_range__numh:
  callq abs_gnh
  jmp abs_range__came⸩

def bNumhn1 : Program := ⸨prog|
abs_range__full:
  movl 3912(%r14), %ecx
  movl %ecx, 3908(%r14)
  subq $1, 96(%r14)
  addq $8, %rsp
  popq %rcx
  popq %rdx
  popq %rsi
  popq %rdi
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  jmp abs_range__old⸩

def bTurn : Program := ⸨prog|
abs_range__turn:
  subq $8, %rsp
  callq bw_clear
  addq $8, %rsp
  jmp abs_range__num⸩

def bOld : Program := ⸨prog|
abs_range__old:
  pushq %r13
  shlq $32, %rdx
  orq %rdx, %rsi
  movq %rsi, %r13
  movq %rcx, %rsi
  cmpl $8, %r13d
  jae abs_range__hi
  callq abs_go
  popq %r13⸩

/-- `abs_range__ret:` (1 instructions). -/
def b2 : Program := ⸨prog|
abs_range__ret:
  retq⸩

/-- `abs_range__hi:` (3 instructions). -/
def bHi : Program := ⸨prog|
abs_range__hi:
  callq abs_goh
  popq %r13
  retq⸩

/-- `abs_range__wrap:` (4 instructions). -/
def b3 : Program := ⸨prog|
abs_range__wrap:
  subq $8, %rsp
  callq walk_wrap
  addq $8, %rsp
  jmp abs_range__run⸩

def b3F : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  retq
  retq⸩

/-- `abs1:` (6 instructions). -/
def b4 : Program := ⸨prog|
abs1:
  movq %rdx, %rcx
  movl $1, %edx
  subq $8, %rsp
  callq abs_range
  addq $8, %rsp
  retq⸩

/-- `abs_go:` (18 instructions). -/
def b5 : Program := ⸨prog|
abs_go:
  movl 0(%r15,%rdi,4), %eax
  cmpb $2, %al
  je abs_go__fvar
  movq %rsi, %rdx
  shlq $32, %rdx
  orq %rdi, %rdx
  movabsq $11400714819323198485, %rcx
  imulq %rdx, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq 928(%r14), %rcx
  cmpq %rdx, 2097152(%rcx)
  jne abs_go__miss
  movl 532(%r14), %r9d
  cmpl %r9d, 2097160(%rcx)
  jne abs_go__miss
  movl 2097164(%rcx), %eax
  retq⸩

/-- `abs_go__miss:` (12 instructions). -/
def b6 : Program := ⸨prog|
abs_go__miss:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rdx
  pushq %rcx
  cmpb $5, %al
  jne abs_go__notapp
  pushq %r12
  movl 4(%r15,%rdi,4), %edi
  testl $256, 0(%r15,%rdi,4)
  je abs_go__app_f
  callq abs_go
  movl %eax, %edi⸩

/-- `abs_go__app_f:` (9 instructions). -/
def b7 : Program := ⸨prog|
abs_go__app_f:
  movl %edi, %r12d
  movl 16(%rsp), %eax
  movl 8(%r15,%rax,4), %edi
  testl $256, 0(%r15,%rdi,4)
  je abs_go__app_a
  movl 20(%rsp), %esi
  callq abs_go
  movl %eax, %edi
  movl 16(%rsp), %eax⸩

/-- `abs_go__app_a:` (4 instructions). -/
def b8 : Program := ⸨prog|
abs_go__app_a:
  cmpl %r12d, 4(%r15,%rax,4)
  jne abs_go__app_mk
  cmpl %edi, 8(%r15,%rax,4)
  je abs_go__out⸩

/-- `abs_go__app_mk:` (3 instructions). -/
def bAppMk : Program := ⸨prog|
abs_go__app_mk:
  movl %edi, %esi
  movl %r12d, %edi
  callq st_mk_app⸩

/-- `abs_go__out:` (1 instructions). -/
def b9 : Program := ⸨prog|
abs_go__out:
  popq %r12⸩

/-- `abs_go__out2:` (7 instructions). -/
def bOut2 : Program := ⸨prog|
abs_go__out2:
  popq %rcx
  popq %rdx
  movq %rdx, 2097152(%rcx)
  movl 532(%r14), %r9d
  movl %r9d, 2097160(%rcx)
  movl %eax, 2097164(%rcx)
  retq⸩

/-- `abs_go__same:` (1 instructions). -/
def bSame : Program := ⸨prog|
abs_go__same:
  movl %ebx, %eax⸩

/-- `abs_go__out5:` (4 instructions). -/
def bOut5 : Program := ⸨prog|
abs_go__out5:
  popq %r12
  popq %rbp
  popq %rbx
  jmp abs_go__out2⸩

/-- `abs_go__notapp:` (11 instructions). -/
def b10 : Program := ⸨prog|
abs_go__notapp:
  cmpb $6, %al
  je abs_go__bin
  cmpb $7, %al
  je abs_go__bin
  cmpb $8, %al
  je abs_go__let
  cmpb $11, %al
  je abs_go__proj
  addq $16, %rsp
  movl %edi, %eax
  retq⸩

/-- `abs_go__fvar:` (12 instructions). -/
def b11 : Program := ⸨prog|
abs_go__fvar:
  movl 8(%r15,%rdi,4), %ecx
  movl %r13d, %edx
  subq %rdx, %rcx
  movq %r13, %rdx
  shrq $32, %rdx
  cmpq %rdx, %rcx
  jae abs_go__keep
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  subq %rcx, %rdx
  leaq -1(%rsi,%rdx), %rdi
  jmp st_mk_bvar⸩

/-- `abs_go__keep:` (2 instructions). -/
def b12 : Program := ⸨prog|
abs_go__keep:
  movl %edi, %eax
  retq⸩

/-- `abs_go__bin:` (11 instructions). -/
def b13 : Program := ⸨prog|
abs_go__bin:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 4(%r15,%rbx,4), %edi
  testl $256, 0(%r15,%rdi,4)
  je abs_go__bin_t
  movq %rbp, %rsi
  callq abs_go
  movl %eax, %edi⸩

/-- `abs_go__bin_t:` (9 instructions). -/
def b14 : Program := ⸨prog|
abs_go__bin_t:
  movl %edi, %r12d
  leaq 1(%rbp), %rsi
  cmpq $2147483647, %rsi
  jae cl_exhausted
  movl 8(%r15,%rbx,4), %edi
  testl $256, 0(%r15,%rdi,4)
  je abs_go__bin_b
  callq abs_go
  movl %eax, %edi⸩

/-- `abs_go__bin_b:` (4 instructions). -/
def b15 : Program := ⸨prog|
abs_go__bin_b:
  cmpl %r12d, 4(%r15,%rbx,4)
  jne abs_go__bin_mk
  cmpl %edi, 8(%r15,%rbx,4)
  je abs_go__same⸩

/-- `abs_go__bin_mk:` (6 instructions). -/
def bBinMk : Program := ⸨prog|
abs_go__bin_mk:
  movl %edi, %esi
  movl %r12d, %edi
  cmpb $6, 0(%r15,%rbx,4)
  jne abs_go__bin_pi
  callq st_mk_lam
  jmp abs_go__out5⸩

/-- `abs_go__bin_pi:` (2 instructions). -/
def b16 : Program := ⸨prog|
abs_go__bin_pi:
  callq st_mk_pi
  jmp abs_go__out5⸩

/-- `abs_go__let:` (11 instructions). -/
def b17 : Program := ⸨prog|
abs_go__let:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 8(%r15,%rbx,4), %edi
  testl $256, 0(%r15,%rdi,4)
  je abs_go__let_t
  movq %rbp, %rsi
  callq abs_go
  movl %eax, %edi⸩

/-- `abs_go__let_t:` (7 instructions). -/
def b18 : Program := ⸨prog|
abs_go__let_t:
  movl %edi, %r12d
  movl 12(%r15,%rbx,4), %edi
  testl $256, 0(%r15,%rdi,4)
  je abs_go__let_v
  movq %rbp, %rsi
  callq abs_go
  movl %eax, %edi⸩

/-- `abs_go__let_v:` (10 instructions). -/
def b19 : Program := ⸨prog|
abs_go__let_v:
  shlq $32, %rdi
  orq %rdi, %r12
  leaq 1(%rbp), %rsi
  cmpq $2147483647, %rsi
  jae cl_exhausted
  movl 24(%r15,%rbx,4), %edi
  testl $256, 0(%r15,%rdi,4)
  je abs_go__let_b
  callq abs_go
  movl %eax, %edi⸩

/-- `abs_go__let_b:` (4 instructions). -/
def b20 : Program := ⸨prog|
abs_go__let_b:
  cmpq %r12, 8(%r15,%rbx,4)
  jne abs_go__let_mk
  cmpl %edi, 24(%r15,%rbx,4)
  je abs_go__same⸩

/-- `abs_go__let_mk:` (6 instructions). -/
def bLetMk : Program := ⸨prog|
abs_go__let_mk:
  movl %edi, %edx
  movl %r12d, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  callq st_mk_let
  jmp abs_go__out5⸩

/-- `abs_go__proj:` (13 instructions). -/
def b21 : Program := ⸨prog|
abs_go__proj:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 12(%r15,%rbx,4), %edi
  callq abs_go
  cmpl %eax, 12(%r15,%rbx,4)
  je abs_go__same
  movl %eax, %edx
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  callq st_mk_proj
  jmp abs_go__out5⸩

/-- `abs_goh:` (20 instructions). -/
def hb5 : Program := ⸨prog|
abs_goh:
  movl 0(%r15,%rdi,4), %eax
  testl $256, %eax
  je abs_goh__keep
  cmpb $2, %al
  je abs_goh__fvar
  movq %rsi, %rdx
  shlq $32, %rdx
  orq %rdi, %rdx
  movabsq $11400714819323198485, %rcx
  imulq %rdx, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq 928(%r14), %rcx
  cmpq %rdx, 2097152(%rcx)
  jne abs_goh__miss
  movl 532(%r14), %r9d
  cmpl %r9d, 2097160(%rcx)
  jne abs_goh__miss
  movl 2097164(%rcx), %eax
  retq⸩

/-- `abs_goh__miss:` (12 instructions). -/
def hb6 : Program := ⸨prog|
abs_goh__miss:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rdx
  pushq %rcx
  cmpb $5, %al
  jne abs_goh__notapp
  pushq %r12
  movl 4(%r15,%rdi,4), %edi
  testl $2048, 0(%r15,%rdi,4)
  je abs_goh__app_f
  callq abs_goh
  movl %eax, %edi⸩

/-- `abs_goh__app_f:` (9 instructions). -/
def hb7 : Program := ⸨prog|
abs_goh__app_f:
  movl %edi, %r12d
  movl 16(%rsp), %eax
  movl 8(%r15,%rax,4), %edi
  testl $2048, 0(%r15,%rdi,4)
  je abs_goh__app_a
  movl 20(%rsp), %esi
  callq abs_goh
  movl %eax, %edi
  movl 16(%rsp), %eax⸩

/-- `abs_goh__app_a:` (4 instructions). -/
def hb8 : Program := ⸨prog|
abs_goh__app_a:
  cmpl %r12d, 4(%r15,%rax,4)
  jne abs_goh__app_mk
  cmpl %edi, 8(%r15,%rax,4)
  je abs_goh__out⸩

/-- `abs_goh__app_mk:` (3 instructions). -/
def hbAppMk : Program := ⸨prog|
abs_goh__app_mk:
  movl %edi, %esi
  movl %r12d, %edi
  callq st_mk_app⸩

/-- `abs_goh__out:` (1 instructions). -/
def hb9 : Program := ⸨prog|
abs_goh__out:
  popq %r12⸩

/-- `abs_goh__out2:` (7 instructions). -/
def hbOut2 : Program := ⸨prog|
abs_goh__out2:
  popq %rcx
  popq %rdx
  movq %rdx, 2097152(%rcx)
  movl 532(%r14), %r9d
  movl %r9d, 2097160(%rcx)
  movl %eax, 2097164(%rcx)
  retq⸩

/-- `abs_goh__same:` (1 instructions). -/
def hbSame : Program := ⸨prog|
abs_goh__same:
  movl %ebx, %eax⸩

/-- `abs_goh__out5:` (4 instructions). -/
def hbOut5 : Program := ⸨prog|
abs_goh__out5:
  popq %r12
  popq %rbp
  popq %rbx
  jmp abs_goh__out2⸩

/-- `abs_goh__notapp:` (11 instructions). -/
def hb10 : Program := ⸨prog|
abs_goh__notapp:
  cmpb $6, %al
  je abs_goh__bin
  cmpb $7, %al
  je abs_goh__bin
  cmpb $8, %al
  je abs_goh__let
  cmpb $11, %al
  je abs_goh__proj
  addq $16, %rsp
  movl %edi, %eax
  retq⸩

/-- `abs_goh__fvar:` (12 instructions). -/
def hb11 : Program := ⸨prog|
abs_goh__fvar:
  movl 8(%r15,%rdi,4), %ecx
  movl %r13d, %edx
  subq %rdx, %rcx
  movq %r13, %rdx
  shrq $32, %rdx
  cmpq %rdx, %rcx
  jae abs_goh__keep
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  subq %rcx, %rdx
  leaq -1(%rsi,%rdx), %rdi
  jmp st_mk_bvar⸩

/-- `abs_goh__keep:` (2 instructions). -/
def hb12 : Program := ⸨prog|
abs_goh__keep:
  movl %edi, %eax
  retq⸩

/-- `abs_goh__bin:` (11 instructions). -/
def hb13 : Program := ⸨prog|
abs_goh__bin:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 4(%r15,%rbx,4), %edi
  testl $2048, 0(%r15,%rdi,4)
  je abs_goh__bin_t
  movq %rbp, %rsi
  callq abs_goh
  movl %eax, %edi⸩

/-- `abs_goh__bin_t:` (9 instructions). -/
def hb14 : Program := ⸨prog|
abs_goh__bin_t:
  movl %edi, %r12d
  leaq 1(%rbp), %rsi
  cmpq $2147483647, %rsi
  jae cl_exhausted
  movl 8(%r15,%rbx,4), %edi
  testl $2048, 0(%r15,%rdi,4)
  je abs_goh__bin_b
  callq abs_goh
  movl %eax, %edi⸩

/-- `abs_goh__bin_b:` (4 instructions). -/
def hb15 : Program := ⸨prog|
abs_goh__bin_b:
  cmpl %r12d, 4(%r15,%rbx,4)
  jne abs_goh__bin_mk
  cmpl %edi, 8(%r15,%rbx,4)
  je abs_goh__same⸩

/-- `abs_goh__bin_mk:` (6 instructions). -/
def hbBinMk : Program := ⸨prog|
abs_goh__bin_mk:
  movl %edi, %esi
  movl %r12d, %edi
  cmpb $6, 0(%r15,%rbx,4)
  jne abs_goh__bin_pi
  callq st_mk_lam
  jmp abs_goh__out5⸩

/-- `abs_goh__bin_pi:` (2 instructions). -/
def hb16 : Program := ⸨prog|
abs_goh__bin_pi:
  callq st_mk_pi
  jmp abs_goh__out5⸩

/-- `abs_goh__let:` (11 instructions). -/
def hb17 : Program := ⸨prog|
abs_goh__let:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 8(%r15,%rbx,4), %edi
  testl $2048, 0(%r15,%rdi,4)
  je abs_goh__let_t
  movq %rbp, %rsi
  callq abs_goh
  movl %eax, %edi⸩

/-- `abs_goh__let_t:` (7 instructions). -/
def hb18 : Program := ⸨prog|
abs_goh__let_t:
  movl %edi, %r12d
  movl 12(%r15,%rbx,4), %edi
  testl $2048, 0(%r15,%rdi,4)
  je abs_goh__let_v
  movq %rbp, %rsi
  callq abs_goh
  movl %eax, %edi⸩

/-- `abs_goh__let_v:` (10 instructions). -/
def hb19 : Program := ⸨prog|
abs_goh__let_v:
  shlq $32, %rdi
  orq %rdi, %r12
  leaq 1(%rbp), %rsi
  cmpq $2147483647, %rsi
  jae cl_exhausted
  movl 24(%r15,%rbx,4), %edi
  testl $2048, 0(%r15,%rdi,4)
  je abs_goh__let_b
  callq abs_goh
  movl %eax, %edi⸩

/-- `abs_goh__let_b:` (4 instructions). -/
def hb20 : Program := ⸨prog|
abs_goh__let_b:
  cmpq %r12, 8(%r15,%rbx,4)
  jne abs_goh__let_mk
  cmpl %edi, 24(%r15,%rbx,4)
  je abs_goh__same⸩

/-- `abs_goh__let_mk:` (6 instructions). -/
def hbLetMk : Program := ⸨prog|
abs_goh__let_mk:
  movl %edi, %edx
  movl %r12d, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  callq st_mk_let
  jmp abs_goh__out5⸩

/-- `abs_goh__proj:` (13 instructions). -/
def hb21 : Program := ⸨prog|
abs_goh__proj:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 12(%r15,%rbx,4), %edi
  callq abs_goh
  cmpl %eax, 12(%r15,%rbx,4)
  je abs_goh__same
  movl %eax, %edx
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  callq st_mk_proj
  jmp abs_goh__out5⸩

def code : Program := b0 ++ b1 ++ bNum ++ bNumn1 ++ bNumh ++ bNumhn1 ++ bTurn ++ bOld ++ b2 ++ bHi ++ b3 ++ b3F ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ bAppMk ++ b9 ++ bOut2 ++ bSame ++ bOut5 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ bBinMk ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ bLetMk ++ b21 ++ hb5 ++ hb6 ++ hb7 ++ hb8 ++ hbAppMk ++ hb9 ++ hbOut2 ++ hbSame ++ hbOut5 ++ hb10 ++ hb11 ++ hb12 ++ hb13 ++ hb14 ++ hb15 ++ hbBinMk ++ hb16 ++ hb17 ++ hb18 ++ hb19 ++ hb20 ++ hbLetMk ++ hb21

end ConLecheX86.F2.Prove.Walk.AbsCode
