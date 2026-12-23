import ConLecheX86Text.Version14
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F5c.ILPCode

set_option maxRecDepth 8192

/-- `inst_lparams:` (4 instructions). -/
def b0 : Program := ⸨prog|
inst_lparams:
  movl %ecx, %eax
  testl $512, 0(%r15,%rcx,4)
  je inst_lparams__ret
  xorl %r8d, %r8d⸩

/-- `inst_lparams__idl:` (11 instructions). -/
def bIdl : Program := ⸨prog|
inst_lparams__idl:
  cmpq %rdx, %r8
  je inst_lparams__ret
  movl (%rsi,%r8,4), %r9d
  movzbl 0(%r15,%r9,4), %r10d
  cmpl $20, %r10d
  jne inst_lparams__walk
  movl 8(%r15,%r9,4), %r10d
  cmpl (%rdi,%r8,4), %r10d
  jne inst_lparams__walk
  addq $1, %r8
  jmp inst_lparams__idl⸩

/-- `inst_lparams__walk:` (8 instructions). -/
def bWalk : Program := ⸨prog|
inst_lparams__walk:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  addl $1, 532(%r14)
  jb inst_lparams__wrap⸩

/-- `inst_lparams__begun:` (5 instructions). -/
def b1 : Program := ⸨prog|
inst_lparams__begun:
  movl %ecx, %edi
  callq inst_lparams_go
  popq %r12
  popq %rbp
  popq %rbx⸩

/-- `inst_lparams__ret:` (1 instructions). -/
def b2 : Program := ⸨prog|
inst_lparams__ret:
  retq⸩

/-- `inst_lparams__wrap:` (2 instructions). -/
def b3 : Program := ⸨prog|
inst_lparams__wrap:
  callq walk_wrap
  jmp inst_lparams__begun⸩

/-- `inst_lparams_go:` (12 instructions). -/
def b4 : Program := ⸨prog|
inst_lparams_go:
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq 928(%r14), %rcx
  cmpq %rdi, 14680064(%rcx)
  jne inst_lparams_go__miss
  movl 532(%r14), %r9d
  cmpl %r9d, 14680072(%rcx)
  jne inst_lparams_go__miss
  movl 14680076(%rcx), %eax
  retq⸩

/-- `inst_lparams_go__miss:` (9 instructions). -/
def b5 : Program := ⸨prog|
inst_lparams_go__miss:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rdi
  pushq %rcx
  pushq %r13
  movl %edi, %r13d
  movzbl 0(%r15,%r13,4), %eax
  cmpl $5, %eax
  jne inst_lparams_go__notapp⸩

/-- `inst_lparams_go__app:` (4 instructions). -/
def b7 : Program := ⸨prog|
inst_lparams_go__app:
  movl 4(%r15,%r13,4), %edi
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_go__app_fs
  callq inst_lparams_go⸩

/-- `inst_lparams_go__app_f:` (6 instructions). -/
def b8 : Program := ⸨prog|
inst_lparams_go__app_f:
  movl 8(%r15,%r13,4), %edi
  movl %eax, %r13d
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_go__app_a
  callq inst_lparams_go⸩

/-- `inst_lparams_go__app_a:` (10 instructions). -/
def b9 : Program := ⸨prog|
inst_lparams_go__app_a:
  movl %eax, %ecx
  cmpl %r13d, %ecx
  cmovbl %r13d, %ecx
  shlq $32, %rax
  leaq (%rax,%r13), %r9
  leaq 3(%rcx), %rcx
  cmpq 72(%r14), %rcx
  je inst_lparams_go__nnew
  cmpq %r9, 4(%r15,%rcx,4)
  je inst_lparams_go__nbeh⸩

/-- `inst_lparams_go__ntab:` (8 instructions). -/
def bTab : Program := ⸨prog|
inst_lparams_go__ntab:
  movabsq $11400714819323198485, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8
  movl (%r8,%rdx,4), %eax
  cmpq %r9, 4(%r15,%rax,4)
  je inst_lparams_go__out
  callq st_mk_app_swk⸩

/-- `inst_lparams_go__out:` (8 instructions). -/
def b6 : Program := ⸨prog|
inst_lparams_go__out:
  popq %r13
  popq %rcx
  popq %rdx
  movq %rdx, 14680064(%rcx)
  movl 532(%r14), %r9d
  movl %r9d, 14680072(%rcx)
  movl %eax, 14680076(%rcx)
  retq⸩

/-- `inst_lparams_go__nbeh:` (8 instructions). -/
def bBeh : Program := ⸨prog|
inst_lparams_go__nbeh:
  movzbl -12(%r15,%rcx,4), %eax
  subl $5, %eax
  cmpl $2, %eax
  ja inst_lparams_go__ntab
  cmpb $5, 0(%r15,%rcx,4)
  jne inst_lparams_go__ntab
  movl %ecx, %eax
  jmp inst_lparams_go__out⸩

/-- `inst_lparams_go__nnew:` (2 instructions). -/
def bNew : Program := ⸨prog|
inst_lparams_go__nnew:
  callq st_mk_app_new
  jmp inst_lparams_go__out⸩

/-- `inst_lparams_go__app_fs:` (2 instructions). -/
def bAppFs : Program := ⸨prog|
inst_lparams_go__app_fs:
  movl %edi, %eax
  jmp inst_lparams_go__app_f⸩

/-- `inst_lparams_go__notapp:` (19 instructions). -/
def bNotApp : Program := ⸨prog|
inst_lparams_go__notapp:
  subq $32, %rsp
  cmpl $4, %eax
  je inst_lparams_go__const
  cmpl $3, %eax
  je inst_lparams_go__sort
  cmpl $7, %eax
  je inst_lparams_go__bin
  cmpl $6, %eax
  je inst_lparams_go__bin
  cmpl $2, %eax
  je inst_lparams_go__fvar
  cmpl $8, %eax
  je inst_lparams_go__let
  cmpl $11, %eax
  je inst_lparams_go__proj
  movl %r13d, %eax
  movq 32(%rsp), %r13
  addq $56, %rsp
  retq⸩

/-- `inst_lparams_go__const:` (18 instructions). -/
def b10 : Program := ⸨prog|
inst_lparams_go__const:
  movl 8(%r15,%r13,4), %eax
  movq %rax, 0(%rsp)
  movl 12(%r15,%r13,4), %eax
  movq %rax, 8(%rsp)
  testl $512, 0(%r15,%rax,4)
  je inst_lparams_go__const_mk
  movq 8(%r15,%rax,4), %rcx
  leaq 15(,%rcx,4), %rcx
  andq $-16, %rcx
  movq %rcx, 24(%rsp)
  movq $0, 16(%rsp)
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb cl_exhausted
  cmpq %r8, %rcx
  ja cl_exhausted
  movq %rsp, %r13
  subq %rcx, %rsp⸩

/-- `inst_lparams_go__const_loop:` (15 instructions). -/
def b11 : Program := ⸨prog|
inst_lparams_go__const_loop:
  movq 16(%r13), %rcx
  movq 8(%r13), %rax
  cmpq 8(%r15,%rax,4), %rcx
  je inst_lparams_go__const_list
  leaq (%r15,%rax,4), %rdx
  movl 16(%rdx,%rcx,4), %ecx
  movq %rbx, %rdi
  movq %rbp, %rsi
  movq %r12, %rdx
  callq lvl_subst
  movq 16(%r13), %rcx
  movl %eax, (%rsp,%rcx,4)
  addq $1, %rcx
  movq %rcx, 16(%r13)
  jmp inst_lparams_go__const_loop⸩

/-- `inst_lparams_go__const_list:` (5 instructions). -/
def b12 : Program := ⸨prog|
inst_lparams_go__const_list:
  movq %rsp, %rdi
  movq 8(%r15,%rax,4), %rsi
  callq st_mk_llist
  addq 24(%r13), %rsp
  movq %rax, 8(%rsp)⸩

/-- `inst_lparams_go__const_mk:` (5 instructions). -/
def b13 : Program := ⸨prog|
inst_lparams_go__const_mk:
  movq 0(%rsp), %rdi
  movq 8(%rsp), %rsi
  callq st_mk_const
  addq $32, %rsp
  jmp inst_lparams_go__out⸩

/-- `inst_lparams_go__sort:` (9 instructions). -/
def b14 : Program := ⸨prog|
inst_lparams_go__sort:
  movq %rbx, %rdi
  movq %rbp, %rsi
  movq %r12, %rdx
  movl 8(%r15,%r13,4), %ecx
  callq lvl_subst
  movl %eax, %edi
  callq st_mk_sort
  addq $32, %rsp
  jmp inst_lparams_go__out⸩

/-- `inst_lparams_go__bin:` (5 instructions). -/
def b15 : Program := ⸨prog|
inst_lparams_go__bin:
  movl 4(%r15,%r13,4), %edi
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_go__bin_t
  callq inst_lparams_go⸩

/-- `inst_lparams_go__bin_t:` (6 instructions). -/
def b16 : Program := ⸨prog|
inst_lparams_go__bin_t:
  movq %rax, 0(%rsp)
  movl 8(%r15,%r13,4), %edi
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_go__bin_b
  callq inst_lparams_go⸩

/-- `inst_lparams_go__bin_b:` (7 instructions). -/
def b17 : Program := ⸨prog|
inst_lparams_go__bin_b:
  movq 0(%rsp), %rdi
  movl %eax, %esi
  cmpb $6, 0(%r15,%r13,4)
  je inst_lparams_go__bin_lam
  callq st_mk_pi
  addq $32, %rsp
  jmp inst_lparams_go__out⸩

/-- `inst_lparams_go__bin_lam:` (3 instructions). -/
def b18 : Program := ⸨prog|
inst_lparams_go__bin_lam:
  callq st_mk_lam
  addq $32, %rsp
  jmp inst_lparams_go__out⸩

/-- `inst_lparams_go__fvar:` (5 instructions). -/
def b19 : Program := ⸨prog|
inst_lparams_go__fvar:
  movl 12(%r15,%r13,4), %edi
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_go__fvar_t
  callq inst_lparams_go⸩

/-- `inst_lparams_go__fvar_t:` (5 instructions). -/
def b20 : Program := ⸨prog|
inst_lparams_go__fvar_t:
  movl 8(%r15,%r13,4), %edi
  movl %eax, %esi
  callq st_mk_fvar
  addq $32, %rsp
  jmp inst_lparams_go__out⸩

/-- `inst_lparams_go__let:` (5 instructions). -/
def b21 : Program := ⸨prog|
inst_lparams_go__let:
  movl 8(%r15,%r13,4), %edi
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_go__let_t
  callq inst_lparams_go⸩

/-- `inst_lparams_go__let_t:` (6 instructions). -/
def b22 : Program := ⸨prog|
inst_lparams_go__let_t:
  movq %rax, 0(%rsp)
  movl 12(%r15,%r13,4), %edi
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_go__let_v
  callq inst_lparams_go⸩

/-- `inst_lparams_go__let_v:` (6 instructions). -/
def b23 : Program := ⸨prog|
inst_lparams_go__let_v:
  movq %rax, 8(%rsp)
  movl 24(%r15,%r13,4), %edi
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_go__let_b
  callq inst_lparams_go⸩

/-- `inst_lparams_go__let_b:` (6 instructions). -/
def b24 : Program := ⸨prog|
inst_lparams_go__let_b:
  movq 0(%rsp), %rdi
  movq 8(%rsp), %rsi
  movl %eax, %edx
  callq st_mk_let
  addq $32, %rsp
  jmp inst_lparams_go__out⸩

/-- `inst_lparams_go__proj:` (5 instructions). -/
def b25 : Program := ⸨prog|
inst_lparams_go__proj:
  movl 12(%r15,%r13,4), %edi
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_go__proj_e
  callq inst_lparams_go⸩

/-- `inst_lparams_go__proj_e:` (6 instructions). -/
def b26 : Program := ⸨prog|
inst_lparams_go__proj_e:
  movl 8(%r15,%r13,4), %edi
  movq 24(%r15,%r13,4), %rsi
  movl %eax, %edx
  callq st_mk_proj
  addq $32, %rsp
  jmp inst_lparams_go__out⸩

/-- `inst_lparams.s`, block by block. -/
def code : Program := b0 ++ bIdl ++ bWalk ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b7 ++ b8 ++ b9 ++ bTab ++ b6 ++ bBeh ++ bNew ++ bAppFs ++ bNotApp ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26

end ConLecheX86.F2.Prove.F5c.ILPCode
