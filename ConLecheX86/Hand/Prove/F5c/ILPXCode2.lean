import ConLecheX86Text.Version14
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.Prove.F5c.ILPXCode2

set_option maxRecDepth 8192

/-- `inst_lparams_x:` (6 instructions). -/
def c0 : Program := ⸨prog|
inst_lparams_x:
  cmpq $0, 536(%r14)
  jne inst_lparams_x__base
  movl %ecx, %eax
  testl $512, 0(%r15,%rcx,4)
  je inst_lparams_x__ret
  xorl %r8d, %r8d⸩

/-- `inst_lparams_x__idl:` (11 instructions). -/
def c1 : Program := ⸨prog|
inst_lparams_x__idl:
  cmpq %rdx, %r8
  je inst_lparams_x__ret
  movl (%rsi,%r8,4), %r9d
  movzbl 0(%r15,%r9,4), %r10d
  cmpl $20, %r10d
  jne inst_lparams_x__walk
  movl 8(%r15,%r9,4), %r10d
  cmpl (%rdi,%r8,4), %r10d
  jne inst_lparams_x__walk
  addq $1, %r8
  jmp inst_lparams_x__idl⸩

/-- `inst_lparams_x__walk:` (6 instructions). -/
def c2 : Program := ⸨prog|
inst_lparams_x__walk:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movl %edx, %r8d
  movabsq $11400714819323198485, %r11
  xorl %r9d, %r9d⸩

/-- `inst_lparams_x__nh:` (17 instructions). -/
def c3 : Program := ⸨prog|
inst_lparams_x__nh:
  movl (%rdi,%r9,4), %r10d
  addq %r10, %r8
  imulq %r11, %r8
  addq $1, %r9
  cmpq %rdx, %r9
  jb inst_lparams_x__nh
  shrq $46, %r8
  andq $262140, %r8
  movq 3632(%r14), %rbx
  addq $16777216, %rbx
  movl 8(%rbx,%r8), %eax
  testl %eax, %eax
  je inst_lparams_x__npnew
  cmpl %edx, (%rbx,%rax)
  jne inst_lparams_x__npnew
  leaq 4(%rbx,%rax), %r10
  xorl %r9d, %r9d⸩

/-- `inst_lparams_x__npc:` (8 instructions). -/
def c4 : Program := ⸨prog|
inst_lparams_x__npc:
  movl (%r10,%r9,4), %r11d
  cmpl (%rdi,%r9,4), %r11d
  jne inst_lparams_x__npnew
  addq $1, %r9
  cmpq %rdx, %r9
  jb inst_lparams_x__npc
  movq %r10, %rbx
  jmp inst_lparams_x__npok⸩

/-- `inst_lparams_x__npnew:` (4 instructions). -/
def c5 : Program := ⸨prog|
inst_lparams_x__npnew:
  movq 0(%rbx), %r9
  testq %r9, %r9
  jne inst_lparams_x__npb
  movl $262152, %r9d⸩

/-- `inst_lparams_x__npb:` (5 instructions). -/
def c6 : Program := ⸨prog|
inst_lparams_x__npb:
  leaq 4(%rbx,%r9), %rax
  testl %eax, %eax
  jne inst_lparams_x__npz
  addq $4, %r9
  jmp inst_lparams_x__npb⸩

/-- `inst_lparams_x__npz:` (7 instructions). -/
def c7 : Program := ⸨prog|
inst_lparams_x__npz:
  leaq 4(%r9,%rdx,4), %r10
  cmpq $16777216, %r10
  ja inst_lparams_x__npfull
  movq %r10, 0(%rbx)
  movl %edx, (%rbx,%r9)
  movl %r9d, 8(%rbx,%r8)
  xorl %r9d, %r9d⸩

/-- `inst_lparams_x__npcp:` (6 instructions). -/
def c8 : Program := ⸨prog|
inst_lparams_x__npcp:
  movl (%rdi,%r9,4), %r11d
  movl %r11d, (%rax,%r9,4)
  addq $1, %r9
  cmpq %rdx, %r9
  jb inst_lparams_x__npcp
  movq %rax, %rbx⸩

/-- `inst_lparams_x__npok:` (12 instructions). -/
def c9 : Program := ⸨prog|
inst_lparams_x__npok:
  movq %rsi, %rbp
  movq %rsi, %r12
  subq %r15, %r12
  subq $16, %r12
  shrq $2, %r12
  shlq $32, %r12
  orq %rdx, %r12
  movl %ecx, %edi
  callq inst_lparams_gx
  popq %r12
  popq %rbp
  popq %rbx⸩

/-- `inst_lparams_x__ret:` (1 instructions). -/
def c10 : Program := ⸨prog|
inst_lparams_x__ret:
  retq⸩

/-- `inst_lparams_x__npfull:` (3 instructions). -/
def c11 : Program := ⸨prog|
inst_lparams_x__npfull:
  popq %r12
  popq %rbp
  popq %rbx⸩

/-- `inst_lparams_x__base:` (4 instructions). -/
def c12 : Program := ⸨prog|
inst_lparams_x__base:
  subq $8, %rsp
  callq inst_lparams
  addq $8, %rsp
  retq⸩

/-- `inst_lparams_gx:` (15 instructions). -/
def b0 : Program := ⸨prog|
inst_lparams_gx:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movq %r12, %rdx
  xorq %rdi, %rdx
  movabsq $11400714819323198485, %rcx
  imulq %rdx, %rcx
  shrq $32, %rcx
  andq $16777200, %rcx
  addq 3632(%r14), %rcx
  cmpq %rdx, 0(%rcx)
  jne inst_lparams_gx__miss
  cmpl %ebx, 8(%rcx)
  jne inst_lparams_gx__miss
  movl 12(%rcx), %eax
  retq⸩

/-- `inst_lparams_gx__miss:` (26 instructions). -/
def b1 : Program := ⸨prog|
inst_lparams_gx__miss:
  pushq %rdx
  pushq %rcx
  pushq %r13
  subq $32, %rsp
  movl %edi, %r13d
  movzbl 0(%r15,%r13,4), %eax
  cmpl $5, %eax
  je inst_lparams_gx__app
  cmpl $4, %eax
  je inst_lparams_gx__const
  cmpl $3, %eax
  je inst_lparams_gx__sort
  cmpl $7, %eax
  je inst_lparams_gx__bin
  cmpl $6, %eax
  je inst_lparams_gx__bin
  cmpl $2, %eax
  je inst_lparams_gx__fvar
  cmpl $8, %eax
  je inst_lparams_gx__let
  cmpl $11, %eax
  je inst_lparams_gx__proj
  movl %r13d, %eax
  movq 32(%rsp), %r13
  addq $56, %rsp
  retq⸩

/-- `inst_lparams_gx__out:` (8 instructions). -/
def b2 : Program := ⸨prog|
inst_lparams_gx__out:
  movq 32(%rsp), %r13
  addq $40, %rsp
  popq %rcx
  popq %rdx
  movq %rdx, 0(%rcx)
  movl %ebx, 8(%rcx)
  movl %eax, 12(%rcx)
  retq⸩

/-- `inst_lparams_gx__app:` (5 instructions). -/
def b3 : Program := ⸨prog|
inst_lparams_gx__app:
  movl 4(%r15,%r13,4), %edi
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_gx__app_f
  callq inst_lparams_gx⸩

/-- `inst_lparams_gx__app_f:` (6 instructions). -/
def b4 : Program := ⸨prog|
inst_lparams_gx__app_f:
  movq %rax, 0(%rsp)
  movl 8(%r15,%r13,4), %edi
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_gx__app_a
  callq inst_lparams_gx⸩

/-- `inst_lparams_gx__app_a:` (4 instructions). -/
def b5 : Program := ⸨prog|
inst_lparams_gx__app_a:
  movq 0(%rsp), %rdi
  movl %eax, %esi
  callq st_mk_app
  jmp inst_lparams_gx__out⸩

/-- `inst_lparams_gx__const:` (20 instructions). -/
def b6 : Program := ⸨prog|
inst_lparams_gx__const:
  movl 8(%r15,%r13,4), %eax
  movq %rax, 0(%rsp)
  movl 12(%r15,%r13,4), %eax
  movq %rax, 8(%rsp)
  testl $512, 0(%r15,%rax,4)
  je inst_lparams_gx__const_mk
  movq %r12, %rdx
  xorq %rax, %rdx
  movabsq $11400714819323198485, %rcx
  imulq %rdx, %rcx
  shrq $32, %rcx
  andq $16777200, %rcx
  addq 3632(%r14), %rcx
  cmpq %rdx, 0(%rcx)
  jne inst_lparams_gx__lmiss
  cmpl %ebx, 8(%rcx)
  jne inst_lparams_gx__lmiss
  movl 12(%rcx), %eax
  movq %rax, 8(%rsp)
  jmp inst_lparams_gx__const_mk⸩

/-- `inst_lparams_gx__lmiss:` (12 instructions). -/
def b7 : Program := ⸨prog|
inst_lparams_gx__lmiss:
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

/-- `inst_lparams_gx__const_loop:` (15 instructions). -/
def b8 : Program := ⸨prog|
inst_lparams_gx__const_loop:
  movq 16(%r13), %rcx
  movq 8(%r13), %rax
  cmpq 8(%r15,%rax,4), %rcx
  je inst_lparams_gx__const_list
  leaq (%r15,%rax,4), %rdx
  movl 16(%rdx,%rcx,4), %ecx
  movq %rbx, %rdi
  movq %rbp, %rsi
  movl %r12d, %edx
  callq lvl_subst
  movq 16(%r13), %rcx
  movl %eax, (%rsp,%rcx,4)
  addq $1, %rcx
  movq %rcx, 16(%r13)
  jmp inst_lparams_gx__const_loop⸩

/-- `inst_lparams_gx__const_list:` (15 instructions). -/
def b9 : Program := ⸨prog|
inst_lparams_gx__const_list:
  movq %rsp, %rdi
  movq 8(%r15,%rax,4), %rsi
  callq st_mk_llist
  addq 24(%r13), %rsp
  movq 8(%rsp), %rdx
  xorq %r12, %rdx
  movabsq $11400714819323198485, %rcx
  imulq %rdx, %rcx
  shrq $32, %rcx
  andq $16777200, %rcx
  addq 3632(%r14), %rcx
  movq %rdx, 0(%rcx)
  movl %ebx, 8(%rcx)
  movl %eax, 12(%rcx)
  movq %rax, 8(%rsp)⸩

/-- `inst_lparams_gx__const_mk:` (4 instructions). -/
def b10 : Program := ⸨prog|
inst_lparams_gx__const_mk:
  movq 0(%rsp), %rdi
  movq 8(%rsp), %rsi
  callq st_mk_const
  jmp inst_lparams_gx__out⸩

/-- `inst_lparams_gx__sort:` (8 instructions). -/
def b11 : Program := ⸨prog|
inst_lparams_gx__sort:
  movq %rbx, %rdi
  movq %rbp, %rsi
  movl %r12d, %edx
  movl 8(%r15,%r13,4), %ecx
  callq lvl_subst
  movl %eax, %edi
  callq st_mk_sort
  jmp inst_lparams_gx__out⸩

/-- `inst_lparams_gx__bin:` (5 instructions). -/
def b12 : Program := ⸨prog|
inst_lparams_gx__bin:
  movl 4(%r15,%r13,4), %edi
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_gx__bin_t
  callq inst_lparams_gx⸩

/-- `inst_lparams_gx__bin_t:` (6 instructions). -/
def b13 : Program := ⸨prog|
inst_lparams_gx__bin_t:
  movq %rax, 0(%rsp)
  movl 8(%r15,%r13,4), %edi
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_gx__bin_b
  callq inst_lparams_gx⸩

/-- `inst_lparams_gx__bin_b:` (6 instructions). -/
def b14 : Program := ⸨prog|
inst_lparams_gx__bin_b:
  movq 0(%rsp), %rdi
  movl %eax, %esi
  cmpb $6, 0(%r15,%r13,4)
  je inst_lparams_gx__bin_lam
  callq st_mk_pi
  jmp inst_lparams_gx__out⸩

/-- `inst_lparams_gx__bin_lam:` (2 instructions). -/
def b15 : Program := ⸨prog|
inst_lparams_gx__bin_lam:
  callq st_mk_lam
  jmp inst_lparams_gx__out⸩

/-- `inst_lparams_gx__fvar:` (5 instructions). -/
def b16 : Program := ⸨prog|
inst_lparams_gx__fvar:
  movl 12(%r15,%r13,4), %edi
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_gx__fvar_t
  callq inst_lparams_gx⸩

/-- `inst_lparams_gx__fvar_t:` (4 instructions). -/
def b17 : Program := ⸨prog|
inst_lparams_gx__fvar_t:
  movl 8(%r15,%r13,4), %edi
  movl %eax, %esi
  callq st_mk_fvar
  jmp inst_lparams_gx__out⸩

/-- `inst_lparams_gx__let:` (5 instructions). -/
def b18 : Program := ⸨prog|
inst_lparams_gx__let:
  movl 8(%r15,%r13,4), %edi
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_gx__let_t
  callq inst_lparams_gx⸩

/-- `inst_lparams_gx__let_t:` (6 instructions). -/
def b19 : Program := ⸨prog|
inst_lparams_gx__let_t:
  movq %rax, 0(%rsp)
  movl 12(%r15,%r13,4), %edi
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_gx__let_v
  callq inst_lparams_gx⸩

/-- `inst_lparams_gx__let_v:` (6 instructions). -/
def b20 : Program := ⸨prog|
inst_lparams_gx__let_v:
  movq %rax, 8(%rsp)
  movl 24(%r15,%r13,4), %edi
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_gx__let_b
  callq inst_lparams_gx⸩

/-- `inst_lparams_gx__let_b:` (5 instructions). -/
def b21 : Program := ⸨prog|
inst_lparams_gx__let_b:
  movq 0(%rsp), %rdi
  movq 8(%rsp), %rsi
  movl %eax, %edx
  callq st_mk_let
  jmp inst_lparams_gx__out⸩

/-- `inst_lparams_gx__proj:` (5 instructions). -/
def b22 : Program := ⸨prog|
inst_lparams_gx__proj:
  movl 12(%r15,%r13,4), %edi
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_gx__proj_e
  callq inst_lparams_gx⸩

/-- `inst_lparams_gx__proj_e:` (5 instructions). -/
def b23 : Program := ⸨prog|
inst_lparams_gx__proj_e:
  movl 8(%r15,%r13,4), %edi
  movq 24(%r15,%r13,4), %rsi
  movl %eax, %edx
  callq st_mk_proj
  jmp inst_lparams_gx__out⸩

/-- `inst_lparams_x.s`, block by block (`inst_lparams_x`, then `inst_lparams_gx`). -/
def code : Program := c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23

/-- The blocks are the reader's reading of `inst_lparams_x.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.inst_lparams_x := by rfl

end ConLecheX86.Hand.Prove.F5c.ILPXCode2
