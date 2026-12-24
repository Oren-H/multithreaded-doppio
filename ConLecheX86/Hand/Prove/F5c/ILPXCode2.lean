import Kraken.X64.Parser
import X86WP.Core
import AsmRead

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

/-- `inst_lparams_x__walk:` (10 instructions). -/
def c2 : Program := ⸨prog|
inst_lparams_x__walk:
  pushq %rbx
  pushq %rbp
  pushq %r12
  leal (%r11,%r11), %eax
  andl $65520, %eax
  movq 335478792(%r14,%rax), %rbx
  cmpq %r11, 335478784(%r14,%rax)
  jne inst_lparams_x__npold
  cmpl %edx, -4(%rbx)
  je inst_lparams_x__npok⸩

/-- `inst_lparams_x__npold:` (4 instructions). -/
def c2b : Program := ⸨prog|
inst_lparams_x__npold:
  movq %r11, %rbp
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
  jmp inst_lparams_x__npnote⸩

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
  cmpq $16711680, %r10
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

/-- `inst_lparams_x__npnote:` (4 instructions). -/
def c8b : Program := ⸨prog|
inst_lparams_x__npnote:
  leal (%rbp,%rbp), %eax
  andl $65520, %eax
  movq %rbp, 335478784(%r14,%rax)
  movq %rbx, 335478792(%r14,%rax)⸩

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
  callq inst_lparams_ask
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

/-- `inst_lparams_ask:` (11 instructions). -/
def a0 : Program := ⸨prog|
inst_lparams_ask:
  movq %r12, %rdx
  xorq %rdi, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $20, %rcx
  andl $16777200, %ecx
  cmpq %rdx, 301989888(%r14,%rcx)
  jne inst_lparams_gx
  cmpl %ebx, 301989896(%r14,%rcx)
  jne inst_lparams_gx
  movl 301989900(%r14,%rcx), %eax
  retq⸩

/-- `inst_lparams_gx:` (13 instructions). -/
def b0 : Program := ⸨prog|
inst_lparams_gx:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rdx
  pushq %rcx
  pushq %r13
  movl %edi, %r13d
  cmpb $5, 0(%r15,%r13,4)
  jne inst_lparams_gx__notapp
  movl 4(%r15,%r13,4), %edi
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_gx__app_f
  callq inst_lparams_ask⸩

/-- `inst_lparams_gx__app_f:` (6 instructions). -/
def b4 : Program := ⸨prog|
inst_lparams_gx__app_f:
  movl 8(%r15,%r13,4), %edi
  movl %eax, %r13d
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_gx__app_a
  callq inst_lparams_ask⸩

/-- `inst_lparams_gx__app_a:` (10 instructions). -/
def b5 : Program := ⸨prog|
inst_lparams_gx__app_a:
  movl %eax, %ecx
  cmpl %r13d, %ecx
  cmovbl %r13d, %ecx
  shlq $32, %rax
  leaq (%rax,%r13), %r9
  leaq 3(%rcx), %rcx
  cmpq 72(%r14), %rcx
  je inst_lparams_gx__nnew
  cmpq %r9, 4(%r15,%rcx,4)
  je inst_lparams_gx__nbeh⸩

/-- `inst_lparams_gx__ntab:` (8 instructions). -/
def d0 : Program := ⸨prog|
inst_lparams_gx__ntab:
  movabsq $21474836484, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8
  movl (%r8,%rdx,4), %eax
  cmpq %r9, 4(%r15,%rax,4)
  je inst_lparams_gx__aout
  callq st_mk_app_swk⸩

/-- `inst_lparams_gx__aout:` (7 instructions). -/
def d1 : Program := ⸨prog|
inst_lparams_gx__aout:
  popq %r13
  popq %rcx
  popq %rdx
  movq %rdx, 301989888(%r14,%rcx)
  movl %ebx, 301989896(%r14,%rcx)
  movl %eax, 301989900(%r14,%rcx)
  retq⸩

/-- `inst_lparams_gx__nbeh:` (2 instructions). -/
def d2 : Program := ⸨prog|
inst_lparams_gx__nbeh:
  cmpb $5, -12(%r15,%rcx,4)
  jne inst_lparams_gx__nbeho⸩

/-- `inst_lparams_gx__nbehk:` (10 instructions). -/
def d3 : Program := ⸨prog|
inst_lparams_gx__nbehk:
  cmpb $5, 0(%r15,%rcx,4)
  jne inst_lparams_gx__ntab
  movl %ecx, %eax
  popq %r13
  popq %rcx
  popq %rdx
  movq %rdx, 301989888(%r14,%rcx)
  movl %ebx, 301989896(%r14,%rcx)
  movl %eax, 301989900(%r14,%rcx)
  retq⸩

/-- `inst_lparams_gx__nbeho:` (5 instructions). -/
def d4 : Program := ⸨prog|
inst_lparams_gx__nbeho:
  movzbl -12(%r15,%rcx,4), %eax
  subl $6, %eax
  cmpl $1, %eax
  ja inst_lparams_gx__ntab
  jmp inst_lparams_gx__nbehk⸩

/-- `inst_lparams_gx__nnew:` (29 instructions). -/
def d5 : Program := ⸨prog|
inst_lparams_gx__nnew:
  movl 0(%r15,%r13,4), %esi
  shrq $32, %rax
  movl 0(%r15,%rax,4), %r10d
  movl %esi, %edx
  orl %r10d, %edx
  andl $3840, %edx
  movl %esi, %r11d
  cmpl %r10d, %esi
  cmovbl %r10d, %r11d
  cmpw %r10w, %si
  cmovbl %r10d, %esi
  andl $61440, %esi
  addw $4096, %si
  cmovbl 2360(%r14), %esi
  leal 5(%rdx,%rsi), %edx
  movw %dx, %r11w
  cmpq 88(%r14), %rcx
  ja cl_exhausted
  addq $3, 72(%r14)
  movl %r11d, 0(%r15,%rcx,4)
  movq %r9, 4(%r15,%rcx,4)
  movl %ecx, %eax
  popq %r13
  popq %rcx
  popq %rdx
  movq %rdx, 301989888(%r14,%rcx)
  movl %ebx, 301989896(%r14,%rcx)
  movl %eax, 301989900(%r14,%rcx)
  retq⸩

/-- `inst_lparams_gx__notapp:` (20 instructions). -/
def b1 : Program := ⸨prog|
inst_lparams_gx__notapp:
  subq $32, %rsp
  movzbl 0(%r15,%r13,4), %eax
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
  movq %rdx, 301989888(%r14,%rcx)
  movl %ebx, 301989896(%r14,%rcx)
  movl %eax, 301989900(%r14,%rcx)
  retq⸩

/-- `inst_lparams_gx__const:` (18 instructions). -/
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
  imulq $-1640531535, %rdx, %rcx
  shrq $20, %rcx
  andl $16777200, %ecx
  cmpq %rdx, 301989888(%r14,%rcx)
  jne inst_lparams_gx__lmiss
  cmpl %ebx, 301989896(%r14,%rcx)
  jne inst_lparams_gx__lmiss
  movl 301989900(%r14,%rcx), %eax
  movq %rax, 8(%rsp)
  jmp inst_lparams_gx__const_mk⸩

/-- `inst_lparams_gx__lmiss:` (13 instructions). -/
def b7 : Program := ⸨prog|
inst_lparams_gx__lmiss:
  movq 8(%r15,%rax,4), %rsi
  leaq 15(,%rsi,4), %rcx
  andq $-16, %rcx
  movq %rcx, 24(%rsp)
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb cl_exhausted
  cmpq %r8, %rcx
  ja cl_exhausted
  movq %rsp, %r13
  subq %rcx, %rsp
  leaq 16(%r15,%rax,4), %r10
  xorl %r9d, %r9d⸩

/-- `inst_lparams_gx__el:` (5 instructions). -/
def e0 : Program := ⸨prog|
inst_lparams_gx__el:
  movl (%r10,%r9,4), %eax
  cmpb $20, 0(%r15,%rax,4)
  jne inst_lparams_gx__el_np
  movl 8(%r15,%rax,4), %edx
  xorl %ecx, %ecx⸩

/-- `inst_lparams_gx__el_look:` (6 instructions). -/
def e1 : Program := ⸨prog|
inst_lparams_gx__el_look:
  cmpl (%rbx,%rcx,4), %edx
  je inst_lparams_gx__el_found
  addq $1, %rcx
  cmpl %r12d, %ecx
  jne inst_lparams_gx__el_look
  jmp inst_lparams_gx__el_put⸩

/-- `inst_lparams_gx__el_found:` (1 instructions). -/
def e2 : Program := ⸨prog|
inst_lparams_gx__el_found:
  movl (%rbp,%rcx,4), %eax⸩

/-- `inst_lparams_gx__el_put:` (16 instructions). -/
def e3 : Program := ⸨prog|
inst_lparams_gx__el_put:
  movl %eax, (%rsp,%r9,4)
  addq $1, %r9
  cmpq %rsi, %r9
  jne inst_lparams_gx__el
  movq %rsp, %rdi
  callq st_mk_llist
  addq 24(%r13), %rsp
  movq 8(%rsp), %rdx
  xorq %r12, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $20, %rcx
  andl $16777200, %ecx
  movq %rdx, 301989888(%r14,%rcx)
  movl %ebx, 301989896(%r14,%rcx)
  movl %eax, 301989900(%r14,%rcx)
  movq %rax, 8(%rsp)⸩

/-- `inst_lparams_gx__const_mk:` (4 instructions). -/
def b10 : Program := ⸨prog|
inst_lparams_gx__const_mk:
  movq 0(%rsp), %rdi
  movq 8(%rsp), %rsi
  callq st_mk_const
  jmp inst_lparams_gx__out⸩

/-- `inst_lparams_gx__el_np:` (13 instructions). -/
def e4 : Program := ⸨prog|
inst_lparams_gx__el_np:
  testl $512, 0(%r15,%rax,4)
  je inst_lparams_gx__el_put
  movq %r12, %rdx
  xorq %rax, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $20, %rcx
  andl $16777200, %ecx
  cmpq %rdx, 301989888(%r14,%rcx)
  jne inst_lparams_gx__el_new
  cmpl %ebx, 301989896(%r14,%rcx)
  jne inst_lparams_gx__el_new
  movl 301989900(%r14,%rcx), %eax
  jmp inst_lparams_gx__el_put⸩

/-- `inst_lparams_gx__el_new:` (20 instructions). -/
def e5 : Program := ⸨prog|
inst_lparams_gx__el_new:
  movl %eax, 20(%r13)
  movl %r9d, 16(%r13)
  movq %rbx, %rdi
  movq %rbp, %rsi
  movl %r12d, %edx
  movl %eax, %ecx
  callq lvl_subst
  movq 8(%r13), %rcx
  movq 8(%r15,%rcx,4), %rsi
  leaq 16(%r15,%rcx,4), %r10
  movl 20(%r13), %edx
  xorq %r12, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $20, %rcx
  andl $16777200, %ecx
  movq %rdx, 301989888(%r14,%rcx)
  movl %ebx, 301989896(%r14,%rcx)
  movl %eax, 301989900(%r14,%rcx)
  movl 16(%r13), %r9d
  jmp inst_lparams_gx__el_put⸩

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
  callq inst_lparams_ask⸩

/-- `inst_lparams_gx__bin_t:` (6 instructions). -/
def b13 : Program := ⸨prog|
inst_lparams_gx__bin_t:
  movq %rax, 0(%rsp)
  movl 8(%r15,%r13,4), %edi
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_gx__bin_b
  callq inst_lparams_ask⸩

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
  callq inst_lparams_ask⸩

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
  callq inst_lparams_ask⸩

/-- `inst_lparams_gx__let_t:` (6 instructions). -/
def b19 : Program := ⸨prog|
inst_lparams_gx__let_t:
  movq %rax, 0(%rsp)
  movl 12(%r15,%r13,4), %edi
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_gx__let_v
  callq inst_lparams_ask⸩

/-- `inst_lparams_gx__let_v:` (6 instructions). -/
def b20 : Program := ⸨prog|
inst_lparams_gx__let_v:
  movq %rax, 8(%rsp)
  movl 24(%r15,%r13,4), %edi
  movl %edi, %eax
  testl $512, 0(%r15,%rdi,4)
  je inst_lparams_gx__let_b
  callq inst_lparams_ask⸩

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
  callq inst_lparams_ask⸩

/-- `inst_lparams_gx__proj_e:` (5 instructions). -/
def b23 : Program := ⸨prog|
inst_lparams_gx__proj_e:
  movl 8(%r15,%r13,4), %edi
  movq 24(%r15,%r13,4), %rsi
  movl %eax, %edx
  callq st_mk_proj
  jmp inst_lparams_gx__out⸩

/-- `inst_lparams_x.s`, block by block (`inst_lparams_x`, `inst_lparams_ask`, `inst_lparams_gx`). -/
def code : Program := c0 ++ c1 ++ c2 ++ c2b ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c8b ++ c9 ++ c10 ++ c11 ++ c12 ++ a0 ++ b0 ++ b4 ++ b5 ++ d0 ++ d1 ++ d2 ++ d3 ++ d4 ++ d5 ++ b1 ++ b2 ++ b6 ++ b7 ++ e0 ++ e1 ++ e2 ++ e3 ++ b10 ++ e4 ++ e5 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23

end ConLecheX86.Hand.Prove.F5c.ILPXCode2
