import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.GoCode

/-- `inst_rev_go_m:` (13 instructions). -/
def g0 : Program := ⸨prog|
inst_rev_go_m:
  movq 3840(%r14), %rdx
  orq %rdi, %rdx
  movabsq $11400714819323198485, %rcx
  imulq %rdx, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq 928(%r14), %rcx
  cmpq %rdx, 0(%rcx)
  jne inst_rev_go_m__miss
  cmpl %r13d, 8(%rcx)
  jne inst_rev_go_m__miss
  movl 12(%rcx), %eax
  retq⸩

/-- `inst_rev_go_m__miss:` (14 instructions). -/
def g1 : Program := ⸨prog|
inst_rev_go_m__miss:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rdx
  pushq %rcx
  cmpb $5, 0(%r15,%rdi,4)
  jne inst_rev_go_m__notapp
  pushq %rbx
  movq %rdi, %rbx
  movl 4(%r15,%rdi,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_m__app_fc
  cmpb $1, 0(%r15,%rdi,4)
  je inst_rev_go_m__app_fv
  callq inst_rev_go_m⸩

/-- `inst_rev_go_m__app_fw:` (7 instructions). -/
def g2 : Program := ⸨prog|
inst_rev_go_m__app_fw:
  movl 8(%r15,%rbx,4), %edi
  movl %eax, %ebx
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_m__app_ac
  cmpb $1, 0(%r15,%rdi,4)
  je inst_rev_go_m__app_av
  callq inst_rev_go_m⸩

/-- `inst_rev_go_m__app_a:` (10 instructions). -/
def g3 : Program := ⸨prog|
inst_rev_go_m__app_a:
  shlq $32, %rax
  leaq (%rax,%rbx), %r9
  movabsq $11400714819323198485, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8
  movl (%r8,%rdx,4), %eax
  cmpq %r9, 4(%r15,%rax,4)
  je inst_rev_go_m__out
  callq st_mk_app_swk⸩

/-- `inst_rev_go_m__out:` (7 instructions). -/
def g4 : Program := ⸨prog|
inst_rev_go_m__out:
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 0(%rcx)
  movl %r13d, 8(%rcx)
  movl %eax, 12(%rcx)
  retq⸩

/-- `inst_rev_go_m__app_fc:` (6 instructions). -/
def g5 : Program := ⸨prog|
inst_rev_go_m__app_fc:
  xchgq %rbx, %rdi
  movl 8(%r15,%rdi,4), %edi
  cmpb $1, 0(%r15,%rdi,4)
  je inst_rev_go_m__app_av
  callq inst_rev_go_m
  jmp inst_rev_go_m__app_a⸩

/-- `inst_rev_go_m__app_ac:` (2 instructions). -/
def g6 : Program := ⸨prog|
inst_rev_go_m__app_ac:
  movl %edi, %eax
  jmp inst_rev_go_m__app_a⸩

/-- `inst_rev_go_m__app_av:` (10 instructions). -/
def g7 : Program := ⸨prog|
inst_rev_go_m__app_av:
  movq 8(%r15,%rdi,4), %rcx
  subq %rbp, %rcx
  cmpq 456(%r14), %rcx
  jae inst_rev_go_m__app_ax
  movq 448(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %eax
  je inst_rev_go_m__app_a
  cmpw %bp, 2(%r15,%rax,4)
  jbe inst_rev_go_m__app_a⸩

/-- `inst_rev_go_m__app_ax:` (2 instructions). -/
def g8 : Program := ⸨prog|
inst_rev_go_m__app_ax:
  callq inst_rev_go_m
  jmp inst_rev_go_m__app_a⸩

/-- `inst_rev_go_m__app_fv:` (10 instructions). -/
def g9 : Program := ⸨prog|
inst_rev_go_m__app_fv:
  movq 8(%r15,%rdi,4), %rcx
  subq %rbp, %rcx
  cmpq 456(%r14), %rcx
  jae inst_rev_go_m__app_fx
  movq 448(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %eax
  je inst_rev_go_m__app_fw
  cmpw %bp, 2(%r15,%rax,4)
  jbe inst_rev_go_m__app_fw⸩

/-- `inst_rev_go_m__app_fx:` (2 instructions). -/
def g10 : Program := ⸨prog|
inst_rev_go_m__app_fx:
  callq inst_rev_go_m
  jmp inst_rev_go_m__app_fw⸩

/-- `inst_rev_go_m__notapp:` (14 instructions). -/
def g11 : Program := ⸨prog|
inst_rev_go_m__notapp:
  movl 0(%r15,%rdi,4), %eax
  cmpb $6, %al
  je inst_rev_go_m__bin
  cmpb $7, %al
  je inst_rev_go_m__bin
  cmpb $1, %al
  je inst_rev_go_m__bvar
  cmpb $8, %al
  je inst_rev_go_m__let
  cmpb $11, %al
  je inst_rev_go_m__proj
  addq $16, %rsp
  movl %edi, %eax
  retq⸩

/-- `inst_rev_go_m__bvar:` (30 instructions). -/
def g12 : Program := ⸨prog|
inst_rev_go_m__bvar:
  addq $16, %rsp
  movq 8(%r15,%rdi,4), %rcx
  subq %rbp, %rcx
  cmpq 456(%r14), %rcx
  jae inst_rev_go_m__lower
  movq 448(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %eax
  je inst_rev_go_m__bvret
  cmpw %bp, 2(%r15,%rax,4)
  jbe inst_rev_go_m__bvret
  negq %rcx
  pushq 456(%r14)
  pushq 3840(%r14)
  subq $8, %rsp
  movq %rcx, 456(%r14)
  movq %rcx, %r8
  shlq $48, %r8
  movq %rbp, %r9
  shlq $32, %r9
  orq %r9, %r8
  movq %r8, 3840(%r14)
  movl %eax, %edi
  callq inst_rev_go_m
  addq $8, %rsp
  popq %rdx
  movq %rdx, 3840(%r14)
  popq %rdx
  movq %rdx, 456(%r14)
  retq⸩

/-- `inst_rev_go_m__bvret:` (1 instructions). -/
def g13 : Program := ⸨prog|
inst_rev_go_m__bvret:
  retq⸩

/-- `inst_rev_go_m__lower:` (6 instructions). -/
def g14 : Program := ⸨prog|
inst_rev_go_m__lower:
  movq 8(%r15,%rdi,4), %rdi
  subq 456(%r14), %rdi
  subq $8, %rsp
  callq st_mk_bvar
  addq $8, %rsp
  retq⸩

/-- `inst_rev_go_m__bin:` (11 instructions). -/
def g15 : Program := ⸨prog|
inst_rev_go_m__bin:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 4(%r15,%rbx,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_m__bin_t
  cmpb $1, 0(%r15,%rdi,4)
  je inst_rev_go_m__bin_tv
  callq inst_rev_go_m
  movl %eax, %edi⸩

/-- `inst_rev_go_m__bin_t:` (13 instructions). -/
def g16 : Program := ⸨prog|
inst_rev_go_m__bin_t:
  movl %edi, %r12d
  leaq 1(%rbp), %rbp
  cmpq $65535, %rbp
  jae cl_exhausted
  movl 8(%r15,%rbx,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_m__bin_b
  cmpb $1, 0(%r15,%rdi,4)
  je inst_rev_go_m__bin_bv
  addl $1, 3844(%r14)
  callq inst_rev_go_m
  subl $1, 3844(%r14)
  movl %eax, %edi⸩

/-- `inst_rev_go_m__bin_b:` (6 instructions). -/
def g17 : Program := ⸨prog|
inst_rev_go_m__bin_b:
  movl %edi, %esi
  movl %r12d, %edi
  cmpb $6, 0(%r15,%rbx,4)
  jne inst_rev_go_m__bin_pi
  callq st_mk_lam
  jmp inst_rev_go_m__out3⸩

/-- `inst_rev_go_m__bin_pi:` (1 instructions). -/
def g18 : Program := ⸨prog|
inst_rev_go_m__bin_pi:
  callq st_mk_pi⸩

/-- `inst_rev_go_m__out3:` (3 instructions). -/
def g19 : Program := ⸨prog|
inst_rev_go_m__out3:
  popq %r12
  popq %rbp
  jmp inst_rev_go_m__out⸩

/-- `inst_rev_go_m__bin_tv:` (10 instructions). -/
def g20 : Program := ⸨prog|
inst_rev_go_m__bin_tv:
  movq 8(%r15,%rdi,4), %rcx
  subq %rbp, %rcx
  cmpq 456(%r14), %rcx
  jae inst_rev_go_m__bin_tx
  movq 448(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %eax
  je inst_rev_go_m__bin_tw
  cmpw %bp, 2(%r15,%rax,4)
  jbe inst_rev_go_m__bin_tw⸩

/-- `inst_rev_go_m__bin_tx:` (1 instructions). -/
def g21 : Program := ⸨prog|
inst_rev_go_m__bin_tx:
  callq inst_rev_go_m⸩

/-- `inst_rev_go_m__bin_tw:` (2 instructions). -/
def g22 : Program := ⸨prog|
inst_rev_go_m__bin_tw:
  movl %eax, %edi
  jmp inst_rev_go_m__bin_t⸩

/-- `inst_rev_go_m__bin_bv:` (10 instructions). -/
def g23 : Program := ⸨prog|
inst_rev_go_m__bin_bv:
  movq 8(%r15,%rdi,4), %rcx
  subq %rbp, %rcx
  cmpq 456(%r14), %rcx
  jae inst_rev_go_m__bin_bx
  movq 448(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %eax
  je inst_rev_go_m__bin_bw
  cmpw %bp, 2(%r15,%rax,4)
  jbe inst_rev_go_m__bin_bw⸩

/-- `inst_rev_go_m__bin_bx:` (3 instructions). -/
def g24 : Program := ⸨prog|
inst_rev_go_m__bin_bx:
  addl $1, 3844(%r14)
  callq inst_rev_go_m
  subl $1, 3844(%r14)⸩

/-- `inst_rev_go_m__bin_bw:` (2 instructions). -/
def g25 : Program := ⸨prog|
inst_rev_go_m__bin_bw:
  movl %eax, %edi
  jmp inst_rev_go_m__bin_b⸩

/-- `inst_rev_go_m__let:` (9 instructions). -/
def g26 : Program := ⸨prog|
inst_rev_go_m__let:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 8(%r15,%rbx,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_m__let_t
  callq inst_rev_go_m
  movl %eax, %edi⸩

/-- `inst_rev_go_m__let_t:` (6 instructions). -/
def g27 : Program := ⸨prog|
inst_rev_go_m__let_t:
  movl %edi, %r12d
  movl 12(%r15,%rbx,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_m__let_v
  callq inst_rev_go_m
  movl %eax, %edi⸩

/-- `inst_rev_go_m__let_v:` (12 instructions). -/
def g28 : Program := ⸨prog|
inst_rev_go_m__let_v:
  shlq $32, %rdi
  orq %rdi, %r12
  leaq 1(%rbp), %rbp
  cmpq $65535, %rbp
  jae cl_exhausted
  movl 24(%r15,%rbx,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_m__let_b
  addl $1, 3844(%r14)
  callq inst_rev_go_m
  subl $1, 3844(%r14)
  movl %eax, %edi⸩

/-- `inst_rev_go_m__let_b:` (6 instructions). -/
def g29 : Program := ⸨prog|
inst_rev_go_m__let_b:
  movl %edi, %edx
  movl %r12d, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  callq st_mk_let
  jmp inst_rev_go_m__out3⸩

/-- `inst_rev_go_m__proj:` (11 instructions). -/
def g30 : Program := ⸨prog|
inst_rev_go_m__proj:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 12(%r15,%rbx,4), %edi
  callq inst_rev_go_m
  movl %eax, %edx
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  callq st_mk_proj
  jmp inst_rev_go_m__out3⸩

/-- `inst_rev_go_p:` (18 instructions). -/
def p0 : Program := ⸨prog|
inst_rev_go_p:
  cmpb $5, 0(%r15,%rdi,4)
  jne inst_rev_go_p__notapp
  movl 4(%r15,%rdi,4), %esi
  cmpw %bp, 2(%r15,%rsi,4)
  ja inst_rev_go_p__app_g
  movl 8(%r15,%rdi,4), %edi
  cmpb $1, 0(%r15,%rdi,4)
  jne inst_rev_go_p__app_gc
  movq 8(%r15,%rdi,4), %rcx
  subq %rbp, %rcx
  cmpq 456(%r14), %rcx
  jae inst_rev_go_p__app_gc
  movq 448(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %eax
  je inst_rev_go_p__app_e
  cmpw %bp, 2(%r15,%rax,4)
  ja inst_rev_go_p__app_gc⸩

/-- `inst_rev_go_p__app_e:` (10 instructions). -/
def p1 : Program := ⸨prog|
inst_rev_go_p__app_e:
  shlq $32, %rax
  leaq (%rax,%rsi), %r9
  movabsq $11400714819323198485, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8
  movl (%r8,%rdx,4), %eax
  cmpq %r9, 4(%r15,%rax,4)
  jne inst_rev_go_p__app_ek
  retq⸩

/-- `inst_rev_go_p__app_ek:` (1 instructions). -/
def p2 : Program := ⸨prog|
inst_rev_go_p__app_ek:
  jmp st_mk_app_swk⸩

/-- `inst_rev_go_p__app_gc:` (6 instructions). -/
def p3 : Program := ⸨prog|
inst_rev_go_p__app_gc:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  movl %esi, %ebx
  callq inst_rev_go_p
  jmp inst_rev_go_p__app_a⸩

/-- `inst_rev_go_p__app_g:` (6 instructions). -/
def p4 : Program := ⸨prog|
inst_rev_go_p__app_g:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  movq %rdi, %rbx
  movl %esi, %edi
  callq inst_rev_go_p⸩

/-- `inst_rev_go_p__app_fw:` (7 instructions). -/
def p5 : Program := ⸨prog|
inst_rev_go_p__app_fw:
  movl 8(%r15,%rbx,4), %edi
  movl %eax, %ebx
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_p__app_ac
  cmpb $1, 0(%r15,%rdi,4)
  je inst_rev_go_p__app_av
  callq inst_rev_go_p⸩

/-- `inst_rev_go_p__app_a:` (11 instructions). -/
def p6 : Program := ⸨prog|
inst_rev_go_p__app_a:
  shlq $32, %rax
  leaq (%rax,%rbx), %r9
  movabsq $11400714819323198485, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8
  movl (%r8,%rdx,4), %eax
  cmpq %r9, 4(%r15,%rax,4)
  jne inst_rev_go_p__appk
  popq %rbx
  retq⸩

/-- `inst_rev_go_p__appk:` (2 instructions). -/
def p7 : Program := ⸨prog|
inst_rev_go_p__appk:
  popq %rbx
  jmp st_mk_app_swk⸩

/-- `inst_rev_go_p__app_ac:` (2 instructions). -/
def p8 : Program := ⸨prog|
inst_rev_go_p__app_ac:
  movl %edi, %eax
  jmp inst_rev_go_p__app_a⸩

/-- `inst_rev_go_p__app_av:` (10 instructions). -/
def p9 : Program := ⸨prog|
inst_rev_go_p__app_av:
  movq 8(%r15,%rdi,4), %rcx
  subq %rbp, %rcx
  cmpq 456(%r14), %rcx
  jae inst_rev_go_p__app_ax
  movq 448(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %eax
  je inst_rev_go_p__app_a
  cmpw %bp, 2(%r15,%rax,4)
  jbe inst_rev_go_p__app_a⸩

/-- `inst_rev_go_p__app_ax:` (2 instructions). -/
def p10 : Program := ⸨prog|
inst_rev_go_p__app_ax:
  callq inst_rev_go_p
  jmp inst_rev_go_p__app_a⸩

/-- `inst_rev_go_p__notapp:` (13 instructions). -/
def p11 : Program := ⸨prog|
inst_rev_go_p__notapp:
  movl 0(%r15,%rdi,4), %eax
  cmpb $1, %al
  je inst_rev_go_p__bvar
  cmpb $6, %al
  je inst_rev_go_p__bin
  cmpb $7, %al
  je inst_rev_go_p__bin
  cmpb $8, %al
  je inst_rev_go_p__let
  cmpb $11, %al
  je inst_rev_go_p__proj
  movl %edi, %eax
  retq⸩

/-- `inst_rev_go_p__bvar:` (28 instructions). -/
def p12 : Program := ⸨prog|
inst_rev_go_p__bvar:
  movq 8(%r15,%rdi,4), %rcx
  subq %rbp, %rcx
  cmpq 456(%r14), %rcx
  jae inst_rev_go_p__lower
  movq 448(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %eax
  je inst_rev_go_p__bvret
  cmpw %bp, 2(%r15,%rax,4)
  jbe inst_rev_go_p__bvret
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  negq %rcx
  pushq 456(%r14)
  pushq 3840(%r14)
  pushq %r13
  movq %rcx, 456(%r14)
  movq %rcx, %r8
  shlq $48, %r8
  movq %rbp, %r9
  shlq $32, %r9
  orq %r9, %r8
  movq %r8, 3840(%r14)
  movl %eax, %edi
  cmpb $240, 1(%r15,%rdi,4)
  jb inst_rev_go_p__re_p
  addl $1, 532(%r14)
  jb inst_rev_go_p__wrap⸩

/-- `inst_rev_go_p__re_m:` (8 instructions). -/
def p13 : Program := ⸨prog|
inst_rev_go_p__re_m:
  movl 532(%r14), %r13d
  callq inst_rev_go_m
  popq %r13
  popq %rdx
  movq %rdx, 3840(%r14)
  popq %rdx
  movq %rdx, 456(%r14)
  retq⸩

/-- `inst_rev_go_p__wrap:` (2 instructions). -/
def p14 : Program := ⸨prog|
inst_rev_go_p__wrap:
  callq walk_wrap
  jmp inst_rev_go_p__re_m⸩

/-- `inst_rev_go_p__re_p:` (6 instructions). -/
def p15 : Program := ⸨prog|
inst_rev_go_p__re_p:
  callq inst_rev_go_p
  addq $8, %rsp
  popq %rdx
  movq %rdx, 3840(%r14)
  popq %rdx
  movq %rdx, 456(%r14)⸩

/-- `inst_rev_go_p__bvret:` (1 instructions). -/
def p16 : Program := ⸨prog|
inst_rev_go_p__bvret:
  retq⸩

/-- `inst_rev_go_p__lower:` (8 instructions). -/
def p17 : Program := ⸨prog|
inst_rev_go_p__lower:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movq 8(%r15,%rdi,4), %rdi
  subq 456(%r14), %rdi
  subq $8, %rsp
  callq st_mk_bvar
  addq $8, %rsp
  retq⸩

/-- `inst_rev_go_p__bin:` (13 instructions). -/
def p18 : Program := ⸨prog|
inst_rev_go_p__bin:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 4(%r15,%rbx,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_p__bin_t
  cmpb $1, 0(%r15,%rdi,4)
  je inst_rev_go_p__bin_tv
  callq inst_rev_go_p
  movl %eax, %edi⸩

/-- `inst_rev_go_p__bin_t:` (11 instructions). -/
def p19 : Program := ⸨prog|
inst_rev_go_p__bin_t:
  movl %edi, %r12d
  leaq 1(%rbp), %rbp
  cmpq $65535, %rbp
  jae cl_exhausted
  movl 8(%r15,%rbx,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_p__bin_b
  cmpb $1, 0(%r15,%rdi,4)
  je inst_rev_go_p__bin_bv
  callq inst_rev_go_p
  movl %eax, %edi⸩

/-- `inst_rev_go_p__bin_b:` (6 instructions). -/
def p20 : Program := ⸨prog|
inst_rev_go_p__bin_b:
  movl %edi, %esi
  movl %r12d, %edi
  cmpb $6, 0(%r15,%rbx,4)
  jne inst_rev_go_p__bin_pi
  callq st_mk_lam
  jmp inst_rev_go_p__out⸩

/-- `inst_rev_go_p__bin_pi:` (2 instructions). -/
def p21 : Program := ⸨prog|
inst_rev_go_p__bin_pi:
  callq st_mk_pi
  jmp inst_rev_go_p__out⸩

/-- `inst_rev_go_p__bin_tv:` (10 instructions). -/
def p22 : Program := ⸨prog|
inst_rev_go_p__bin_tv:
  movq 8(%r15,%rdi,4), %rcx
  subq %rbp, %rcx
  cmpq 456(%r14), %rcx
  jae inst_rev_go_p__bin_tx
  movq 448(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %eax
  je inst_rev_go_p__bin_tw
  cmpw %bp, 2(%r15,%rax,4)
  jbe inst_rev_go_p__bin_tw⸩

/-- `inst_rev_go_p__bin_tx:` (1 instructions). -/
def p23 : Program := ⸨prog|
inst_rev_go_p__bin_tx:
  callq inst_rev_go_p⸩

/-- `inst_rev_go_p__bin_tw:` (2 instructions). -/
def p24 : Program := ⸨prog|
inst_rev_go_p__bin_tw:
  movl %eax, %edi
  jmp inst_rev_go_p__bin_t⸩

/-- `inst_rev_go_p__bin_bv:` (10 instructions). -/
def p25 : Program := ⸨prog|
inst_rev_go_p__bin_bv:
  movq 8(%r15,%rdi,4), %rcx
  subq %rbp, %rcx
  cmpq 456(%r14), %rcx
  jae inst_rev_go_p__bin_bx
  movq 448(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %eax
  je inst_rev_go_p__bin_bw
  cmpw %bp, 2(%r15,%rax,4)
  jbe inst_rev_go_p__bin_bw⸩

/-- `inst_rev_go_p__bin_bx:` (1 instructions). -/
def p26 : Program := ⸨prog|
inst_rev_go_p__bin_bx:
  callq inst_rev_go_p⸩

/-- `inst_rev_go_p__bin_bw:` (2 instructions). -/
def p27 : Program := ⸨prog|
inst_rev_go_p__bin_bw:
  movl %eax, %edi
  jmp inst_rev_go_p__bin_b⸩

/-- `inst_rev_go_p__let:` (11 instructions). -/
def p28 : Program := ⸨prog|
inst_rev_go_p__let:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 8(%r15,%rbx,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_p__let_t
  callq inst_rev_go_p
  movl %eax, %edi⸩

/-- `inst_rev_go_p__let_t:` (6 instructions). -/
def p29 : Program := ⸨prog|
inst_rev_go_p__let_t:
  movl %edi, %r12d
  movl 12(%r15,%rbx,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_p__let_v
  callq inst_rev_go_p
  movl %eax, %edi⸩

/-- `inst_rev_go_p__let_v:` (10 instructions). -/
def p30 : Program := ⸨prog|
inst_rev_go_p__let_v:
  shlq $32, %rdi
  orq %rdi, %r12
  leaq 1(%rbp), %rbp
  cmpq $65535, %rbp
  jae cl_exhausted
  movl 24(%r15,%rbx,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_p__let_b
  callq inst_rev_go_p
  movl %eax, %edi⸩

/-- `inst_rev_go_p__let_b:` (6 instructions). -/
def p31 : Program := ⸨prog|
inst_rev_go_p__let_b:
  movl %edi, %edx
  movl %r12d, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  callq st_mk_let
  jmp inst_rev_go_p__out⸩

/-- `inst_rev_go_p__proj:` (10 instructions). -/
def p32 : Program := ⸨prog|
inst_rev_go_p__proj:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 12(%r15,%rbx,4), %edi
  cmpb $1, 0(%r15,%rdi,4)
  je inst_rev_go_p__proj_xv
  callq inst_rev_go_p⸩

/-- `inst_rev_go_p__proj_x:` (4 instructions). -/
def p33 : Program := ⸨prog|
inst_rev_go_p__proj_x:
  movl %eax, %edx
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  callq st_mk_proj⸩

/-- `inst_rev_go_p__out:` (4 instructions). -/
def p34 : Program := ⸨prog|
inst_rev_go_p__out:
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `inst_rev_go_p__proj_xv:` (10 instructions). -/
def p35 : Program := ⸨prog|
inst_rev_go_p__proj_xv:
  movq 8(%r15,%rdi,4), %rcx
  subq %rbp, %rcx
  cmpq 456(%r14), %rcx
  jae inst_rev_go_p__proj_xx
  movq 448(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %eax
  je inst_rev_go_p__proj_x
  cmpw %bp, 2(%r15,%rax,4)
  jbe inst_rev_go_p__proj_x⸩

/-- `inst_rev_go_p__proj_xx:` (2 instructions). -/
def p36 : Program := ⸨prog|
inst_rev_go_p__proj_xx:
  callq inst_rev_go_p
  jmp inst_rev_go_p__proj_x⸩

/-- The blocks of `inst_rev_go_m`. -/
def code_inst_rev_go_m : Program := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30

/-- The blocks of `inst_rev_go_p`. -/
def code_inst_rev_go_p : Program := p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8 ++ p9 ++ p10 ++ p11 ++ p12 ++ p13 ++ p14 ++ p15 ++ p16 ++ p17 ++ p18 ++ p19 ++ p20 ++ p21 ++ p22 ++ p23 ++ p24 ++ p25 ++ p26 ++ p27 ++ p28 ++ p29 ++ p30 ++ p31 ++ p32 ++ p33 ++ p34 ++ p35 ++ p36

end ConLecheX86.F2.Prove.Walk.GoCode
