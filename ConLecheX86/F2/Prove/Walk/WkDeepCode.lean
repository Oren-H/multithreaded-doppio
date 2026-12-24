import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.WkDeepCode

def en : Program := ⸨prog|
wk_entry:
  subq $8, %rsp
  callq entry_layout_x
  addq $8, %rsp
  movq 1216(%r14), %rcx
  subq $16777216, %rcx
  movq %rcx, 96(%r14)
  movabsq $9223372036586340352, %rcx
  movq %rcx, 3976(%r14)
  cmpq $0, 2184(%r14)
  jne wk_entry__small
  movq $1, 96(%r14)
  movq $0, 3976(%r14)⸩

def en1 : Program := ⸨prog|
wk_entry__small:
  retq⸩

def en1F : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  retq
  retq
  retq
  retq
  retq⸩

def code_wk_entry : Program :=
  en ++ en1 ++ en1F

def wn : Program := ⸨prog|
wk_walk_n:
  movq 96(%r14), %rcx
  cmpq 56(%r14), %rcx
  jb inst_rev_was_n
  movq %rsp, 3920(%r14)
  movl %ebp, 3928(%r14)
  movl %edi, 4016(%r14)
  movq %rbx, 3992(%r14)
  movq %r12, 4008(%r14)
  jmp inst_rev_go_n⸩

def wnF : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq
  retq⸩

def code_wk_walk_n : Program :=
  wn ++ wnF

def wl : Program := ⸨prog|
wk_walk_l:
  movq 96(%r14), %rcx
  cmpq 56(%r14), %rcx
  jb inst_lr_was
  movq %rsp, 3920(%r14)
  movl $-1, 3928(%r14)
  jmp inst_lr_go⸩

def wlF : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  retq
  retq
  retq
  retq
  retq
  retq⸩

def code_wk_walk_l : Program :=
  wl ++ wlF

def d0 : Program := ⸨prog|
inst_rev_go_d:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 3640(%r14), %esi
  cmpl 3896(%r14), %esi
  je inst_rev_go_d__ask
  movl %esi, 3896(%r14)
  addl $1, 3904(%r14)⸩

def d1 : Program := ⸨prog|
inst_rev_go_d__ask:
  callq wk_ask
  testl %eax, %eax
  je inst_rev_go_d__visit
  retq⸩

def d2 : Program := ⸨prog|
inst_rev_go_d__visit:
  cmpb $5, 0(%r15,%rdi,4)
  jne inst_rev_go_d__notapp
  pushq %rdx
  pushq %rcx
  pushq %rbx
  movq %rdi, %rbx
  movl 4(%r15,%rdi,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_d__app_fc
  callq inst_rev_go_n⸩

def d3 : Program := ⸨prog|
inst_rev_go_d__app_fw:
  movl 8(%r15,%rbx,4), %edi
  movl %eax, %ebx
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_d__app_ac
  cmpb $1, 0(%r15,%rdi,4)
  je inst_rev_go_d__app_av
  callq inst_rev_go_n⸩

def d4 : Program := ⸨prog|
inst_rev_go_d__app_a:
  imulq $1073741824, %rax, %rcx
  cmpl %ebx, %eax
  cmovbl %ebx, %eax
  leaq (%rbx,%rcx,4), %r9
  leaq 3(%rax), %rax
  cmpq 72(%r14), %rax
  je inst_rev_go_d__nnew
  cmpq %r9, 4(%r15,%rax,4)
  je inst_rev_go_d__nbeh⸩

def d5 : Program := ⸨prog|
inst_rev_go_d__ntab:
  movabsq $21474836484, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8
  movl (%r8,%rdx,4), %eax
  cmpq %r9, 4(%r15,%rax,4)
  je inst_rev_go_d__out
  callq st_mk_app_swk⸩

def d6 : Program := ⸨prog|
inst_rev_go_d__out:
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  jmp wk_point⸩

def d7 : Program := ⸨prog|
inst_rev_go_d__nbeh:
  cmpb $5, -12(%r15,%rax,4)
  jne inst_rev_go_d__nbeho⸩

def d8 : Program := ⸨prog|
inst_rev_go_d__nbehk:
  cmpb $5, 0(%r15,%rax,4)
  jne inst_rev_go_d__ntab
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  jmp wk_point⸩

def d9 : Program := ⸨prog|
inst_rev_go_d__nbeho:
  movzbl -12(%r15,%rax,4), %ecx
  subl $6, %ecx
  cmpl $1, %ecx
  ja inst_rev_go_d__ntab
  jmp inst_rev_go_d__nbehk⸩

def d10 : Program := ⸨prog|
inst_rev_go_d__nnew:
  movl 0(%r15,%rbx,4), %esi
  shrq $30, %rcx
  movl 0(%r15,%rcx,4), %r10d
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
  cmpq 88(%r14), %rax
  ja cl_exhausted
  addq $3, 72(%r14)
  movl %r11d, 0(%r15,%rax,4)
  movq %r9, 4(%r15,%rax,4)
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  jmp wk_point⸩

def d11 : Program := ⸨prog|
inst_rev_go_d__app_fc:
  xchgq %rbx, %rdi
  movl 8(%r15,%rdi,4), %edi
  cmpb $1, 0(%r15,%rdi,4)
  je inst_rev_go_d__app_av
  callq inst_rev_go_n
  jmp inst_rev_go_d__app_a⸩

def d12 : Program := ⸨prog|
inst_rev_go_d__app_ac:
  movl %edi, %eax
  jmp inst_rev_go_d__app_a⸩

def d13 : Program := ⸨prog|
inst_rev_go_d__app_av:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_rev_go_d__app_a⸩

def d14 : Program := ⸨prog|
inst_rev_go_d__notapp:
  movl 0(%r15,%rdi,4), %eax
  cmpb $6, %al
  je inst_rev_go_d__bin
  cmpb $7, %al
  je inst_rev_go_d__bin
  cmpb $1, %al
  je inst_rev_go_d__bvar
  cmpb $8, %al
  je inst_rev_go_d__let
  cmpb $11, %al
  je inst_rev_go_d__proj
  movl %edi, %eax
  retq⸩

def d15 : Program := ⸨prog|
inst_rev_go_d__bvar:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  retq⸩

def d16 : Program := ⸨prog|
inst_rev_go_d__bin:
  pushq %rdx
  pushq %rcx
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 4(%r15,%rbx,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_d__bin_t
  cmpb $1, 0(%r15,%rdi,4)
  je inst_rev_go_d__bin_tv
  callq inst_rev_go_n
  movl %eax, %edi⸩

def d17 : Program := ⸨prog|
inst_rev_go_d__bin_t:
  movl %edi, %r12d
  leaq 1(%rbp), %rbp
  cmpq $65535, %rbp
  jae inst_rev_go_d__bin_e
  movl 8(%r15,%rbx,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_d__bin_b
  cmpb $1, 0(%r15,%rdi,4)
  je inst_rev_go_d__bin_bv
  addq 3648(%r14), %r13
  callq inst_rev_go_n⸩

def d18 : Program := ⸨prog|
inst_rev_go_d__bin_z:
  subq 3648(%r14), %r13
  movl %eax, %edi⸩

def d19 : Program := ⸨prog|
inst_rev_go_d__bin_b:
  movl %edi, %esi
  movl %r12d, %edi
  cmpb $6, 0(%r15,%rbx,4)
  jne inst_rev_go_d__bin_pi
  callq st_mk_lam
  jmp inst_rev_go_d__out3⸩

def d20 : Program := ⸨prog|
inst_rev_go_d__bin_pi:
  callq st_mk_pi⸩

def d21 : Program := ⸨prog|
inst_rev_go_d__out3:
  popq %r12
  popq %rbp
  jmp inst_rev_go_d__out⸩

def d22 : Program := ⸨prog|
inst_rev_go_d__bin_tv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax⸩

def d23 : Program := ⸨prog|
inst_rev_go_d__bin_tw:
  movl %eax, %edi
  jmp inst_rev_go_d__bin_t⸩

def d24 : Program := ⸨prog|
inst_rev_go_d__bin_bv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax⸩

def d25 : Program := ⸨prog|
inst_rev_go_d__bin_bw:
  movl %eax, %edi
  jmp inst_rev_go_d__bin_b⸩

def d26 : Program := ⸨prog|
inst_rev_go_d__let:
  pushq %rdx
  pushq %rcx
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 8(%r15,%rbx,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_d__let_t
  callq inst_rev_go_n
  movl %eax, %edi⸩

def d27 : Program := ⸨prog|
inst_rev_go_d__let_t:
  movl %edi, %r12d
  movl 12(%r15,%rbx,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_d__let_v
  callq inst_rev_go_n
  movl %eax, %edi⸩

def d28 : Program := ⸨prog|
inst_rev_go_d__let_v:
  shlq $32, %rdi
  orq %rdi, %r12
  leaq 1(%rbp), %rbp
  cmpq $65535, %rbp
  jae inst_rev_go_d__let_e
  movl 24(%r15,%rbx,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_d__let_b
  addq 3648(%r14), %r13
  callq inst_rev_go_n⸩

def d29 : Program := ⸨prog|
inst_rev_go_d__let_z:
  subq 3648(%r14), %r13
  movl %eax, %edi⸩

def d30 : Program := ⸨prog|
inst_rev_go_d__let_b:
  movl %edi, %edx
  movl %r12d, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  callq st_mk_let
  jmp inst_rev_go_d__out3⸩

def d31 : Program := ⸨prog|
inst_rev_go_d__proj:
  pushq %rdx
  pushq %rcx
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 12(%r15,%rbx,4), %edi
  callq inst_rev_go_n
  movl %eax, %edx
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  callq st_mk_proj
  jmp inst_rev_go_d__out3⸩

def d32 : Program := ⸨prog|
inst_rev_go_d__bin_e:
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne inst_rev_go_d__bin_b
  movq 456(%r14), %rcx
  callq inst_rev_n_old
  callq inst_rev_go_e
  movl 3640(%r14), %r13d
  subq %rbp, %r13
  shlq $32, %r13
  movl $2654364105, %ecx
  subq %rcx, %r13
  jmp inst_rev_go_d__bin_z⸩

def d33 : Program := ⸨prog|
inst_rev_go_d__let_e:
  movl 24(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne inst_rev_go_d__let_b
  movq 456(%r14), %rcx
  callq inst_rev_n_old
  callq inst_rev_go_e
  movl 3640(%r14), %r13d
  subq %rbp, %r13
  shlq $32, %r13
  movl $2654364105, %ecx
  subq %rcx, %r13
  jmp inst_rev_go_d__let_z⸩

def code_inst_rev_go_d : Program :=
  d0 ++ d1 ++ d2 ++ d3 ++ d4 ++ d5 ++ d6 ++ d7 ++ d8 ++ d9 ++ d10 ++ d11 ++ d12 ++ d13 ++ d14 ++ d15 ++ d16 ++ d17 ++ d18 ++ d19 ++ d20 ++ d21 ++
  d22 ++ d23 ++ d24 ++ d25 ++ d26 ++ d27 ++ d28 ++ d29 ++ d30 ++ d31 ++ d32 ++ d33

def l0 : Program := ⸨prog|
inst_lr_go_d:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 3640(%r14), %esi
  cmpl 3896(%r14), %esi
  je inst_lr_go_d__ask
  movl %esi, 3896(%r14)
  addl $1, 3904(%r14)⸩

def l1 : Program := ⸨prog|
inst_lr_go_d__ask:
  callq wk_ask
  testl %eax, %eax
  je inst_lr_go_d__visit
  retq⸩

def l2 : Program := ⸨prog|
inst_lr_go_d__visit:
  pushq %rdx
  pushq %rcx
  pushq %rbx
  movq %rdi, %rbx
  cmpb $5, (%r15,%rdi,4)
  jne inst_lr_go_d__notapp
  movl 4(%r15,%rdi,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_go_d__fn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_d__fl
  callq inst_lr_go⸩

def l3 : Program := ⸨prog|
inst_lr_go_d__fw:
  movl 8(%r15,%rbx,4), %edi
  movl %eax, %ebx
  testl $512, (%r15,%rdi,4)
  je inst_lr_go_d__an
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_d__al
  callq inst_lr_go⸩

def l4 : Program := ⸨prog|
inst_lr_go_d__app:
  imulq $1073741824, %rax, %rcx
  cmpl %ebx, %eax
  cmovbl %ebx, %eax
  leaq (%rbx,%rcx,4), %r9
  leaq 3(%rax), %rax
  cmpq 72(%r14), %rax
  je inst_lr_go_d__nnew
  cmpq %r9, 4(%r15,%rax,4)
  je inst_lr_go_d__nbeh⸩

def l5 : Program := ⸨prog|
inst_lr_go_d__ntab:
  movabsq $21474836484, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8
  movl (%r8,%rdx,4), %eax
  cmpq %r9, 4(%r15,%rax,4)
  je inst_lr_go_d__out
  callq st_mk_app_swk⸩

def l6 : Program := ⸨prog|
inst_lr_go_d__out:
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  jmp wk_point⸩

def l7 : Program := ⸨prog|
inst_lr_go_d__fn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_d__fs
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go_d__fr⸩

def l8 : Program := ⸨prog|
inst_lr_go_d__fv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_go_d__fw⸩

def l9 : Program := ⸨prog|
inst_lr_go_d__fr:
  callq inst_rev_go_n
  jmp inst_lr_go_d__fw⸩

def l10 : Program := ⸨prog|
inst_lr_go_d__fs:
  movl %edi, %eax
  jmp inst_lr_go_d__fw⸩

def l11 : Program := ⸨prog|
inst_lr_go_d__fl:
  callq inst_lr_lc
  jmp inst_lr_go_d__fw⸩

def l12 : Program := ⸨prog|
inst_lr_go_d__an:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_d__as
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go_d__ar⸩

def l13 : Program := ⸨prog|
inst_lr_go_d__av:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_go_d__app⸩

def l14 : Program := ⸨prog|
inst_lr_go_d__ar:
  callq inst_rev_go_n
  jmp inst_lr_go_d__app⸩

def l15 : Program := ⸨prog|
inst_lr_go_d__as:
  movl %edi, %eax
  jmp inst_lr_go_d__app⸩

def l16 : Program := ⸨prog|
inst_lr_go_d__al:
  callq inst_lr_lc
  jmp inst_lr_go_d__app⸩

def l17 : Program := ⸨prog|
inst_lr_go_d__nbeh:
  cmpb $5, -12(%r15,%rax,4)
  jne inst_lr_go_d__nbeho⸩

def l18 : Program := ⸨prog|
inst_lr_go_d__nbehk:
  cmpb $5, 0(%r15,%rax,4)
  jne inst_lr_go_d__ntab
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  jmp wk_point⸩

def l19 : Program := ⸨prog|
inst_lr_go_d__nbeho:
  movzbl -12(%r15,%rax,4), %ecx
  subl $6, %ecx
  cmpl $1, %ecx
  ja inst_lr_go_d__ntab
  jmp inst_lr_go_d__nbehk⸩

def l20 : Program := ⸨prog|
inst_lr_go_d__nnew:
  movl 0(%r15,%rbx,4), %esi
  shrq $30, %rcx
  movl 0(%r15,%rcx,4), %r10d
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
  cmpq 88(%r14), %rax
  ja cl_exhausted
  addq $3, 72(%r14)
  movl %r11d, 0(%r15,%rax,4)
  movq %r9, 4(%r15,%rax,4)
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  jmp wk_point⸩

def l21 : Program := ⸨prog|
inst_lr_go_d__notapp:
  subq $16, %rsp
  movzbl (%r15,%rbx,4), %eax
  cmpl $11, %eax
  je inst_lr_go_d__proj
  cmpq $65534, %rbp
  jae cl_exhausted
  cmpl $8, %eax
  je inst_lr_go_d__let
  movl 4(%r15,%rbx,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_go_d__tn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_d__tl
  callq inst_lr_go⸩

def l22 : Program := ⸨prog|
inst_lr_go_d__tw:
  movl %eax, 0(%rsp)
  movl 8(%r15,%rbx,4), %edi
  addq $1, %rbp
  addq 3648(%r14), %r13
  testl $512, (%r15,%rdi,4)
  je inst_lr_go_d__bn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_d__bl
  callq inst_lr_go⸩

def l23 : Program := ⸨prog|
inst_lr_go_d__bw:
  subq 3648(%r14), %r13
  subq $1, %rbp
  movl 0(%rsp), %edi
  movl %eax, %esi
  cmpb $6, (%r15,%rbx,4)
  jne inst_lr_go_d__pi
  callq st_mk_lam
  addq $16, %rsp
  jmp inst_lr_go_d__out⸩

def l24 : Program := ⸨prog|
inst_lr_go_d__pi:
  callq st_mk_pi
  addq $16, %rsp
  jmp inst_lr_go_d__out⸩

def l25 : Program := ⸨prog|
inst_lr_go_d__tn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_d__ts
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go_d__tr⸩

def l26 : Program := ⸨prog|
inst_lr_go_d__tv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_go_d__tw⸩

def l27 : Program := ⸨prog|
inst_lr_go_d__tr:
  callq inst_rev_go_n
  jmp inst_lr_go_d__tw⸩

def l28 : Program := ⸨prog|
inst_lr_go_d__ts:
  movl %edi, %eax
  jmp inst_lr_go_d__tw⸩

def l29 : Program := ⸨prog|
inst_lr_go_d__tl:
  callq inst_lr_lc
  jmp inst_lr_go_d__tw⸩

def l30 : Program := ⸨prog|
inst_lr_go_d__bn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_d__bs
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go_d__br⸩

def l31 : Program := ⸨prog|
inst_lr_go_d__bv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_go_d__bw⸩

def l32 : Program := ⸨prog|
inst_lr_go_d__br:
  callq inst_rev_go_n
  jmp inst_lr_go_d__bw⸩

def l33 : Program := ⸨prog|
inst_lr_go_d__bs:
  movl %edi, %eax
  jmp inst_lr_go_d__bw⸩

def l34 : Program := ⸨prog|
inst_lr_go_d__bl:
  callq inst_lr_lc
  jmp inst_lr_go_d__bw⸩

def l35 : Program := ⸨prog|
inst_lr_go_d__proj:
  movl 12(%r15,%rbx,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_go_d__xn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_d__xl
  callq inst_lr_go⸩

def l36 : Program := ⸨prog|
inst_lr_go_d__xw:
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  movl %eax, %edx
  callq st_mk_proj
  addq $16, %rsp
  jmp inst_lr_go_d__out⸩

def l37 : Program := ⸨prog|
inst_lr_go_d__xn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_d__xs
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go_d__xr⸩

def l38 : Program := ⸨prog|
inst_lr_go_d__xv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_go_d__xw⸩

def l39 : Program := ⸨prog|
inst_lr_go_d__xr:
  callq inst_rev_go_n
  jmp inst_lr_go_d__xw⸩

def l40 : Program := ⸨prog|
inst_lr_go_d__xs:
  movl %edi, %eax
  jmp inst_lr_go_d__xw⸩

def l41 : Program := ⸨prog|
inst_lr_go_d__xl:
  callq inst_lr_lc
  jmp inst_lr_go_d__xw⸩

def l42 : Program := ⸨prog|
inst_lr_go_d__let:
  movl 8(%r15,%rbx,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_go_d__un
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_d__ul
  callq inst_lr_go⸩

def l43 : Program := ⸨prog|
inst_lr_go_d__uw:
  movl %eax, 0(%rsp)
  movl 12(%r15,%rbx,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_go_d__vn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_d__vl
  callq inst_lr_go⸩

def l44 : Program := ⸨prog|
inst_lr_go_d__vw:
  movl %eax, 4(%rsp)
  movl 24(%r15,%rbx,4), %edi
  addq $1, %rbp
  addq 3648(%r14), %r13
  testl $512, (%r15,%rdi,4)
  je inst_lr_go_d__wn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_d__wl
  callq inst_lr_go⸩

def l45 : Program := ⸨prog|
inst_lr_go_d__ww:
  subq 3648(%r14), %r13
  subq $1, %rbp
  movl 0(%rsp), %edi
  movl 4(%rsp), %esi
  movl %eax, %edx
  callq st_mk_let
  addq $16, %rsp
  jmp inst_lr_go_d__out⸩

def l46 : Program := ⸨prog|
inst_lr_go_d__un:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_d__us
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go_d__ur⸩

def l47 : Program := ⸨prog|
inst_lr_go_d__uv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_go_d__uw⸩

def l48 : Program := ⸨prog|
inst_lr_go_d__ur:
  callq inst_rev_go_n
  jmp inst_lr_go_d__uw⸩

def l49 : Program := ⸨prog|
inst_lr_go_d__us:
  movl %edi, %eax
  jmp inst_lr_go_d__uw⸩

def l50 : Program := ⸨prog|
inst_lr_go_d__ul:
  callq inst_lr_lc
  jmp inst_lr_go_d__uw⸩

def l51 : Program := ⸨prog|
inst_lr_go_d__vn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_d__vs
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go_d__vr⸩

def l52 : Program := ⸨prog|
inst_lr_go_d__vv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_go_d__vw⸩

def l53 : Program := ⸨prog|
inst_lr_go_d__vr:
  callq inst_rev_go_n
  jmp inst_lr_go_d__vw⸩

def l54 : Program := ⸨prog|
inst_lr_go_d__vs:
  movl %edi, %eax
  jmp inst_lr_go_d__vw⸩

def l55 : Program := ⸨prog|
inst_lr_go_d__vl:
  callq inst_lr_lc
  jmp inst_lr_go_d__vw⸩

def l56 : Program := ⸨prog|
inst_lr_go_d__wn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_d__ws
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go_d__wr⸩

def l57 : Program := ⸨prog|
inst_lr_go_d__wv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_go_d__ww⸩

def l58 : Program := ⸨prog|
inst_lr_go_d__wr:
  callq inst_rev_go_n
  jmp inst_lr_go_d__ww⸩

def l59 : Program := ⸨prog|
inst_lr_go_d__ws:
  movl %edi, %eax
  jmp inst_lr_go_d__ww⸩

def l60 : Program := ⸨prog|
inst_lr_go_d__wl:
  callq inst_lr_lc
  jmp inst_lr_go_d__ww⸩

def code_inst_lr_go_d : Program :=
  l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++ l11 ++ l12 ++ l13 ++ l14 ++ l15 ++ l16 ++ l17 ++ l18 ++ l19 ++ l20 ++ l21 ++
  l22 ++ l23 ++ l24 ++ l25 ++ l26 ++ l27 ++ l28 ++ l29 ++ l30 ++ l31 ++ l32 ++ l33 ++ l34 ++ l35 ++ l36 ++ l37 ++ l38 ++ l39 ++ l40 ++ l41 ++ l42 ++
  l43 ++ l44 ++ l45 ++ l46 ++ l47 ++ l48 ++ l49 ++ l50 ++ l51 ++ l52 ++ l53 ++ l54 ++ l55 ++ l56 ++ l57 ++ l58 ++ l59 ++ l60

def pt0 : Program := ⸨prog|
wk_point:
  movq %rsp, %r8
  testl $1920, %r8d
  je wk_point__keep
  retq⸩

def pt1 : Program := ⸨prog|
wk_point__keep:
  pushq %rax
  movl $1, %ecx
  callq wk_look
  testl %eax, %eax
  jne wk_point__have
  cmpq $1, %rcx
  je wk_point__have
  popq %rax
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  retq⸩

def pt2 : Program := ⸨prog|
wk_point__have:
  popq %rax
  retq⸩

def code_wk_point : Program :=
  pt0 ++ pt1 ++ pt2

def as0 : Program := ⸨prog|
wk_ask:
  movabsq $-2960836687050146413, %r8
  imulq %rdx, %r8
  movl 3900(%r14), %r10d
  pushq %rcx
  pushq %rdi
  movabsq $7248805888, %r11
  addq %r14, %r11
  movq %r8, %rdi
  shrq $48, %rdi
  leaq -134744064(%r11,%rdi,8), %rdi
  movl $46, %ecx
  movl 3904(%r14), %esi
  cmpl %esi, 4(%rdi)
  jne wk_ask__none⸩

def as1 : Program := ⸨prog|
wk_ask__at:
  movl (%rdi), %eax
  andl $8388607, %eax
  je wk_ask__none
  shlq $4, %rax
  cmpq %rdx, (%r11,%rax)
  jne wk_ask__down
  cmpl %r10d, 12(%r11,%rax)
  je wk_ask__found⸩

def as2 : Program := ⸨prog|
wk_ask__down:
  testl %ecx, %ecx
  js wk_ask__none
  movq %r8, %r9
  shrq %cl, %r9
  andl $3, %r9d
  leaq (%rax,%r9,4), %r9
  leaq -134219776(%r11,%r9), %rdi
  subl $2, %ecx
  jmp wk_ask__at⸩

def as3 : Program := ⸨prog|
wk_ask__found:
  movl 8(%r11,%rax), %eax
  popq %rdi
  popq %rcx
  retq⸩

def as4 : Program := ⸨prog|
wk_ask__none:
  popq %rdi
  popq %rcx
  xorl %eax, %eax
  retq⸩

def code_wk_ask : Program :=
  as0 ++ as1 ++ as2 ++ as3 ++ as4

def code_walk_deep : Program :=
  code_wk_entry ++ (code_wk_walk_n ++ (code_wk_walk_l ++ (code_inst_rev_go_d ++ (code_inst_lr_go_d ++ (code_wk_point ++ (code_wk_ask))))))

structure Placed [X86WP.XHost] (ken kwn kwl kd kl kpt kas : Nat) : Prop where
  entry : X86WP.XInfixAt code_wk_entry ken
  walkN : X86WP.XInfixAt code_wk_walk_n kwn
  walkL : X86WP.XInfixAt code_wk_walk_l kwl
  goD : X86WP.XInfixAt code_inst_rev_go_d kd
  lrD : X86WP.XInfixAt code_inst_lr_go_d kl
  point : X86WP.XInfixAt code_wk_point kpt
  ask : X86WP.XInfixAt code_wk_ask kas

theorem placed [X86WP.XHost] {k : Nat} (hk : X86WP.XInfixAt code_walk_deep k) : ∃ ken kwn kwl kd kl kpt kas, Placed ken kwn kwl kd kl kpt kas := by
  have h1 := hk.append_right
  have h2 := h1.append_right
  have h3 := h2.append_right
  have h4 := h3.append_right
  have h5 := h4.append_right
  exact ⟨_, _, _, _, _, _, _, hk.append_left, h1.append_left, h2.append_left, h3.append_left, h4.append_left, h5.append_left, h5.append_right⟩

end ConLecheX86.F2.Prove.Walk.WkDeepCode
