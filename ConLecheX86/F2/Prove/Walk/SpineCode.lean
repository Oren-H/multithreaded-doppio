import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.SpineCode

def q0 : Program := ⸨prog|
inst_rev_go_q:
  cmpb $5, 0(%r15,%rdi,4)
  jne inst_rev_go_n
  cmpb $240, 1(%r15,%rdi,4)
  jb inst_rev_go_r
  cmpq 96(%r14), %rsp
  jb inst_rev_go_n
  pushq %rbx
  movq %rdi, %rbx
  movl 4(%r15,%rdi,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_q__app_fc
  callq inst_rev_go_n⸩

def q1 : Program := ⸨prog|
inst_rev_go_q__app_fw:
  movl 8(%r15,%rbx,4), %edi
  movl %eax, %ebx
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_q__app_ac
  cmpb $1, 0(%r15,%rdi,4)
  je inst_rev_go_q__app_av
  callq inst_rev_go_n⸩

def q2 : Program := ⸨prog|
inst_rev_go_q__app_a:
  imulq $1073741824, %rax, %rcx
  cmpl %ebx, %eax
  cmovbl %ebx, %eax
  leaq (%rbx,%rcx,4), %r9
  leaq 3(%rax), %rax
  cmpq 72(%r14), %rax
  je inst_rev_go_q__nnew
  cmpq %r9, 4(%r15,%rax,4)
  je inst_rev_go_q__nbeh⸩

def q3 : Program := ⸨prog|
inst_rev_go_q__ntab:
  movabsq $21474836484, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8
  movl (%r8,%rdx,4), %eax
  cmpq %r9, 4(%r15,%rax,4)
  je inst_rev_go_q__out
  callq st_mk_app_swk⸩

def q4 : Program := ⸨prog|
inst_rev_go_q__out:
  popq %rbx
  retq⸩

def q5 : Program := ⸨prog|
inst_rev_go_q__nbeh:
  cmpb $5, -12(%r15,%rax,4)
  jne inst_rev_go_q__nbeho⸩

def q6 : Program := ⸨prog|
inst_rev_go_q__nbehk:
  cmpb $5, 0(%r15,%rax,4)
  jne inst_rev_go_q__ntab
  popq %rbx
  retq
  retq⸩

def q7 : Program := ⸨prog|
inst_rev_go_q__nbeho:
  movzbl -12(%r15,%rax,4), %ecx
  subl $6, %ecx
  cmpl $1, %ecx
  ja inst_rev_go_q__ntab
  jmp inst_rev_go_q__nbehk⸩

def q8 : Program := ⸨prog|
inst_rev_go_q__nnew:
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
  retq
  retq
  retq⸩

def q9 : Program := ⸨prog|
inst_rev_go_q__app_fc:
  xchgq %rbx, %rdi
  movl 8(%r15,%rdi,4), %edi
  cmpb $1, 0(%r15,%rdi,4)
  je inst_rev_go_q__app_av
  callq inst_rev_go_n
  jmp inst_rev_go_q__app_a⸩

def q10 : Program := ⸨prog|
inst_rev_go_q__app_ac:
  movl %edi, %eax
  jmp inst_rev_go_q__app_a⸩

def q11 : Program := ⸨prog|
inst_rev_go_q__app_av:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_rev_go_q__app_a⸩

def code_inst_rev_go_q : Program :=
  q0 ++ q1 ++ q2 ++ q3 ++ q4 ++ q5 ++ q6 ++ q7 ++ q8 ++ q9 ++ q10 ++ q11

def r0 : Program := ⸨prog|
inst_rev_go_r:
  cmpb $5, 0(%r15,%rdi,4)
  jne inst_rev_go_b
  pushq %rbx
  movq %rdi, %rbx
  movl 4(%r15,%rdi,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_r__app_fc
  callq inst_rev_go_b⸩

def r1 : Program := ⸨prog|
inst_rev_go_r__app_fw:
  movl 8(%r15,%rbx,4), %edi
  movl %eax, %ebx
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_go_r__app_ac
  cmpb $1, 0(%r15,%rdi,4)
  jne inst_rev_go_r__app_call⸩

def r2 : Program := ⸨prog|
inst_rev_go_r__app_av:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax⸩

def r3 : Program := ⸨prog|
inst_rev_go_r__app_a:
  imulq $1073741824, %rax, %rcx
  cmpl %ebx, %eax
  cmovbl %ebx, %eax
  leaq (%rbx,%rcx,4), %r9
  leaq 3(%rax), %rax
  cmpq 72(%r14), %rax
  je inst_rev_go_r__nnew
  cmpq %r9, 4(%r15,%rax,4)
  je inst_rev_go_r__nbeh⸩

def r4 : Program := ⸨prog|
inst_rev_go_r__ntab:
  movabsq $21474836484, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8
  movl (%r8,%rdx,4), %eax
  cmpq %r9, 4(%r15,%rax,4)
  je inst_rev_go_r__out
  callq st_mk_app_swk⸩

def r5 : Program := ⸨prog|
inst_rev_go_r__out:
  popq %rbx
  retq⸩

def r6 : Program := ⸨prog|
inst_rev_go_r__nbeh:
  cmpb $5, -12(%r15,%rax,4)
  jne inst_rev_go_r__nbeho⸩

def r7 : Program := ⸨prog|
inst_rev_go_r__nbehk:
  cmpb $5, 0(%r15,%rax,4)
  jne inst_rev_go_r__ntab
  popq %rbx
  retq
  retq⸩

def r8 : Program := ⸨prog|
inst_rev_go_r__nbeho:
  movzbl -12(%r15,%rax,4), %ecx
  subl $6, %ecx
  cmpl $1, %ecx
  ja inst_rev_go_r__ntab
  jmp inst_rev_go_r__nbehk⸩

def r9 : Program := ⸨prog|
inst_rev_go_r__nnew:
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
  retq
  retq
  retq⸩

def r10 : Program := ⸨prog|
inst_rev_go_r__app_fc:
  xchgq %rbx, %rdi
  movl 8(%r15,%rdi,4), %edi
  cmpb $1, 0(%r15,%rdi,4)
  je inst_rev_go_r__app_av⸩

def r11 : Program := ⸨prog|
inst_rev_go_r__app_call:
  callq inst_rev_go_b
  jmp inst_rev_go_r__app_a⸩

def r12 : Program := ⸨prog|
inst_rev_go_r__app_ac:
  movl %edi, %eax
  jmp inst_rev_go_r__app_a⸩

def code_inst_rev_go_r : Program :=
  r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ r6 ++ r7 ++ r8 ++ r9 ++ r10 ++ r11 ++ r12

def t0 : Program := ⸨prog|
inst_lr_go_t:
  cmpb $5, 0(%r15,%rdi,4)
  jne inst_lr_go
  cmpb $240, 1(%r15,%rdi,4)
  jb inst_lr_go_s
  cmpq 96(%r14), %rsp
  jb inst_lr_go
  pushq %rbx
  movq %rdi, %rbx
  movl 4(%r15,%rdi,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_go_t__fn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_t__fl
  callq inst_lr_go⸩

def t1 : Program := ⸨prog|
inst_lr_go_t__fw:
  movl 8(%r15,%rbx,4), %edi
  movl %eax, %ebx
  testl $512, (%r15,%rdi,4)
  je inst_lr_go_t__an
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_t__al
  callq inst_lr_go⸩

def t2 : Program := ⸨prog|
inst_lr_go_t__app:
  imulq $1073741824, %rax, %rcx
  cmpl %ebx, %eax
  cmovbl %ebx, %eax
  leaq (%rbx,%rcx,4), %r9
  leaq 3(%rax), %rax
  cmpq 72(%r14), %rax
  je inst_lr_go_t__nnew
  cmpq %r9, 4(%r15,%rax,4)
  je inst_lr_go_t__nbeh⸩

def t3 : Program := ⸨prog|
inst_lr_go_t__ntab:
  movabsq $21474836484, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8
  movl (%r8,%rdx,4), %eax
  cmpq %r9, 4(%r15,%rax,4)
  je inst_lr_go_t__out
  callq st_mk_app_swk⸩

def t4 : Program := ⸨prog|
inst_lr_go_t__out:
  popq %rbx
  retq⸩

def t5 : Program := ⸨prog|
inst_lr_go_t__fn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_t__fs
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go_t__fr⸩

def t6 : Program := ⸨prog|
inst_lr_go_t__fv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_go_t__fw⸩

def t7 : Program := ⸨prog|
inst_lr_go_t__fr:
  callq inst_rev_go_n
  jmp inst_lr_go_t__fw⸩

def t8 : Program := ⸨prog|
inst_lr_go_t__fs:
  movl %edi, %eax
  jmp inst_lr_go_t__fw⸩

def t9 : Program := ⸨prog|
inst_lr_go_t__fl:
  callq inst_lr_lc
  jmp inst_lr_go_t__fw⸩

def t10 : Program := ⸨prog|
inst_lr_go_t__an:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_t__as
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go_t__ar⸩

def t11 : Program := ⸨prog|
inst_lr_go_t__av:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_go_t__app⸩

def t12 : Program := ⸨prog|
inst_lr_go_t__ar:
  callq inst_rev_go_n
  jmp inst_lr_go_t__app⸩

def t13 : Program := ⸨prog|
inst_lr_go_t__as:
  movl %edi, %eax
  jmp inst_lr_go_t__app⸩

def t14 : Program := ⸨prog|
inst_lr_go_t__al:
  callq inst_lr_lc
  jmp inst_lr_go_t__app⸩

def t15 : Program := ⸨prog|
inst_lr_go_t__nbeh:
  cmpb $5, -12(%r15,%rax,4)
  jne inst_lr_go_t__nbeho⸩

def t16 : Program := ⸨prog|
inst_lr_go_t__nbehk:
  cmpb $5, 0(%r15,%rax,4)
  jne inst_lr_go_t__ntab
  popq %rbx
  retq
  retq⸩

def t17 : Program := ⸨prog|
inst_lr_go_t__nbeho:
  movzbl -12(%r15,%rax,4), %ecx
  subl $6, %ecx
  cmpl $1, %ecx
  ja inst_lr_go_t__ntab
  jmp inst_lr_go_t__nbehk⸩

def t18 : Program := ⸨prog|
inst_lr_go_t__nnew:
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
  retq
  retq⸩

def code_inst_lr_go_t : Program :=
  t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18

def s0 : Program := ⸨prog|
inst_lr_go_s:
  cmpb $5, 0(%r15,%rdi,4)
  jne inst_lr_go_b
  pushq %rbx
  movq %rdi, %rbx
  movl 4(%r15,%rdi,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_go_s__fn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_s__fl
  callq inst_lr_go_b⸩

def s1 : Program := ⸨prog|
inst_lr_go_s__fw:
  movl 8(%r15,%rbx,4), %edi
  movl %eax, %ebx
  testl $512, (%r15,%rdi,4)
  jne inst_lr_go_s__ap⸩

def s2 : Program := ⸨prog|
inst_lr_go_s__an:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_s__as
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go_s__ar⸩

def s3 : Program := ⸨prog|
inst_lr_go_s__av:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax⸩

def s4 : Program := ⸨prog|
inst_lr_go_s__app:
  imulq $1073741824, %rax, %rcx
  cmpl %ebx, %eax
  cmovbl %ebx, %eax
  leaq (%rbx,%rcx,4), %r9
  leaq 3(%rax), %rax
  cmpq 72(%r14), %rax
  je inst_lr_go_s__nnew
  cmpq %r9, 4(%r15,%rax,4)
  je inst_lr_go_s__nbeh⸩

def s5 : Program := ⸨prog|
inst_lr_go_s__ntab:
  movabsq $21474836484, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8
  movl (%r8,%rdx,4), %eax
  cmpq %r9, 4(%r15,%rax,4)
  je inst_lr_go_s__out
  callq st_mk_app_swk⸩

def s6 : Program := ⸨prog|
inst_lr_go_s__out:
  popq %rbx
  retq⸩

def s7 : Program := ⸨prog|
inst_lr_go_s__ar:
  callq inst_rev_go_b
  jmp inst_lr_go_s__app⸩

def s8 : Program := ⸨prog|
inst_lr_go_s__fn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_s__fs
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go_s__fr⸩

def s9 : Program := ⸨prog|
inst_lr_go_s__fv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_go_s__fw⸩

def s10 : Program := ⸨prog|
inst_lr_go_s__fr:
  callq inst_rev_go_b
  jmp inst_lr_go_s__fw⸩

def s11 : Program := ⸨prog|
inst_lr_go_s__fs:
  movl %edi, %eax
  jmp inst_lr_go_s__fw⸩

def s12 : Program := ⸨prog|
inst_lr_go_s__fl:
  callq inst_lr_lc
  jmp inst_lr_go_s__fw⸩

def s13 : Program := ⸨prog|
inst_lr_go_s__ap:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_s__al
  callq inst_lr_go_b
  jmp inst_lr_go_s__app⸩

def s14 : Program := ⸨prog|
inst_lr_go_s__as:
  movl %edi, %eax
  jmp inst_lr_go_s__app⸩

def s15 : Program := ⸨prog|
inst_lr_go_s__al:
  callq inst_lr_lc
  jmp inst_lr_go_s__app⸩

def s16 : Program := ⸨prog|
inst_lr_go_s__nbeh:
  cmpb $5, -12(%r15,%rax,4)
  jne inst_lr_go_s__nbeho⸩

def s17 : Program := ⸨prog|
inst_lr_go_s__nbehk:
  cmpb $5, 0(%r15,%rax,4)
  jne inst_lr_go_s__ntab
  popq %rbx
  retq
  retq⸩

def s18 : Program := ⸨prog|
inst_lr_go_s__nbeho:
  movzbl -12(%r15,%rax,4), %ecx
  subl $6, %ecx
  cmpl $1, %ecx
  ja inst_lr_go_s__ntab
  jmp inst_lr_go_s__nbehk⸩

def s19 : Program := ⸨prog|
inst_lr_go_s__nnew:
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
  retq
  retq⸩

def code_inst_lr_go_s : Program :=
  s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ s8 ++ s9 ++ s10 ++ s11 ++ s12 ++ s13 ++ s14 ++ s15 ++ s16 ++ s17 ++ s18 ++ s19

def code_inst_rev_q : Program :=
  code_inst_rev_go_q ++ code_inst_rev_go_r ++ code_inst_lr_go_t ++ code_inst_lr_go_s

end ConLecheX86.F2.Prove.Walk.SpineCode
