import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.LrBWasCode

def g0 : Program := ⸨prog|
inst_lr_was_b:
  leaq (%r13,%rdi), %rdx
  movq %rbp, %rcx
  shlq $32, %rcx
  addq %rdi, %rcx
  imulq $-1640531535, %rcx, %rcx
  shrq $29, %rcx
  andl $262142, %ecx
  cmpq %rdx, 278921216(%r14,%rcx,8)
  jne inst_lr_was_b__miss
  movl 278921224(%r14,%rcx,8), %eax
  retq⸩

def g1 : Program := ⸨prog|
inst_lr_was_b__miss:
  pushq %rdx
  pushq %rcx
  pushq %rbx
  movq %rdi, %rbx
  cmpb $5, (%r15,%rdi,4)
  jne inst_lr_was_b__notapp
  movl 4(%r15,%rdi,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_was_b__fn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_was_b__fl
  callq inst_lr_was_b⸩

def g2 : Program := ⸨prog|
inst_lr_was_b__fw:
  movl 8(%r15,%rbx,4), %edi
  movl %eax, %ebx
  testl $512, (%r15,%rdi,4)
  jne inst_lr_was_b__ap⸩

def g11 : Program := ⸨prog|
inst_lr_was_b__an:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_was_b__as
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_was_b__ar⸩

def g12 : Program := ⸨prog|
inst_lr_was_b__av:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax⸩

def g3 : Program := ⸨prog|
inst_lr_was_b__app:
  imulq $1073741824, %rax, %rcx
  cmpl %ebx, %eax
  cmovbl %ebx, %eax
  leaq (%rbx,%rcx,4), %r9
  leaq 3(%rax), %rax
  cmpq 72(%r14), %rax
  je inst_lr_was_b__nnew
  cmpq %r9, 4(%r15,%rax,4)
  je inst_lr_was_b__nbeh⸩

def g4 : Program := ⸨prog|
inst_lr_was_b__ntab:
  movabsq $21474836484, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8
  movl (%r8,%rdx,4), %eax
  cmpq %r9, 4(%r15,%rax,4)
  je inst_lr_was_b__out
  callq st_mk_app_swk⸩

def g5 : Program := ⸨prog|
inst_lr_was_b__out:
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  retq⸩

def g13 : Program := ⸨prog|
inst_lr_was_b__ar:
  callq inst_rev_was_b
  jmp inst_lr_was_b__app⸩

def g6 : Program := ⸨prog|
inst_lr_was_b__fn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_was_b__fs
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_was_b__fr⸩

def g7 : Program := ⸨prog|
inst_lr_was_b__fv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_was_b__fw⸩

def g8 : Program := ⸨prog|
inst_lr_was_b__fr:
  callq inst_rev_was_b
  jmp inst_lr_was_b__fw⸩

def g9 : Program := ⸨prog|
inst_lr_was_b__fs:
  movl %edi, %eax
  jmp inst_lr_was_b__fw⸩

def g10 : Program := ⸨prog|
inst_lr_was_b__fl:
  callq inst_lr_lc
  jmp inst_lr_was_b__fw⸩

def g12a : Program := ⸨prog|
inst_lr_was_b__ap:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_was_b__al
  callq inst_lr_was_b
  jmp inst_lr_was_b__app⸩

def g14 : Program := ⸨prog|
inst_lr_was_b__as:
  movl %edi, %eax
  jmp inst_lr_was_b__app⸩

def g15 : Program := ⸨prog|
inst_lr_was_b__al:
  callq inst_lr_lc
  jmp inst_lr_was_b__app⸩

def g16 : Program := ⸨prog|
inst_lr_was_b__nbeh:
  cmpb $5, -12(%r15,%rax,4)
  jne inst_lr_was_b__nbeho⸩

def g16k : Program := ⸨prog|
inst_lr_was_b__nbehk:
  cmpb $5, 0(%r15,%rax,4)
  jne inst_lr_was_b__ntab
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  retq
  retq⸩

def g16o : Program := ⸨prog|
inst_lr_was_b__nbeho:
  movzbl -12(%r15,%rax,4), %ecx
  subl $6, %ecx
  cmpl $1, %ecx
  ja inst_lr_was_b__ntab
  jmp inst_lr_was_b__nbehk⸩

def g17 : Program := ⸨prog|
inst_lr_was_b__nnew:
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
  retq
  retq⸩

def g18 : Program := ⸨prog|
inst_lr_was_b__notapp:
  subq $16, %rsp
  movzbl (%r15,%rbx,4), %eax
  cmpl $11, %eax
  je inst_lr_was_b__proj
  cmpq $65534, %rbp
  jae cl_exhausted
  cmpl $8, %eax
  je inst_lr_was_b__let
  movl 4(%r15,%rbx,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_was_b__tn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_was_b__tl
  callq inst_lr_was_b⸩

def g19 : Program := ⸨prog|
inst_lr_was_b__tw:
  movl %eax, 0(%rsp)
  movl 8(%r15,%rbx,4), %edi
  addq $1, %rbp
  addq 3648(%r14), %r13
  testl $512, (%r15,%rdi,4)
  je inst_lr_was_b__bn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_was_b__bl
  callq inst_lr_was_b⸩

def g20 : Program := ⸨prog|
inst_lr_was_b__bw:
  subq 3648(%r14), %r13
  subq $1, %rbp
  movl 0(%rsp), %edi
  movl %eax, %esi
  cmpb $6, (%r15,%rbx,4)
  jne inst_lr_was_b__pi
  callq st_mk_lam
  addq $16, %rsp
  jmp inst_lr_was_b__out⸩

def g21 : Program := ⸨prog|
inst_lr_was_b__pi:
  callq st_mk_pi
  addq $16, %rsp
  jmp inst_lr_was_b__out⸩

def g22 : Program := ⸨prog|
inst_lr_was_b__tn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_was_b__ts
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_was_b__tr⸩

def g23 : Program := ⸨prog|
inst_lr_was_b__tv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_was_b__tw⸩

def g24 : Program := ⸨prog|
inst_lr_was_b__tr:
  callq inst_rev_was_b
  jmp inst_lr_was_b__tw⸩

def g25 : Program := ⸨prog|
inst_lr_was_b__ts:
  movl %edi, %eax
  jmp inst_lr_was_b__tw⸩

def g26 : Program := ⸨prog|
inst_lr_was_b__tl:
  callq inst_lr_lc
  jmp inst_lr_was_b__tw⸩

def g27 : Program := ⸨prog|
inst_lr_was_b__bn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_was_b__bs
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_was_b__br⸩

def g28 : Program := ⸨prog|
inst_lr_was_b__bv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_was_b__bw⸩

def g29 : Program := ⸨prog|
inst_lr_was_b__br:
  callq inst_rev_was_b
  jmp inst_lr_was_b__bw⸩

def g30 : Program := ⸨prog|
inst_lr_was_b__bs:
  movl %edi, %eax
  jmp inst_lr_was_b__bw⸩

def g31 : Program := ⸨prog|
inst_lr_was_b__bl:
  callq inst_lr_lc
  jmp inst_lr_was_b__bw⸩

def g32 : Program := ⸨prog|
inst_lr_was_b__proj:
  movl 12(%r15,%rbx,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_was_b__xn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_was_b__xl
  callq inst_lr_was_b⸩

def g33 : Program := ⸨prog|
inst_lr_was_b__xw:
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  movl %eax, %edx
  callq st_mk_proj
  addq $16, %rsp
  jmp inst_lr_was_b__out⸩

def g34 : Program := ⸨prog|
inst_lr_was_b__xn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_was_b__xs
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_was_b__xr⸩

def g35 : Program := ⸨prog|
inst_lr_was_b__xv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_was_b__xw⸩

def g36 : Program := ⸨prog|
inst_lr_was_b__xr:
  callq inst_rev_was_b
  jmp inst_lr_was_b__xw⸩

def g37 : Program := ⸨prog|
inst_lr_was_b__xs:
  movl %edi, %eax
  jmp inst_lr_was_b__xw⸩

def g38 : Program := ⸨prog|
inst_lr_was_b__xl:
  callq inst_lr_lc
  jmp inst_lr_was_b__xw⸩

def g39 : Program := ⸨prog|
inst_lr_was_b__let:
  movl 8(%r15,%rbx,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_was_b__un
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_was_b__ul
  callq inst_lr_was_b⸩

def g40 : Program := ⸨prog|
inst_lr_was_b__uw:
  movl %eax, 0(%rsp)
  movl 12(%r15,%rbx,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_was_b__vn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_was_b__vl
  callq inst_lr_was_b⸩

def g41 : Program := ⸨prog|
inst_lr_was_b__vw:
  movl %eax, 4(%rsp)
  movl 24(%r15,%rbx,4), %edi
  addq $1, %rbp
  addq 3648(%r14), %r13
  testl $512, (%r15,%rdi,4)
  je inst_lr_was_b__wn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_was_b__wl
  callq inst_lr_was_b⸩

def g42 : Program := ⸨prog|
inst_lr_was_b__ww:
  subq 3648(%r14), %r13
  subq $1, %rbp
  movl 0(%rsp), %edi
  movl 4(%rsp), %esi
  movl %eax, %edx
  callq st_mk_let
  addq $16, %rsp
  jmp inst_lr_was_b__out⸩

def g43 : Program := ⸨prog|
inst_lr_was_b__un:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_was_b__us
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_was_b__ur⸩

def g44 : Program := ⸨prog|
inst_lr_was_b__uv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_was_b__uw⸩

def g45 : Program := ⸨prog|
inst_lr_was_b__ur:
  callq inst_rev_was_b
  jmp inst_lr_was_b__uw⸩

def g46 : Program := ⸨prog|
inst_lr_was_b__us:
  movl %edi, %eax
  jmp inst_lr_was_b__uw⸩

def g47 : Program := ⸨prog|
inst_lr_was_b__ul:
  callq inst_lr_lc
  jmp inst_lr_was_b__uw⸩

def g48 : Program := ⸨prog|
inst_lr_was_b__vn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_was_b__vs
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_was_b__vr⸩

def g49 : Program := ⸨prog|
inst_lr_was_b__vv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_was_b__vw⸩

def g50 : Program := ⸨prog|
inst_lr_was_b__vr:
  callq inst_rev_was_b
  jmp inst_lr_was_b__vw⸩

def g51 : Program := ⸨prog|
inst_lr_was_b__vs:
  movl %edi, %eax
  jmp inst_lr_was_b__vw⸩

def g52 : Program := ⸨prog|
inst_lr_was_b__vl:
  callq inst_lr_lc
  jmp inst_lr_was_b__vw⸩

def g53 : Program := ⸨prog|
inst_lr_was_b__wn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_was_b__ws
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_was_b__wr⸩

def g54 : Program := ⸨prog|
inst_lr_was_b__wv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_was_b__ww⸩

def g55 : Program := ⸨prog|
inst_lr_was_b__wr:
  callq inst_rev_was_b
  jmp inst_lr_was_b__ww⸩

def g56 : Program := ⸨prog|
inst_lr_was_b__ws:
  movl %edi, %eax
  jmp inst_lr_was_b__ww⸩

def g57 : Program := ⸨prog|
inst_lr_was_b__wl:
  callq inst_lr_lc
  jmp inst_lr_was_b__ww
  retq
  retq
  retq
  movl $0, %eax
  retq
  retq
  retq⸩

def code_inst_lr_was_b : Program :=
  g0 ++ g1 ++ g2 ++ g11 ++ g12 ++ g3 ++ g4 ++ g5 ++ g13 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g12a ++ g14 ++ g15 ++ g16 ++ g16k ++ g16o ++ g17 ++ g18 ++
  g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39 ++
  g40 ++ g41 ++ g42 ++ g43 ++ g44 ++ g45 ++ g46 ++ g47 ++ g48 ++ g49 ++ g50 ++ g51 ++ g52 ++ g53 ++ g54 ++ g55 ++ g56 ++ g57

end ConLecheX86.F2.Prove.Walk.LrBWasCode
