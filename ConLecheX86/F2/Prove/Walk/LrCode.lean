import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.LrCode

/-- `inst_lr_lc:` (16 instructions). -/
def c0 : Program := ⸨prog|
inst_lr_lc:
  cmpq $0, 0(%r12)
  je inst_lr_lc__new
  movq 16(%r12), %rdx
  xorq %rdi, %rdx
  movabsq $11400714819323198485, %rcx
  imulq %rdx, %rcx
  shrq $32, %rcx
  andq $16777200, %rcx
  addq 3632(%r14), %rcx
  cmpq %rdx, 0(%rcx)
  jne inst_lr_lc__gx
  movl 0(%r12), %eax
  cmpl %eax, 8(%rcx)
  jne inst_lr_lc__gx
  movl 12(%rcx), %eax
  retq⸩

/-- `inst_lr_lc__new:` (6 instructions). -/
def c1 : Program := ⸨prog|
inst_lr_lc__new:
  movq 24(%r12), %rsi
  subq $8, %rsp
  callq wm_lv
  addq $8, %rsp
  movl 532(%r14), %r13d
  retq⸩

/-- `inst_lr_lc__gx:` (11 instructions). -/
def c2 : Program := ⸨prog|
inst_lr_lc__gx:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq 0(%r12), %rbx
  movq 8(%r12), %rbp
  movq 16(%r12), %r12
  callq inst_lparams_gx
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `inst_lr_lc`. -/
def code_inst_lr_lc : Program :=
  c0 ++ c1 ++ c2

/-- `inst_lr_go:` (13 instructions). -/
def g0 : Program := ⸨prog|
inst_lr_go:
  movq 3840(%r14), %rdx
  orq %rdi, %rdx
  movabsq $11400714819323198485, %rcx
  imulq %rdx, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq 928(%r14), %rcx
  cmpq %rdx, 0(%rcx)
  jne inst_lr_go__miss
  cmpl %r13d, 8(%rcx)
  jne inst_lr_go__miss
  movl 12(%rcx), %eax
  retq⸩

/-- `inst_lr_go__miss:` (14 instructions). -/
def g1 : Program := ⸨prog|
inst_lr_go__miss:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rdx
  pushq %rcx
  pushq %rbx
  movq %rdi, %rbx
  cmpb $5, (%r15,%rdi,4)
  jne inst_lr_go__notapp
  movl 4(%r15,%rdi,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_go__fn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go__fl
  callq inst_lr_go⸩

/-- `inst_lr_go__fw:` (7 instructions). -/
def g2 : Program := ⸨prog|
inst_lr_go__fw:
  movl 8(%r15,%rbx,4), %edi
  movl %eax, %ebx
  testl $512, (%r15,%rdi,4)
  je inst_lr_go__an
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go__al
  callq inst_lr_go⸩

/-- `inst_lr_go__app:` (10 instructions). -/
def g3 : Program := ⸨prog|
inst_lr_go__app:
  movl %eax, %ecx
  cmpl %ebx, %ecx
  cmovbl %ebx, %ecx
  shlq $32, %rax
  leaq (%rax,%rbx), %r9
  leaq 3(%rcx), %rcx
  cmpq 72(%r14), %rcx
  je inst_lr_go__nnew
  cmpq %r9, 4(%r15,%rcx,4)
  je inst_lr_go__nbeh⸩

/-- `inst_lr_go__ntab:` (8 instructions). -/
def g4 : Program := ⸨prog|
inst_lr_go__ntab:
  movabsq $11400714819323198485, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8
  movl (%r8,%rdx,4), %eax
  cmpq %r9, 4(%r15,%rax,4)
  je inst_lr_go__out
  callq st_mk_app_swk⸩

/-- `inst_lr_go__out:` (7 instructions). -/
def g5 : Program := ⸨prog|
inst_lr_go__out:
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 0(%rcx)
  movl %r13d, 8(%rcx)
  movl %eax, 12(%rcx)
  retq⸩

/-- `inst_lr_go__fn:` (4 instructions). -/
def g6 : Program := ⸨prog|
inst_lr_go__fn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go__fs
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go__fr⸩

/-- `inst_lr_go__fv:` (10 instructions). -/
def g7 : Program := ⸨prog|
inst_lr_go__fv:
  movq 8(%r15,%rdi,4), %rcx
  subq %rbp, %rcx
  cmpq 456(%r14), %rcx
  jae inst_lr_go__fr
  movq 448(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %eax
  je inst_lr_go__fw
  cmpw %bp, 2(%r15,%rax,4)
  jbe inst_lr_go__fw⸩

/-- `inst_lr_go__fr:` (2 instructions). -/
def g8 : Program := ⸨prog|
inst_lr_go__fr:
  callq inst_rev_go_m
  jmp inst_lr_go__fw⸩

/-- `inst_lr_go__fs:` (2 instructions). -/
def g9 : Program := ⸨prog|
inst_lr_go__fs:
  movl %edi, %eax
  jmp inst_lr_go__fw⸩

/-- `inst_lr_go__fl:` (2 instructions). -/
def g10 : Program := ⸨prog|
inst_lr_go__fl:
  callq inst_lr_lc
  jmp inst_lr_go__fw⸩

/-- `inst_lr_go__an:` (4 instructions). -/
def g11 : Program := ⸨prog|
inst_lr_go__an:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go__as
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go__ar⸩

/-- `inst_lr_go__av:` (10 instructions). -/
def g12 : Program := ⸨prog|
inst_lr_go__av:
  movq 8(%r15,%rdi,4), %rcx
  subq %rbp, %rcx
  cmpq 456(%r14), %rcx
  jae inst_lr_go__ar
  movq 448(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %eax
  je inst_lr_go__app
  cmpw %bp, 2(%r15,%rax,4)
  jbe inst_lr_go__app⸩

/-- `inst_lr_go__ar:` (2 instructions). -/
def g13 : Program := ⸨prog|
inst_lr_go__ar:
  callq inst_rev_go_m
  jmp inst_lr_go__app⸩

/-- `inst_lr_go__as:` (2 instructions). -/
def g14 : Program := ⸨prog|
inst_lr_go__as:
  movl %edi, %eax
  jmp inst_lr_go__app⸩

/-- `inst_lr_go__al:` (2 instructions). -/
def g15 : Program := ⸨prog|
inst_lr_go__al:
  callq inst_lr_lc
  jmp inst_lr_go__app⸩

/-- `inst_lr_go__nbeh:` (8 instructions). -/
def g16 : Program := ⸨prog|
inst_lr_go__nbeh:
  movzbl -12(%r15,%rcx,4), %eax
  subl $5, %eax
  cmpl $2, %eax
  ja inst_lr_go__ntab
  cmpb $5, (%r15,%rcx,4)
  jne inst_lr_go__ntab
  movl %ecx, %eax
  jmp inst_lr_go__out⸩

/-- `inst_lr_go__nnew:` (2 instructions). -/
def g17 : Program := ⸨prog|
inst_lr_go__nnew:
  callq st_mk_app_new
  jmp inst_lr_go__out⸩

/-- `inst_lr_go__notapp:` (14 instructions). -/
def g18 : Program := ⸨prog|
inst_lr_go__notapp:
  subq $16, %rsp
  movzbl (%r15,%rbx,4), %eax
  cmpl $11, %eax
  je inst_lr_go__proj
  cmpq $65534, %rbp
  jae inst_lr_go__edge
  cmpl $8, %eax
  je inst_lr_go__let
  movl 4(%r15,%rbx,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_go__tn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go__tl
  callq inst_lr_go⸩

/-- `inst_lr_go__tw:` (9 instructions). -/
def g19 : Program := ⸨prog|
inst_lr_go__tw:
  movl %eax, 0(%rsp)
  movl 8(%r15,%rbx,4), %edi
  addq $1, %rbp
  addl $1, 3844(%r14)
  testl $512, (%r15,%rdi,4)
  je inst_lr_go__bn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go__bl
  callq inst_lr_go⸩

/-- `inst_lr_go__bw:` (9 instructions). -/
def g20 : Program := ⸨prog|
inst_lr_go__bw:
  subl $1, 3844(%r14)
  subq $1, %rbp
  movl 0(%rsp), %edi
  movl %eax, %esi
  cmpb $6, (%r15,%rbx,4)
  jne inst_lr_go__pi
  callq st_mk_lam
  addq $16, %rsp
  jmp inst_lr_go__out⸩

/-- `inst_lr_go__pi:` (3 instructions). -/
def g21 : Program := ⸨prog|
inst_lr_go__pi:
  callq st_mk_pi
  addq $16, %rsp
  jmp inst_lr_go__out⸩

/-- `inst_lr_go__tn:` (4 instructions). -/
def g22 : Program := ⸨prog|
inst_lr_go__tn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go__ts
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go__tr⸩

/-- `inst_lr_go__tv:` (10 instructions). -/
def g23 : Program := ⸨prog|
inst_lr_go__tv:
  movq 8(%r15,%rdi,4), %rcx
  subq %rbp, %rcx
  cmpq 456(%r14), %rcx
  jae inst_lr_go__tr
  movq 448(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %eax
  je inst_lr_go__tw
  cmpw %bp, 2(%r15,%rax,4)
  jbe inst_lr_go__tw⸩

/-- `inst_lr_go__tr:` (2 instructions). -/
def g24 : Program := ⸨prog|
inst_lr_go__tr:
  callq inst_rev_go_m
  jmp inst_lr_go__tw⸩

/-- `inst_lr_go__ts:` (2 instructions). -/
def g25 : Program := ⸨prog|
inst_lr_go__ts:
  movl %edi, %eax
  jmp inst_lr_go__tw⸩

/-- `inst_lr_go__tl:` (2 instructions). -/
def g26 : Program := ⸨prog|
inst_lr_go__tl:
  callq inst_lr_lc
  jmp inst_lr_go__tw⸩

/-- `inst_lr_go__bn:` (4 instructions). -/
def g27 : Program := ⸨prog|
inst_lr_go__bn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go__bs
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go__br⸩

/-- `inst_lr_go__bv:` (10 instructions). -/
def g28 : Program := ⸨prog|
inst_lr_go__bv:
  movq 8(%r15,%rdi,4), %rcx
  subq %rbp, %rcx
  cmpq 456(%r14), %rcx
  jae inst_lr_go__br
  movq 448(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %eax
  je inst_lr_go__bw
  cmpw %bp, 2(%r15,%rax,4)
  jbe inst_lr_go__bw⸩

/-- `inst_lr_go__br:` (2 instructions). -/
def g29 : Program := ⸨prog|
inst_lr_go__br:
  callq inst_rev_go_m
  jmp inst_lr_go__bw⸩

/-- `inst_lr_go__bs:` (2 instructions). -/
def g30 : Program := ⸨prog|
inst_lr_go__bs:
  movl %edi, %eax
  jmp inst_lr_go__bw⸩

/-- `inst_lr_go__bl:` (2 instructions). -/
def g31 : Program := ⸨prog|
inst_lr_go__bl:
  callq inst_lr_lc
  jmp inst_lr_go__bw⸩

/-- `inst_lr_go__proj:` (6 instructions). -/
def g32 : Program := ⸨prog|
inst_lr_go__proj:
  movl 12(%r15,%rbx,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_go__xn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go__xl
  callq inst_lr_go⸩

/-- `inst_lr_go__xw:` (6 instructions). -/
def g33 : Program := ⸨prog|
inst_lr_go__xw:
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  movl %eax, %edx
  callq st_mk_proj
  addq $16, %rsp
  jmp inst_lr_go__out⸩

/-- `inst_lr_go__xn:` (4 instructions). -/
def g34 : Program := ⸨prog|
inst_lr_go__xn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go__xs
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go__xr⸩

/-- `inst_lr_go__xv:` (10 instructions). -/
def g35 : Program := ⸨prog|
inst_lr_go__xv:
  movq 8(%r15,%rdi,4), %rcx
  subq %rbp, %rcx
  cmpq 456(%r14), %rcx
  jae inst_lr_go__xr
  movq 448(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %eax
  je inst_lr_go__xw
  cmpw %bp, 2(%r15,%rax,4)
  jbe inst_lr_go__xw⸩

/-- `inst_lr_go__xr:` (2 instructions). -/
def g36 : Program := ⸨prog|
inst_lr_go__xr:
  callq inst_rev_go_m
  jmp inst_lr_go__xw⸩

/-- `inst_lr_go__xs:` (2 instructions). -/
def g37 : Program := ⸨prog|
inst_lr_go__xs:
  movl %edi, %eax
  jmp inst_lr_go__xw⸩

/-- `inst_lr_go__xl:` (2 instructions). -/
def g38 : Program := ⸨prog|
inst_lr_go__xl:
  callq inst_lr_lc
  jmp inst_lr_go__xw⸩

/-- `inst_lr_go__let:` (6 instructions). -/
def g39 : Program := ⸨prog|
inst_lr_go__let:
  movl 8(%r15,%rbx,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_go__un
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go__ul
  callq inst_lr_go⸩

/-- `inst_lr_go__uw:` (7 instructions). -/
def g40 : Program := ⸨prog|
inst_lr_go__uw:
  movl %eax, 0(%rsp)
  movl 12(%r15,%rbx,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_go__vn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go__vl
  callq inst_lr_go⸩

/-- `inst_lr_go__vw:` (9 instructions). -/
def g41 : Program := ⸨prog|
inst_lr_go__vw:
  movl %eax, 4(%rsp)
  movl 24(%r15,%rbx,4), %edi
  addq $1, %rbp
  addl $1, 3844(%r14)
  testl $512, (%r15,%rdi,4)
  je inst_lr_go__wn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go__wl
  callq inst_lr_go⸩

/-- `inst_lr_go__ww:` (8 instructions). -/
def g42 : Program := ⸨prog|
inst_lr_go__ww:
  subl $1, 3844(%r14)
  subq $1, %rbp
  movl 0(%rsp), %edi
  movl 4(%rsp), %esi
  movl %eax, %edx
  callq st_mk_let
  addq $16, %rsp
  jmp inst_lr_go__out⸩

/-- `inst_lr_go__un:` (4 instructions). -/
def g43 : Program := ⸨prog|
inst_lr_go__un:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go__us
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go__ur⸩

/-- `inst_lr_go__uv:` (10 instructions). -/
def g44 : Program := ⸨prog|
inst_lr_go__uv:
  movq 8(%r15,%rdi,4), %rcx
  subq %rbp, %rcx
  cmpq 456(%r14), %rcx
  jae inst_lr_go__ur
  movq 448(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %eax
  je inst_lr_go__uw
  cmpw %bp, 2(%r15,%rax,4)
  jbe inst_lr_go__uw⸩

/-- `inst_lr_go__ur:` (2 instructions). -/
def g45 : Program := ⸨prog|
inst_lr_go__ur:
  callq inst_rev_go_m
  jmp inst_lr_go__uw⸩

/-- `inst_lr_go__us:` (2 instructions). -/
def g46 : Program := ⸨prog|
inst_lr_go__us:
  movl %edi, %eax
  jmp inst_lr_go__uw⸩

/-- `inst_lr_go__ul:` (2 instructions). -/
def g47 : Program := ⸨prog|
inst_lr_go__ul:
  callq inst_lr_lc
  jmp inst_lr_go__uw⸩

/-- `inst_lr_go__vn:` (4 instructions). -/
def g48 : Program := ⸨prog|
inst_lr_go__vn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go__vs
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go__vr⸩

/-- `inst_lr_go__vv:` (10 instructions). -/
def g49 : Program := ⸨prog|
inst_lr_go__vv:
  movq 8(%r15,%rdi,4), %rcx
  subq %rbp, %rcx
  cmpq 456(%r14), %rcx
  jae inst_lr_go__vr
  movq 448(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %eax
  je inst_lr_go__vw
  cmpw %bp, 2(%r15,%rax,4)
  jbe inst_lr_go__vw⸩

/-- `inst_lr_go__vr:` (2 instructions). -/
def g50 : Program := ⸨prog|
inst_lr_go__vr:
  callq inst_rev_go_m
  jmp inst_lr_go__vw⸩

/-- `inst_lr_go__vs:` (2 instructions). -/
def g51 : Program := ⸨prog|
inst_lr_go__vs:
  movl %edi, %eax
  jmp inst_lr_go__vw⸩

/-- `inst_lr_go__vl:` (2 instructions). -/
def g52 : Program := ⸨prog|
inst_lr_go__vl:
  callq inst_lr_lc
  jmp inst_lr_go__vw⸩

/-- `inst_lr_go__wn:` (4 instructions). -/
def g53 : Program := ⸨prog|
inst_lr_go__wn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go__ws
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go__wr⸩

/-- `inst_lr_go__wv:` (10 instructions). -/
def g54 : Program := ⸨prog|
inst_lr_go__wv:
  movq 8(%r15,%rdi,4), %rcx
  subq %rbp, %rcx
  cmpq 456(%r14), %rcx
  jae inst_lr_go__wr
  movq 448(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %eax
  je inst_lr_go__ww
  cmpw %bp, 2(%r15,%rax,4)
  jbe inst_lr_go__ww⸩

/-- `inst_lr_go__wr:` (2 instructions). -/
def g55 : Program := ⸨prog|
inst_lr_go__wr:
  callq inst_rev_go_m
  jmp inst_lr_go__ww⸩

/-- `inst_lr_go__ws:` (2 instructions). -/
def g56 : Program := ⸨prog|
inst_lr_go__ws:
  movl %edi, %eax
  jmp inst_lr_go__ww⸩

/-- `inst_lr_go__wl:` (2 instructions). -/
def g57 : Program := ⸨prog|
inst_lr_go__wl:
  callq inst_lr_lc
  jmp inst_lr_go__ww⸩

/-- `inst_lr_go__edge:` (1 instructions). -/
def g58 : Program := ⸨prog|
inst_lr_go__edge:
  jmp cl_exhausted⸩

/-- `inst_lr_go`. -/
def code_inst_lr_go : Program :=
  g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39 ++ g40 ++ g41 ++ g42 ++ g43 ++ g44 ++ g45 ++ g46 ++ g47 ++ g48 ++ g49 ++ g50 ++ g51 ++ g52 ++ g53 ++ g54 ++ g55 ++ g56 ++ g57 ++ g58

end ConLecheX86.F2.Prove.Walk.LrCode
