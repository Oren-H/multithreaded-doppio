import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.LrBCode

/-- `inst_lr_go_b:` (8 instructions). -/
def g0 : Program := ⸨prog|
inst_lr_go_b:
  leaq (%r13,%rdi), %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $26, %rcx
  andl $2097136, %ecx
  cmpq %rdx, 278921216(%r14,%rcx)
  jne inst_lr_go_b__miss
  movl 278921224(%r14,%rcx), %eax
  retq⸩

/-- `inst_lr_go_b__miss:` (12 instructions). -/
def g1 : Program := ⸨prog|
inst_lr_go_b__miss:
  pushq %rdx
  pushq %rcx
  pushq %rbx
  movq %rdi, %rbx
  cmpb $5, (%r15,%rdi,4)
  jne inst_lr_go_b__notapp
  movl 4(%r15,%rdi,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_go_b__fn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_b__fl
  callq inst_lr_go_b⸩

/-- `inst_lr_go_b__fw:` (4 instructions). -/
def g2 : Program := ⸨prog|
inst_lr_go_b__fw:
  movl 8(%r15,%rbx,4), %edi
  movl %eax, %ebx
  testl $512, (%r15,%rdi,4)
  jne inst_lr_go_b__ap⸩

/-- `inst_lr_go_b__an:` (4 instructions). -/
def g11 : Program := ⸨prog|
inst_lr_go_b__an:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_b__as
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go_b__ar⸩

/-- `inst_lr_go_b__av:` (4 instructions). -/
def g12 : Program := ⸨prog|
inst_lr_go_b__av:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax⸩

/-- `inst_lr_go_b__app:` (10 instructions). -/
def g3 : Program := ⸨prog|
inst_lr_go_b__app:
  imulq $1073741824, %rax, %rcx
  cmpl %ebx, %eax
  cmovbl %ebx, %eax
  leaq (%rbx,%rcx,4), %r9
  leaq 3(%rax), %rax
  cmpq 72(%r14), %rax
  je inst_lr_go_b__nnew
  cmpq %r9, 4(%r15,%rax,4)
  je inst_lr_go_b__nbeh⸩

/-- `inst_lr_go_b__ntab:` (8 instructions). -/
def g4 : Program := ⸨prog|
inst_lr_go_b__ntab:
  movabsq $21474836484, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8
  movl (%r8,%rdx,4), %eax
  cmpq %r9, 4(%r15,%rax,4)
  je inst_lr_go_b__out
  callq st_mk_app_swk⸩

/-- `inst_lr_go_b__out:` (6 instructions). -/
def g5 : Program := ⸨prog|
inst_lr_go_b__out:
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx)
  movl %eax, 278921224(%r14,%rcx)
  retq⸩

/-- `inst_lr_go_b__ar:` (2 instructions). -/
def g13 : Program := ⸨prog|
inst_lr_go_b__ar:
  callq inst_rev_go_b
  jmp inst_lr_go_b__app⸩

/-- `inst_lr_go_b__fn:` (4 instructions). -/
def g6 : Program := ⸨prog|
inst_lr_go_b__fn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_b__fs
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go_b__fr⸩

/-- `inst_lr_go_b__fv:` (5 instructions). -/
def g7 : Program := ⸨prog|
inst_lr_go_b__fv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_go_b__fw⸩

/-- `inst_lr_go_b__fr:` (2 instructions). -/
def g8 : Program := ⸨prog|
inst_lr_go_b__fr:
  callq inst_rev_go_b
  jmp inst_lr_go_b__fw⸩

/-- `inst_lr_go_b__fs:` (2 instructions). -/
def g9 : Program := ⸨prog|
inst_lr_go_b__fs:
  movl %edi, %eax
  jmp inst_lr_go_b__fw⸩

/-- `inst_lr_go_b__fl:` (2 instructions). -/
def g10 : Program := ⸨prog|
inst_lr_go_b__fl:
  callq inst_lr_lc
  jmp inst_lr_go_b__fw⸩

def g12a : Program := ⸨prog|
inst_lr_go_b__ap:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_b__al
  callq inst_lr_go_b
  jmp inst_lr_go_b__app⸩

/-- `inst_lr_go_b__as:` (2 instructions). -/
def g14 : Program := ⸨prog|
inst_lr_go_b__as:
  movl %edi, %eax
  jmp inst_lr_go_b__app⸩

/-- `inst_lr_go_b__al:` (2 instructions). -/
def g15 : Program := ⸨prog|
inst_lr_go_b__al:
  callq inst_lr_lc
  jmp inst_lr_go_b__app⸩

/-- `inst_lr_go_b__nbeh:` (2 instructions). -/
def g16 : Program := ⸨prog|
inst_lr_go_b__nbeh:
  cmpb $5, -12(%r15,%rax,4)
  jne inst_lr_go_b__nbeho⸩

/-- `inst_lr_go_b__nbehk:` (9 instructions). -/
def g16k : Program := ⸨prog|
inst_lr_go_b__nbehk:
  cmpb $5, 0(%r15,%rax,4)
  jne inst_lr_go_b__ntab
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx)
  movl %eax, 278921224(%r14,%rcx)
  retq
  retq⸩

/-- `inst_lr_go_b__nbeho:` (5 instructions). -/
def g16o : Program := ⸨prog|
inst_lr_go_b__nbeho:
  movzbl -12(%r15,%rax,4), %ecx
  subl $6, %ecx
  cmpl $1, %ecx
  ja inst_lr_go_b__ntab
  jmp inst_lr_go_b__nbehk⸩

/-- `inst_lr_go_b__nnew:` (28 instructions). -/
def g17 : Program := ⸨prog|
inst_lr_go_b__nnew:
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
  movq %rdx, 278921216(%r14,%rcx)
  movl %eax, 278921224(%r14,%rcx)
  retq
  retq
  retq⸩

/-- `inst_lr_go_b__notapp:` (14 instructions). -/
def g18 : Program := ⸨prog|
inst_lr_go_b__notapp:
  subq $16, %rsp
  movzbl (%r15,%rbx,4), %eax
  cmpl $11, %eax
  je inst_lr_go_b__proj
  cmpq $65534, %rbp
  jae inst_lr_go_b__edge
  cmpl $8, %eax
  je inst_lr_go_b__let
  movl 4(%r15,%rbx,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_go_b__tn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_b__tl
  callq inst_lr_go_b⸩

/-- `inst_lr_go_b__tw:` (9 instructions). -/
def g19 : Program := ⸨prog|
inst_lr_go_b__tw:
  movl %eax, 0(%rsp)
  movl 8(%r15,%rbx,4), %edi
  addq $1, %rbp
  addq 3648(%r14), %r13
  testl $512, (%r15,%rdi,4)
  je inst_lr_go_b__bn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_b__bl
  callq inst_lr_go_b⸩

/-- `inst_lr_go_b__bw:` (9 instructions). -/
def g20 : Program := ⸨prog|
inst_lr_go_b__bw:
  subq 3648(%r14), %r13
  subq $1, %rbp
  movl 0(%rsp), %edi
  movl %eax, %esi
  cmpb $6, (%r15,%rbx,4)
  jne inst_lr_go_b__pi
  callq st_mk_lam
  addq $16, %rsp
  jmp inst_lr_go_b__out⸩

/-- `inst_lr_go_b__pi:` (3 instructions). -/
def g21 : Program := ⸨prog|
inst_lr_go_b__pi:
  callq st_mk_pi
  addq $16, %rsp
  jmp inst_lr_go_b__out⸩

/-- `inst_lr_go_b__tn:` (4 instructions). -/
def g22 : Program := ⸨prog|
inst_lr_go_b__tn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_b__ts
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go_b__tr⸩

/-- `inst_lr_go_b__tv:` (5 instructions). -/
def g23 : Program := ⸨prog|
inst_lr_go_b__tv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_go_b__tw⸩

/-- `inst_lr_go_b__tr:` (2 instructions). -/
def g24 : Program := ⸨prog|
inst_lr_go_b__tr:
  callq inst_rev_go_b
  jmp inst_lr_go_b__tw⸩

/-- `inst_lr_go_b__ts:` (2 instructions). -/
def g25 : Program := ⸨prog|
inst_lr_go_b__ts:
  movl %edi, %eax
  jmp inst_lr_go_b__tw⸩

/-- `inst_lr_go_b__tl:` (2 instructions). -/
def g26 : Program := ⸨prog|
inst_lr_go_b__tl:
  callq inst_lr_lc
  jmp inst_lr_go_b__tw⸩

/-- `inst_lr_go_b__bn:` (4 instructions). -/
def g27 : Program := ⸨prog|
inst_lr_go_b__bn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_b__bs
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go_b__br⸩

/-- `inst_lr_go_b__bv:` (5 instructions). -/
def g28 : Program := ⸨prog|
inst_lr_go_b__bv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_go_b__bw⸩

/-- `inst_lr_go_b__br:` (2 instructions). -/
def g29 : Program := ⸨prog|
inst_lr_go_b__br:
  callq inst_rev_go_b
  jmp inst_lr_go_b__bw⸩

/-- `inst_lr_go_b__bs:` (2 instructions). -/
def g30 : Program := ⸨prog|
inst_lr_go_b__bs:
  movl %edi, %eax
  jmp inst_lr_go_b__bw⸩

/-- `inst_lr_go_b__bl:` (2 instructions). -/
def g31 : Program := ⸨prog|
inst_lr_go_b__bl:
  callq inst_lr_lc
  jmp inst_lr_go_b__bw⸩

/-- `inst_lr_go_b__proj:` (6 instructions). -/
def g32 : Program := ⸨prog|
inst_lr_go_b__proj:
  movl 12(%r15,%rbx,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_go_b__xn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_b__xl
  callq inst_lr_go_b⸩

/-- `inst_lr_go_b__xw:` (6 instructions). -/
def g33 : Program := ⸨prog|
inst_lr_go_b__xw:
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  movl %eax, %edx
  callq st_mk_proj
  addq $16, %rsp
  jmp inst_lr_go_b__out⸩

/-- `inst_lr_go_b__xn:` (4 instructions). -/
def g34 : Program := ⸨prog|
inst_lr_go_b__xn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_b__xs
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go_b__xr⸩

/-- `inst_lr_go_b__xv:` (5 instructions). -/
def g35 : Program := ⸨prog|
inst_lr_go_b__xv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_go_b__xw⸩

/-- `inst_lr_go_b__xr:` (2 instructions). -/
def g36 : Program := ⸨prog|
inst_lr_go_b__xr:
  callq inst_rev_go_b
  jmp inst_lr_go_b__xw⸩

/-- `inst_lr_go_b__xs:` (2 instructions). -/
def g37 : Program := ⸨prog|
inst_lr_go_b__xs:
  movl %edi, %eax
  jmp inst_lr_go_b__xw⸩

/-- `inst_lr_go_b__xl:` (2 instructions). -/
def g38 : Program := ⸨prog|
inst_lr_go_b__xl:
  callq inst_lr_lc
  jmp inst_lr_go_b__xw⸩

/-- `inst_lr_go_b__let:` (6 instructions). -/
def g39 : Program := ⸨prog|
inst_lr_go_b__let:
  movl 8(%r15,%rbx,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_go_b__un
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_b__ul
  callq inst_lr_go_b⸩

/-- `inst_lr_go_b__uw:` (7 instructions). -/
def g40 : Program := ⸨prog|
inst_lr_go_b__uw:
  movl %eax, 0(%rsp)
  movl 12(%r15,%rbx,4), %edi
  testl $512, (%r15,%rdi,4)
  je inst_lr_go_b__vn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_b__vl
  callq inst_lr_go_b⸩

/-- `inst_lr_go_b__vw:` (9 instructions). -/
def g41 : Program := ⸨prog|
inst_lr_go_b__vw:
  movl %eax, 4(%rsp)
  movl 24(%r15,%rbx,4), %edi
  addq $1, %rbp
  addq 3648(%r14), %r13
  testl $512, (%r15,%rdi,4)
  je inst_lr_go_b__wn
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_b__wl
  callq inst_lr_go_b⸩

/-- `inst_lr_go_b__ww:` (8 instructions). -/
def g42 : Program := ⸨prog|
inst_lr_go_b__ww:
  subq 3648(%r14), %r13
  subq $1, %rbp
  movl 0(%rsp), %edi
  movl 4(%rsp), %esi
  movl %eax, %edx
  callq st_mk_let
  addq $16, %rsp
  jmp inst_lr_go_b__out⸩

/-- `inst_lr_go_b__un:` (4 instructions). -/
def g43 : Program := ⸨prog|
inst_lr_go_b__un:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_b__us
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go_b__ur⸩

/-- `inst_lr_go_b__uv:` (5 instructions). -/
def g44 : Program := ⸨prog|
inst_lr_go_b__uv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_go_b__uw⸩

/-- `inst_lr_go_b__ur:` (2 instructions). -/
def g45 : Program := ⸨prog|
inst_lr_go_b__ur:
  callq inst_rev_go_b
  jmp inst_lr_go_b__uw⸩

/-- `inst_lr_go_b__us:` (2 instructions). -/
def g46 : Program := ⸨prog|
inst_lr_go_b__us:
  movl %edi, %eax
  jmp inst_lr_go_b__uw⸩

/-- `inst_lr_go_b__ul:` (2 instructions). -/
def g47 : Program := ⸨prog|
inst_lr_go_b__ul:
  callq inst_lr_lc
  jmp inst_lr_go_b__uw⸩

/-- `inst_lr_go_b__vn:` (4 instructions). -/
def g48 : Program := ⸨prog|
inst_lr_go_b__vn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_b__vs
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go_b__vr⸩

/-- `inst_lr_go_b__vv:` (5 instructions). -/
def g49 : Program := ⸨prog|
inst_lr_go_b__vv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_go_b__vw⸩

/-- `inst_lr_go_b__vr:` (2 instructions). -/
def g50 : Program := ⸨prog|
inst_lr_go_b__vr:
  callq inst_rev_go_b
  jmp inst_lr_go_b__vw⸩

/-- `inst_lr_go_b__vs:` (2 instructions). -/
def g51 : Program := ⸨prog|
inst_lr_go_b__vs:
  movl %edi, %eax
  jmp inst_lr_go_b__vw⸩

/-- `inst_lr_go_b__vl:` (2 instructions). -/
def g52 : Program := ⸨prog|
inst_lr_go_b__vl:
  callq inst_lr_lc
  jmp inst_lr_go_b__vw⸩

/-- `inst_lr_go_b__wn:` (4 instructions). -/
def g53 : Program := ⸨prog|
inst_lr_go_b__wn:
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_lr_go_b__ws
  cmpb $1, (%r15,%rdi,4)
  jne inst_lr_go_b__wr⸩

/-- `inst_lr_go_b__wv:` (5 instructions). -/
def g54 : Program := ⸨prog|
inst_lr_go_b__wv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_lr_go_b__ww⸩

/-- `inst_lr_go_b__wr:` (2 instructions). -/
def g55 : Program := ⸨prog|
inst_lr_go_b__wr:
  callq inst_rev_go_b
  jmp inst_lr_go_b__ww⸩

/-- `inst_lr_go_b__ws:` (2 instructions). -/
def g56 : Program := ⸨prog|
inst_lr_go_b__ws:
  movl %edi, %eax
  jmp inst_lr_go_b__ww⸩

/-- `inst_lr_go_b__wl:` (2 instructions). -/
def g57 : Program := ⸨prog|
inst_lr_go_b__wl:
  callq inst_lr_lc
  jmp inst_lr_go_b__ww⸩

/-- `inst_lr_go_b__edge:` (4 instructions). -/
def g58 : Program := ⸨prog|
inst_lr_go_b__edge:
  jmp cl_exhausted
  retq
  retq
  retq⸩

/-- `inst_lr_go_b`. -/
def code_inst_lr_go_b : Program :=
  g0 ++ g1 ++ g2 ++ g11 ++ g12 ++ g3 ++ g4 ++ g5 ++ g13 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g12a ++ g14 ++ g15 ++ g16 ++ g16k ++ g16o ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39 ++ g40 ++ g41 ++ g42 ++ g43 ++ g44 ++ g45 ++ g46 ++ g47 ++ g48 ++ g49 ++ g50 ++ g51 ++ g52 ++ g53 ++ g54 ++ g55 ++ g56 ++ g57 ++ g58

end ConLecheX86.F2.Prove.Walk.LrBCode
