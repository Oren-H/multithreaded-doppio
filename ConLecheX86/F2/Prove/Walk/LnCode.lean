import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.LnCode

set_option maxRecDepth 8192
def t0 : Program := ⸨prog|
lift_ln:
  testb $1, 96(%r14)
  jne lift_loose⸩

def b0 : Program := ⸨prog|
lift_ln__door:
  movl %edi, %eax
  testq %rsi, %rsi
  je lift_ln__ret
  movzwl 2(%r15,%rdi,4), %r8d
  cmpq $65535, %r8
  jae lift_ln__go
  cmpq %rdx, %r8
  jbe lift_ln__ret⸩

def b1 : Program := ⸨prog|
lift_ln__go:
  cmpq $65535, %rdx
  jae cl_exhausted
  movq %rsi, %r8
  shrq $32, %r8
  jne cl_exhausted
  addl $65536, 3640(%r14)
  jb lift_ln__wrap⸩

def b2 : Program := ⸨prog|
lift_ln__run:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  pushq %rdi
  pushq %rsi
  pushq %rdx
  movq %rsi, %r13
  movq %rdx, %rsi
  movl 3908(%r14), %eax
  movl %eax, 3912(%r14)
  movl $0, 3908(%r14)
  leaq -8(%rsp), %rax
  movq %rax, 3920(%r14)
  callq lift_gn
  cmpq $0, 3920(%r14)
  je lift_ln__full
  movl 3912(%r14), %ecx
  movl %ecx, 3908(%r14)
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx⸩

def b3 : Program := ⸨prog|
lift_ln__ret:
  retq⸩

def b4 : Program := ⸨prog|
lift_ln__wrap:
  subq $8, %rsp
  callq bw_clear
  addq $8, %rsp
  jmp lift_ln__run⸩

def b4n1 : Program := ⸨prog|
lift_ln__full:
  movl 3912(%r14), %ecx
  movl %ecx, 3908(%r14)
  subq $1, 96(%r14)
  popq %rdx
  popq %rsi
  popq %rdi
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  jmp lift_loose⸩

def b4n1F : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax⸩

def b5 : Program := ⸨prog|
lift_gn:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  cmpb $1, %al
  je lift_gn__bvar
  movl 3640(%r14), %edx
  subq %rsi, %rdx
  shlq $32, %rdx
  addq %rdi, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $29, %rcx
  andl $262142, %ecx
  cmpq %rdx, 278921216(%r14,%rcx,8)
  jb lift_gn__miss
  ja lift_gn__over
  movl 278921224(%r14,%rcx,8), %eax
  retq⸩

def b6 : Program := ⸨prog|
lift_gn__miss:
  pushq %rdx
  pushq %rcx
  cmpb $5, %al
  jne lift_gn__notapp
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 4(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rbp, %rax
  jbe lift_gn__app_f
  movq %rbp, %rsi
  callq lift_gn
  movl %eax, %edi⸩

def b7 : Program := ⸨prog|
lift_gn__app_f:
  movl %edi, %r12d
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rbp, %rax
  jbe lift_gn__app_a
  movq %rbp, %rsi
  callq lift_gn
  movl %eax, %edi⸩

def b8 : Program := ⸨prog|
lift_gn__app_a:
  movl %edi, %esi
  movl %r12d, %edi
  callq st_mk_app⸩

def b9 : Program := ⸨prog|
lift_gn__out:
  popq %r12
  popq %rbp
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  retq⸩

def b10 : Program := ⸨prog|
lift_gn__notapp:
  cmpb $6, %al
  je lift_gn__bin
  cmpb $7, %al
  je lift_gn__bin
  cmpb $8, %al
  je lift_gn__let
  cmpb $11, %al
  je lift_gn__proj
  addq $16, %rsp
  movl %edi, %eax
  retq⸩

def b11 : Program := ⸨prog|
lift_gn__bvar:
  movq 8(%r15,%rdi,4), %rdi
  addq %r13, %rdi
  jmp st_mk_bvar⸩

def b12 : Program := ⸨prog|
lift_gn__bin:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 4(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rbp, %rax
  jbe lift_gn__bin_t
  movq %rbp, %rsi
  callq lift_gn
  movl %eax, %edi⸩

def b13 : Program := ⸨prog|
lift_gn__bin_t:
  movl %edi, %r12d
  leaq 1(%rbp), %rsi
  cmpq $65535, %rsi
  jae lift_gn__bin_e
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rsi, %rax
  jbe lift_gn__bin_b
  callq lift_gn
  movl %eax, %edi⸩

def b14 : Program := ⸨prog|
lift_gn__bin_b:
  movl %edi, %esi
  movl %r12d, %edi
  cmpb $6, 0(%r15,%rbx,4)
  jne lift_gn__bin_pi
  callq st_mk_lam
  jmp lift_gn__out⸩

def b15 : Program := ⸨prog|
lift_gn__bin_pi:
  callq st_mk_pi
  jmp lift_gn__out⸩

def b16 : Program := ⸨prog|
lift_gn__let:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rbp, %rax
  jbe lift_gn__let_t
  movq %rbp, %rsi
  callq lift_gn
  movl %eax, %edi⸩

def b17 : Program := ⸨prog|
lift_gn__let_t:
  movl %edi, %r12d
  movl 12(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rbp, %rax
  jbe lift_gn__let_v
  movq %rbp, %rsi
  callq lift_gn
  movl %eax, %edi⸩

def b18 : Program := ⸨prog|
lift_gn__let_v:
  shlq $32, %rdi
  orq %rdi, %r12
  leaq 1(%rbp), %rsi
  cmpq $65535, %rsi
  jae lift_gn__let_e
  movl 24(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rsi, %rax
  jbe lift_gn__let_b
  callq lift_gn
  movl %eax, %edi⸩

def b19 : Program := ⸨prog|
lift_gn__let_b:
  movl %edi, %edx
  movl %r12d, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  callq st_mk_let
  jmp lift_gn__out⸩

def b20 : Program := ⸨prog|
lift_gn__proj:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 12(%r15,%rbx,4), %edi
  callq lift_gn
  movl %eax, %edx
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  callq st_mk_proj
  jmp lift_gn__out⸩

def b21 : Program := ⸨prog|
lift_gn__bin_e:
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne lift_gn__bin_b
  callq lift_gn_e
  movl %eax, %edi
  jmp lift_gn__bin_b⸩

def b22 : Program := ⸨prog|
lift_gn__let_e:
  movl 24(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne lift_gn__let_b
  callq lift_gn_e
  movl %eax, %edi
  jmp lift_gn__let_b⸩

def b23 : Program := ⸨prog|
lift_gn__over:
  pushq %rsi
  callq wk_look
  popq %rsi
  testl %eax, %eax
  je lift_gn__again
  retq⸩

def b24 : Program := ⸨prog|
lift_gn__again:
  cmpl $-1, 3908(%r14)
  jae wk_own_full
  movl 0(%r15,%rdi,4), %eax
  jmp lift_gn__miss⸩

def b25 : Program := ⸨prog|
lift_gn_e:
  cmpb $1, 0(%r15,%rdi,4)
  je lift_gn_e__bvar
  movl 3640(%r14), %edx
  subl $65535, %edx
  shlq $32, %rdx
  addq %rdi, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $29, %rcx
  andl $262142, %ecx
  cmpq %rdx, 278921216(%r14,%rcx,8)
  jb lift_gn_e__miss
  ja lift_gn_e__over
  movl 278921224(%r14,%rcx,8), %eax
  retq⸩

def b26 : Program := ⸨prog|
lift_gn_e__bvar:
  movq 8(%r15,%rdi,4), %rcx
  cmpq $65535, %rcx
  jae cl_exhausted
  movl %edi, %eax
  retq⸩

def b27 : Program := ⸨prog|
lift_gn_e__miss:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rdx
  pushq %rcx
  pushq %rbx
  movq %rdi, %rbx
  movl 0(%r15,%rbx,4), %eax
  cmpb $5, %al
  je lift_gn_e__app
  cmpb $6, %al
  je lift_gn_e__bin
  cmpb $7, %al
  je lift_gn_e__bin
  cmpb $8, %al
  je lift_gn_e__let
  cmpb $11, %al
  je lift_gn_e__proj
  jmp lift_gn_e__out⸩

def b28 : Program := ⸨prog|
lift_gn_e__app:
  movl 4(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne lift_gn_e__app_a
  callq lift_gn_e⸩

def b29 : Program := ⸨prog|
lift_gn_e__app_a:
  movl 8(%r15,%rbx,4), %edi
  jmp lift_gn_e__last⸩

def b30 : Program := ⸨prog|
lift_gn_e__bin:
  movl 4(%r15,%rbx,4), %edi
  jmp lift_gn_e__last⸩

def b31 : Program := ⸨prog|
lift_gn_e__let:
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne lift_gn_e__let_v
  callq lift_gn_e⸩

def b32 : Program := ⸨prog|
lift_gn_e__let_v:
  movl 12(%r15,%rbx,4), %edi
  jmp lift_gn_e__last⸩

def b33 : Program := ⸨prog|
lift_gn_e__proj:
  movl 12(%r15,%rbx,4), %edi⸩

def b34 : Program := ⸨prog|
lift_gn_e__last:
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne lift_gn_e__out
  callq lift_gn_e⸩

def b35 : Program := ⸨prog|
lift_gn_e__out:
  movl %ebx, %eax
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  retq⸩

def b36 : Program := ⸨prog|
lift_gn_e__over:
  pushq %rsi
  callq wk_look
  popq %rsi
  testl %eax, %eax
  je lift_gn_e__again
  retq⸩

def b37 : Program := ⸨prog|
lift_gn_e__again:
  cmpl $-1, 3908(%r14)
  jae wk_own_full
  movl 0(%r15,%rdi,4), %eax
  jmp lift_gn_e__miss⸩

def code : Program := t0 ++ b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b4n1 ++ b4n1F ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37

end ConLecheX86.F2.Prove.Walk.LnCode
