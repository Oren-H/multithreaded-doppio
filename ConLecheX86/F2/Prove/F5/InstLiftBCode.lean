import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F5.InstLiftBCode

def b0 : Program := ⸨prog|
inst_lift_b:
  movl %edi, %eax
  movzwl 2(%r15,%rdi,4), %r8d
  cmpq $65535, %r8
  jae inst_lift_b__go
  cmpq %rcx, %r8
  jbe inst_lift_b__ret⸩

def b1 : Program := ⸨prog|
inst_lift_b__go:
  cmpq $65535, %rcx
  jae cl_exhausted
  addl $1, 532(%r14)
  jb inst_lift_b__wrap⸩

def b2 : Program := ⸨prog|
inst_lift_b__begun:
  movq %rdx, %r8
  shrq $32, %r8
  jne cl_exhausted
  movq %rsi, 472(%r14)
  movl %edx, 480(%r14)
  movl 532(%r14), %r8d
  movl %r8d, 484(%r14)
  movq %rcx, %rsi
  subq $8, %rsp
  callq inst_lift_go_b
  addq $8, %rsp⸩

def b3 : Program := ⸨prog|
inst_lift_b__ret:
  retq⸩

def b4 : Program := ⸨prog|
inst_lift_b__wrap:
  subq $8, %rsp
  callq walk_wrap
  addq $8, %rsp
  jmp inst_lift_b__begun⸩

def b5 : Program := ⸨prog|
inst_lift_go_b:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 0(%r15,%rdi,4), %eax
  cmpb $1, %al
  je inst_lift_go_b__bvar
  movq %rsi, %rdx
  shlq $32, %rdx
  orq %rdi, %rdx
  movabsq $11400714819323198485, %rcx
  imulq %rdx, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq 928(%r14), %rcx
  cmpq %rdx, 4194304(%rcx)
  jne inst_lift_go_b__miss
  movl 484(%r14), %r9d
  cmpl %r9d, 4194312(%rcx)
  jne inst_lift_go_b__miss
  movl 4194316(%rcx), %eax
  retq⸩

def b6 : Program := ⸨prog|
inst_lift_go_b__miss:
  pushq %rdx
  pushq %rcx
  cmpb $5, %al
  jne inst_lift_go_b__notapp
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 4(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rbp, %rax
  jbe inst_lift_go_b__app_f
  movq %rbp, %rsi
  callq inst_lift_go_b
  movl %eax, %edi⸩

def b7 : Program := ⸨prog|
inst_lift_go_b__app_f:
  movl %edi, %r12d
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rbp, %rax
  jbe inst_lift_go_b__app_a
  movq %rbp, %rsi
  callq inst_lift_go_b
  movl %eax, %edi⸩

def b8 : Program := ⸨prog|
inst_lift_go_b__app_a:
  movl %edi, %esi
  movl %r12d, %edi
  callq st_mk_app⸩

def b9 : Program := ⸨prog|
inst_lift_go_b__out:
  popq %r12
  popq %rbp
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 4194304(%rcx)
  movl 484(%r14), %r9d
  movl %r9d, 4194312(%rcx)
  movl %eax, 4194316(%rcx)
  retq⸩

def b10 : Program := ⸨prog|
inst_lift_go_b__notapp:
  cmpb $6, %al
  je inst_lift_go_b__bin
  cmpb $7, %al
  je inst_lift_go_b__bin
  cmpb $8, %al
  je inst_lift_go_b__let
  cmpb $11, %al
  je inst_lift_go_b__proj
  addq $16, %rsp
  movl %edi, %eax
  retq⸩

def b11 : Program := ⸨prog|
inst_lift_go_b__bvar:
  movq 8(%r15,%rdi,4), %rcx
  cmpq %rsi, %rcx
  jb inst_lift_go_b__self
  subq %rsi, %rcx
  movl 480(%r14), %edx
  cmpq %rdx, %rcx
  jae inst_lift_go_b__lower
  movq 472(%r14), %r8
  negq %rcx
  movl -4(%r8,%rcx,4), %edi
  xorl %edx, %edx
  subq $8, %rsp
  callq lift_loose
  addq $8, %rsp
  movl 532(%r14), %r8d
  cmpl %r8d, 484(%r14)
  ja inst_lift_go_b__carry
  retq⸩

def b23 : Program := ⸨prog|
inst_lift_go_b__carry:
  movl %r8d, 484(%r14)
  retq⸩

def b12 : Program := ⸨prog|
inst_lift_go_b__lower:
  movq 8(%r15,%rdi,4), %rdi
  subq %rdx, %rdi
  subq $8, %rsp
  callq st_mk_bvar
  addq $8, %rsp
  retq⸩

def b13 : Program := ⸨prog|
inst_lift_go_b__self:
  movl %edi, %eax
  retq⸩

def b14 : Program := ⸨prog|
inst_lift_go_b__bin:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 4(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rbp, %rax
  jbe inst_lift_go_b__bin_t
  movq %rbp, %rsi
  callq inst_lift_go_b
  movl %eax, %edi⸩

def b15 : Program := ⸨prog|
inst_lift_go_b__bin_t:
  movl %edi, %r12d
  leaq 1(%rbp), %rsi
  cmpq $65535, %rsi
  jae inst_lift_go_b__bin_e
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rsi, %rax
  jbe inst_lift_go_b__bin_b
  callq inst_lift_go_b
  movl %eax, %edi⸩

def b16 : Program := ⸨prog|
inst_lift_go_b__bin_b:
  movl %edi, %esi
  movl %r12d, %edi
  cmpb $6, 0(%r15,%rbx,4)
  jne inst_lift_go_b__bin_pi
  callq st_mk_lam
  jmp inst_lift_go_b__out⸩

def b17 : Program := ⸨prog|
inst_lift_go_b__bin_pi:
  callq st_mk_pi
  jmp inst_lift_go_b__out⸩

def b18 : Program := ⸨prog|
inst_lift_go_b__let:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rbp, %rax
  jbe inst_lift_go_b__let_t
  movq %rbp, %rsi
  callq inst_lift_go_b
  movl %eax, %edi⸩

def b19 : Program := ⸨prog|
inst_lift_go_b__let_t:
  movl %edi, %r12d
  movl 12(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rbp, %rax
  jbe inst_lift_go_b__let_v
  movq %rbp, %rsi
  callq inst_lift_go_b
  movl %eax, %edi⸩

def b20 : Program := ⸨prog|
inst_lift_go_b__let_v:
  shlq $32, %rdi
  orq %rdi, %r12
  leaq 1(%rbp), %rsi
  cmpq $65535, %rsi
  jae inst_lift_go_b__let_e
  movl 24(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpq %rsi, %rax
  jbe inst_lift_go_b__let_b
  callq inst_lift_go_b
  movl %eax, %edi⸩

def b21 : Program := ⸨prog|
inst_lift_go_b__let_b:
  movl %edi, %edx
  movl %r12d, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  callq st_mk_let
  jmp inst_lift_go_b__out⸩

def b22 : Program := ⸨prog|
inst_lift_go_b__proj:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 12(%r15,%rbx,4), %edi
  callq inst_lift_go_b
  movl %eax, %edx
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  callq st_mk_proj
  jmp inst_lift_go_b__out⸩

def b24 : Program := ⸨prog|
inst_lift_go_b__bin_e:
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne inst_lift_go_b__bin_b
  callq inst_lift_go_e_b
  movl %eax, %edi
  jmp inst_lift_go_b__bin_b⸩

def b25 : Program := ⸨prog|
inst_lift_go_b__let_e:
  movl 24(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne inst_lift_go_b__let_b
  callq inst_lift_go_e_b
  movl %eax, %edi
  jmp inst_lift_go_b__let_b⸩

def e0 : Program := ⸨prog|
inst_lift_go_e_b:
  cmpb $1, 0(%r15,%rdi,4)
  je inst_lift_go_e_b__bvar
  movl $65535, %edx
  shlq $32, %rdx
  orq %rdi, %rdx
  movabsq $11400714819323198485, %rcx
  imulq %rdx, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq 928(%r14), %rcx
  cmpq %rdx, 4194304(%rcx)
  jne inst_lift_go_e_b__miss
  movl 484(%r14), %r9d
  cmpl %r9d, 4194312(%rcx)
  jne inst_lift_go_e_b__miss
  movl 4194316(%rcx), %eax
  retq⸩

def e1 : Program := ⸨prog|
inst_lift_go_e_b__bvar:
  movl $65535, %esi
  jmp inst_lift_go_b⸩

def e2 : Program := ⸨prog|
inst_lift_go_e_b__miss:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rdx
  pushq %rcx
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 0(%r15,%rbx,4), %eax
  cmpb $5, %al
  je inst_lift_go_e_b__app
  cmpb $6, %al
  je inst_lift_go_e_b__bin
  cmpb $7, %al
  je inst_lift_go_e_b__bin
  cmpb $8, %al
  je inst_lift_go_e_b__let
  cmpb $11, %al
  je inst_lift_go_e_b__proj
  movl %ebx, %eax⸩

def e3 : Program := ⸨prog|
inst_lift_go_e_b__out:
  popq %r12
  popq %rbp
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 4194304(%rcx)
  movl 484(%r14), %r9d
  movl %r9d, 4194312(%rcx)
  movl %eax, 4194316(%rcx)
  retq⸩

def e4 : Program := ⸨prog|
inst_lift_go_e_b__app:
  movl 4(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne inst_lift_go_e_b__app_f
  callq inst_lift_go_e_b
  movl %eax, %edi⸩

def e5 : Program := ⸨prog|
inst_lift_go_e_b__app_f:
  movl %edi, %r12d
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne inst_lift_go_e_b__app_a
  callq inst_lift_go_e_b
  movl %eax, %edi⸩

def e6 : Program := ⸨prog|
inst_lift_go_e_b__app_a:
  movl %edi, %esi
  movl %r12d, %edi
  callq st_mk_app
  jmp inst_lift_go_e_b__out⸩

def e7 : Program := ⸨prog|
inst_lift_go_e_b__bin:
  movl 4(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne inst_lift_go_e_b__bin_t
  callq inst_lift_go_e_b
  movl %eax, %edi⸩

def e8 : Program := ⸨prog|
inst_lift_go_e_b__bin_t:
  movl 8(%r15,%rbx,4), %esi
  cmpb $6, 0(%r15,%rbx,4)
  jne inst_lift_go_e_b__bin_pi
  callq st_mk_lam
  jmp inst_lift_go_e_b__out⸩

def e9 : Program := ⸨prog|
inst_lift_go_e_b__bin_pi:
  callq st_mk_pi
  jmp inst_lift_go_e_b__out⸩

def e10 : Program := ⸨prog|
inst_lift_go_e_b__let:
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne inst_lift_go_e_b__let_t
  callq inst_lift_go_e_b
  movl %eax, %edi⸩

def e11 : Program := ⸨prog|
inst_lift_go_e_b__let_t:
  movl %edi, %r12d
  movl 12(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne inst_lift_go_e_b__let_v
  callq inst_lift_go_e_b
  movl %eax, %edi⸩

def e12 : Program := ⸨prog|
inst_lift_go_e_b__let_v:
  movl %edi, %esi
  movl %r12d, %edi
  movl 24(%r15,%rbx,4), %edx
  callq st_mk_let
  jmp inst_lift_go_e_b__out⸩

def e13 : Program := ⸨prog|
inst_lift_go_e_b__proj:
  movl 12(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne inst_lift_go_e_b__proj_e
  callq inst_lift_go_e_b
  movl %eax, %edi⸩

def e14 : Program := ⸨prog|
inst_lift_go_e_b__proj_e:
  movl %edi, %edx
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  callq st_mk_proj
  jmp inst_lift_go_e_b__out⸩

def code : Program :=
  b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b23 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++
  b22 ++ b24 ++ b25 ++ e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9 ++ e10 ++ e11 ++ e12 ++ e13 ++ e14

end ConLecheX86.F2.Prove.F5.InstLiftBCode
