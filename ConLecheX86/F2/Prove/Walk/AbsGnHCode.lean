import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.AbsGnHCode

set_option maxRecDepth 8192

def g0 : Program := ⸨prog|
abs_gnh:
  movl 0(%r15,%rdi,4), %eax
  testl $256, %eax
  je abs_gnh__keep
  cmpb $2, %al
  je abs_gnh__fvar
  movl 3640(%r14), %edx
  subq %rsi, %rdx
  shlq $32, %rdx
  addq %rdi, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $29, %rcx
  andl $262142, %ecx
  cmpq %rdx, 278921216(%r14,%rcx,8)
  jb abs_gnh__miss
  ja abs_gnh__over
  movl 278921224(%r14,%rcx,8), %eax
  retq⸩

def g1 : Program := ⸨prog|
abs_gnh__miss:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rdx
  pushq %rcx
  cmpb $5, %al
  jne abs_gnh__notapp
  pushq %r12
  movl 4(%r15,%rdi,4), %edi
  testl $2048, 0(%r15,%rdi,4)
  je abs_gnh__app_f
  callq abs_gnh
  movl %eax, %edi⸩

def g2 : Program := ⸨prog|
abs_gnh__app_f:
  movl %edi, %r12d
  movl 16(%rsp), %eax
  movl 8(%r15,%rax,4), %edi
  testl $2048, 0(%r15,%rdi,4)
  je abs_gnh__app_a
  movl 3640(%r14), %esi
  subl 20(%rsp), %esi
  callq abs_gnh
  movl %eax, %edi
  movl 16(%rsp), %eax⸩

def g3 : Program := ⸨prog|
abs_gnh__app_a:
  cmpl %r12d, 4(%r15,%rax,4)
  jne abs_gnh__app_mk
  cmpl %edi, 8(%r15,%rax,4)
  je abs_gnh__out⸩

def g4 : Program := ⸨prog|
abs_gnh__app_mk:
  movl %edi, %esi
  movl %r12d, %edi
  callq st_mk_app⸩

def g5 : Program := ⸨prog|
abs_gnh__out:
  popq %r12⸩

def g6 : Program := ⸨prog|
abs_gnh__out2:
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  retq⸩

def g7 : Program := ⸨prog|
abs_gnh__same:
  movl %ebx, %eax⸩

def g8 : Program := ⸨prog|
abs_gnh__out5:
  popq %r12
  popq %rbp
  popq %rbx
  jmp abs_gnh__out2⸩

def g9 : Program := ⸨prog|
abs_gnh__notapp:
  cmpb $6, %al
  je abs_gnh__bin
  cmpb $7, %al
  je abs_gnh__bin
  cmpb $8, %al
  je abs_gnh__let
  cmpb $11, %al
  je abs_gnh__proj
  addq $16, %rsp
  movl %edi, %eax
  retq⸩

def g10 : Program := ⸨prog|
abs_gnh__fvar:
  movl 8(%r15,%rdi,4), %ecx
  movl %r13d, %edx
  subq %rdx, %rcx
  movq %r13, %rdx
  shrq $32, %rdx
  cmpq %rdx, %rcx
  jae abs_gnh__keep
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  subq %rcx, %rdx
  leaq -1(%rsi,%rdx), %rdi
  jmp st_mk_bvar⸩

def g11 : Program := ⸨prog|
abs_gnh__keep:
  movl %edi, %eax
  retq⸩

def g12 : Program := ⸨prog|
abs_gnh__bin:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 4(%r15,%rbx,4), %edi
  testl $2048, 0(%r15,%rdi,4)
  je abs_gnh__bin_t
  movq %rbp, %rsi
  callq abs_gnh
  movl %eax, %edi⸩

def g13 : Program := ⸨prog|
abs_gnh__bin_t:
  movl %edi, %r12d
  leaq 1(%rbp), %rsi
  cmpq $65534, %rsi
  jae abs_gnh__bin_e
  movl 8(%r15,%rbx,4), %edi
  testl $2048, 0(%r15,%rdi,4)
  je abs_gnh__bin_b
  callq abs_gnh
  movl %eax, %edi⸩

def g14 : Program := ⸨prog|
abs_gnh__bin_b:
  cmpl %r12d, 4(%r15,%rbx,4)
  jne abs_gnh__bin_mk
  cmpl %edi, 8(%r15,%rbx,4)
  je abs_gnh__same⸩

def g15 : Program := ⸨prog|
abs_gnh__bin_mk:
  movl %edi, %esi
  movl %r12d, %edi
  cmpb $6, 0(%r15,%rbx,4)
  jne abs_gnh__bin_pi
  callq st_mk_lam
  jmp abs_gnh__out5⸩

def g16 : Program := ⸨prog|
abs_gnh__bin_pi:
  callq st_mk_pi
  jmp abs_gnh__out5⸩

def g17 : Program := ⸨prog|
abs_gnh__let:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 8(%r15,%rbx,4), %edi
  testl $2048, 0(%r15,%rdi,4)
  je abs_gnh__let_t
  movq %rbp, %rsi
  callq abs_gnh
  movl %eax, %edi⸩

def g18 : Program := ⸨prog|
abs_gnh__let_t:
  movl %edi, %r12d
  movl 12(%r15,%rbx,4), %edi
  testl $2048, 0(%r15,%rdi,4)
  je abs_gnh__let_v
  movq %rbp, %rsi
  callq abs_gnh
  movl %eax, %edi⸩

def g19 : Program := ⸨prog|
abs_gnh__let_v:
  shlq $32, %rdi
  orq %rdi, %r12
  leaq 1(%rbp), %rsi
  cmpq $65534, %rsi
  jae abs_gnh__let_e
  movl 24(%r15,%rbx,4), %edi
  testl $2048, 0(%r15,%rdi,4)
  je abs_gnh__let_b
  callq abs_gnh
  movl %eax, %edi⸩

def g20 : Program := ⸨prog|
abs_gnh__let_b:
  cmpq %r12, 8(%r15,%rbx,4)
  jne abs_gnh__let_mk
  cmpl %edi, 24(%r15,%rbx,4)
  je abs_gnh__same⸩

def g21 : Program := ⸨prog|
abs_gnh__let_mk:
  movl %edi, %edx
  movl %r12d, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  callq st_mk_let
  jmp abs_gnh__out5⸩

def g22 : Program := ⸨prog|
abs_gnh__proj:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 12(%r15,%rbx,4), %edi
  callq abs_gnh
  cmpl %eax, 12(%r15,%rbx,4)
  je abs_gnh__same
  movl %eax, %edx
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  callq st_mk_proj
  jmp abs_gnh__out5⸩

def g23 : Program := ⸨prog|
abs_gnh__over:
  pushq %rsi
  callq wk_look
  popq %rsi
  testl %eax, %eax
  je abs_gnh__again
  retq⸩

def g24 : Program := ⸨prog|
abs_gnh__again:
  cmpl $-1, 3908(%r14)
  jae wk_own_full
  movl 0(%r15,%rdi,4), %eax
  jmp abs_gnh__miss⸩

def g25 : Program := ⸨prog|
abs_gnh__bin_e:
  movl 8(%r15,%rbx,4), %edi
  testl $2048, 0(%r15,%rdi,4)
  je abs_gnh__bin_b
  callq abs_goh
  movl %eax, %edi
  jmp abs_gnh__bin_b⸩

def g26 : Program := ⸨prog|
abs_gnh__let_e:
  movl 24(%r15,%rbx,4), %edi
  testl $2048, 0(%r15,%rdi,4)
  je abs_gnh__let_b
  callq abs_goh
  movl %eax, %edi
  jmp abs_gnh__let_b⸩

def code_gnh : Program :=
  g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26

end ConLecheX86.F2.Prove.Walk.AbsGnHCode
