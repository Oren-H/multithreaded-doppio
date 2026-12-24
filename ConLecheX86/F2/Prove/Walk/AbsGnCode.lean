import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.AbsGnCode

set_option maxRecDepth 8192

def g0 : Program := ⸨prog|
abs_gn:
  movl 0(%r15,%rdi,4), %eax
  cmpb $2, %al
  je abs_gn__fvar
  movl 3640(%r14), %edx
  subq %rsi, %rdx
  shlq $32, %rdx
  addq %rdi, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $29, %rcx
  andl $262142, %ecx
  cmpq %rdx, 278921216(%r14,%rcx,8)
  jb abs_gn__miss
  ja abs_gn__over
  movl 278921224(%r14,%rcx,8), %eax
  retq⸩

def g1 : Program := ⸨prog|
abs_gn__miss:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rdx
  pushq %rcx
  cmpb $5, %al
  jne abs_gn__notapp
  pushq %r12
  movl 4(%r15,%rdi,4), %edi
  testl $256, 0(%r15,%rdi,4)
  je abs_gn__app_f
  callq abs_gn
  movl %eax, %edi⸩

def g2 : Program := ⸨prog|
abs_gn__app_f:
  movl %edi, %r12d
  movl 16(%rsp), %eax
  movl 8(%r15,%rax,4), %edi
  testl $256, 0(%r15,%rdi,4)
  je abs_gn__app_a
  movl 3640(%r14), %esi
  subl 20(%rsp), %esi
  callq abs_gn
  movl %eax, %edi
  movl 16(%rsp), %eax⸩

def g3 : Program := ⸨prog|
abs_gn__app_a:
  cmpl %r12d, 4(%r15,%rax,4)
  jne abs_gn__app_mk
  cmpl %edi, 8(%r15,%rax,4)
  je abs_gn__out⸩

def g4 : Program := ⸨prog|
abs_gn__app_mk:
  movl %edi, %esi
  movl %r12d, %edi
  callq st_mk_app⸩

def g5 : Program := ⸨prog|
abs_gn__out:
  popq %r12⸩

def g6 : Program := ⸨prog|
abs_gn__out2:
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  retq⸩

def g7 : Program := ⸨prog|
abs_gn__same:
  movl %ebx, %eax⸩

def g8 : Program := ⸨prog|
abs_gn__out5:
  popq %r12
  popq %rbp
  popq %rbx
  jmp abs_gn__out2⸩

def g9 : Program := ⸨prog|
abs_gn__notapp:
  cmpb $6, %al
  je abs_gn__bin
  cmpb $7, %al
  je abs_gn__bin
  cmpb $8, %al
  je abs_gn__let
  cmpb $11, %al
  je abs_gn__proj
  addq $16, %rsp
  movl %edi, %eax
  retq⸩

def g10 : Program := ⸨prog|
abs_gn__fvar:
  movl 8(%r15,%rdi,4), %ecx
  movl %r13d, %edx
  subq %rdx, %rcx
  movq %r13, %rdx
  shrq $32, %rdx
  cmpq %rdx, %rcx
  jae abs_gn__keep
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  subq %rcx, %rdx
  leaq -1(%rsi,%rdx), %rdi
  jmp st_mk_bvar⸩

def g11 : Program := ⸨prog|
abs_gn__keep:
  movl %edi, %eax
  retq⸩

def g12 : Program := ⸨prog|
abs_gn__bin:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 4(%r15,%rbx,4), %edi
  testl $256, 0(%r15,%rdi,4)
  je abs_gn__bin_t
  movq %rbp, %rsi
  callq abs_gn
  movl %eax, %edi⸩

def g13 : Program := ⸨prog|
abs_gn__bin_t:
  movl %edi, %r12d
  leaq 1(%rbp), %rsi
  cmpq $65534, %rsi
  jae abs_gn__bin_e
  movl 8(%r15,%rbx,4), %edi
  testl $256, 0(%r15,%rdi,4)
  je abs_gn__bin_b
  callq abs_gn
  movl %eax, %edi⸩

def g14 : Program := ⸨prog|
abs_gn__bin_b:
  cmpl %r12d, 4(%r15,%rbx,4)
  jne abs_gn__bin_mk
  cmpl %edi, 8(%r15,%rbx,4)
  je abs_gn__same⸩

def g15 : Program := ⸨prog|
abs_gn__bin_mk:
  movl %edi, %esi
  movl %r12d, %edi
  cmpb $6, 0(%r15,%rbx,4)
  jne abs_gn__bin_pi
  callq st_mk_lam
  jmp abs_gn__out5⸩

def g16 : Program := ⸨prog|
abs_gn__bin_pi:
  callq st_mk_pi
  jmp abs_gn__out5⸩

def g17 : Program := ⸨prog|
abs_gn__let:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 8(%r15,%rbx,4), %edi
  testl $256, 0(%r15,%rdi,4)
  je abs_gn__let_t
  movq %rbp, %rsi
  callq abs_gn
  movl %eax, %edi⸩

def g18 : Program := ⸨prog|
abs_gn__let_t:
  movl %edi, %r12d
  movl 12(%r15,%rbx,4), %edi
  testl $256, 0(%r15,%rdi,4)
  je abs_gn__let_v
  movq %rbp, %rsi
  callq abs_gn
  movl %eax, %edi⸩

def g19 : Program := ⸨prog|
abs_gn__let_v:
  shlq $32, %rdi
  orq %rdi, %r12
  leaq 1(%rbp), %rsi
  cmpq $65534, %rsi
  jae abs_gn__let_e
  movl 24(%r15,%rbx,4), %edi
  testl $256, 0(%r15,%rdi,4)
  je abs_gn__let_b
  callq abs_gn
  movl %eax, %edi⸩

def g20 : Program := ⸨prog|
abs_gn__let_b:
  cmpq %r12, 8(%r15,%rbx,4)
  jne abs_gn__let_mk
  cmpl %edi, 24(%r15,%rbx,4)
  je abs_gn__same⸩

def g21 : Program := ⸨prog|
abs_gn__let_mk:
  movl %edi, %edx
  movl %r12d, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  callq st_mk_let
  jmp abs_gn__out5⸩

def g22 : Program := ⸨prog|
abs_gn__proj:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 12(%r15,%rbx,4), %edi
  callq abs_gn
  cmpl %eax, 12(%r15,%rbx,4)
  je abs_gn__same
  movl %eax, %edx
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  callq st_mk_proj
  jmp abs_gn__out5⸩

def g23 : Program := ⸨prog|
abs_gn__over:
  pushq %rsi
  callq wk_look
  popq %rsi
  testl %eax, %eax
  je abs_gn__again
  retq⸩

def g24 : Program := ⸨prog|
abs_gn__again:
  cmpl $-1, 3908(%r14)
  jae wk_own_full
  movl 0(%r15,%rdi,4), %eax
  jmp abs_gn__miss⸩

def g25 : Program := ⸨prog|
abs_gn__bin_e:
  movl 8(%r15,%rbx,4), %edi
  testl $256, 0(%r15,%rdi,4)
  je abs_gn__bin_b
  callq abs_go
  movl %eax, %edi
  jmp abs_gn__bin_b⸩

def g26 : Program := ⸨prog|
abs_gn__let_e:
  movl 24(%r15,%rbx,4), %edi
  testl $256, 0(%r15,%rdi,4)
  je abs_gn__let_b
  callq abs_go
  movl %eax, %edi
  jmp abs_gn__let_b⸩

def code_gn : Program :=
  g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26

end ConLecheX86.F2.Prove.Walk.AbsGnCode
