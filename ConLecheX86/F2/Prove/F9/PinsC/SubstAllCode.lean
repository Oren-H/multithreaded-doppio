import ConLecheX86Text.F2
import ConLecheX86.Prove.F9.PinsC.SubstAllCode
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F9.PinsC.SCA

def b0 : Program := ⸨prog|
subst_const_all:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movzbl (%r15,%rdx,4), %eax
  cmpl $4, %eax
  je subst_const_all__const
  cmpl $5, %eax
  je subst_const_all__comp
  cmpl $6, %eax
  je subst_const_all__comp
  cmpl $7, %eax
  je subst_const_all__comp
  cmpl $8, %eax
  je subst_const_all__comp
  cmpl $11, %eax
  je subst_const_all__comp
  movl %edx, %eax
  retq⸩

def b1 : Program := ⸨prog|
subst_const_all__const:
  cmpl 8(%r15,%rdx,4), %edi
  jne subst_const_all__keep
  movl 12(%r15,%rdx,4), %ecx
  movzbl (%r15,%rcx,4), %eax
  cmpl $21, %eax
  jne subst_const_all__keep
  cmpq $0, 8(%r15,%rcx,4)
  jne subst_const_all__keep
  movl %esi, %eax
  retq⸩

def b2 : Program := ⸨prog|
subst_const_all__keep:
  movl %edx, %eax
  retq⸩

def b3 : Program := ⸨prog|
subst_const_all__comp:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movl %edi, %ebx
  movl %esi, %ebp
  movl %edx, %r12d
  movabsq $11400714819323198485, %rax
  imulq %r12, %rax
  shrq $44, %rax
  andq $-16, %rax
  addq 928(%r14), %rax
  addq $15728640, %rax
  cmpq %r12, 0(%rax)
  jne subst_const_all__miss
  movl 8(%rax), %ecx
  cmpl 532(%r14), %ecx
  jne subst_const_all__miss
  movl 12(%rax), %eax
  jmp subst_const_all__out⸩

def b4 : Program := ⸨prog|
subst_const_all__miss:
  movzbl (%r15,%r12,4), %eax
  cmpl $8, %eax
  je subst_const_all__w1q
  cmpl $11, %eax
  je subst_const_all__w1q
  movl 4(%r15,%r12,4), %eax
  movl %eax, (%rsp)
  movl 8(%r15,%r12,4), %eax
  movl %eax, 4(%rsp)
  jmp subst_const_all__w1d⸩

def b4q : Program := ⸨prog|
subst_const_all__w1q:
  movq 8(%r15,%r12,4), %rax
  movq %rax, (%rsp)⸩

def b4d : Program := ⸨prog|
subst_const_all__w1d:
  movzbl (%r15,%r12,4), %eax
  cmpl $8, %eax
  je subst_const_all__let
  cmpl $11, %eax
  je subst_const_all__proj
  cmpl %r12d, (%rsp)
  jae cl_exhausted
  cmpl %r12d, 4(%rsp)
  jae cl_exhausted
  movl %ebx, %edi
  movl %ebp, %esi
  movl (%rsp), %edx
  callq subst_const_all
  movl %eax, %r13d
  movl %ebx, %edi
  movl %ebp, %esi
  movl 4(%rsp), %edx
  callq subst_const_all
  movl %eax, 16(%rsp)
  cmpl (%rsp), %r13d
  jne subst_const_all__bin_mk
  cmpl 4(%rsp), %eax
  jne subst_const_all__bin_mk
  movl %r12d, %eax
  jmp subst_const_all__put⸩

def b5 : Program := ⸨prog|
subst_const_all__bin_mk:
  movl %r13d, %edi
  movl 16(%rsp), %esi
  movzbl (%r15,%r12,4), %eax
  cmpl $5, %eax
  je subst_const_all__mk_app
  cmpl $6, %eax
  je subst_const_all__mk_lam
  callq st_mk_pi
  jmp subst_const_all__put⸩

def b6 : Program := ⸨prog|
subst_const_all__mk_app:
  callq st_mk_app
  jmp subst_const_all__put⸩

def b7 : Program := ⸨prog|
subst_const_all__mk_lam:
  callq st_mk_lam
  jmp subst_const_all__put⸩

def b8 : Program := ⸨prog|
subst_const_all__let:
  movq 24(%r15,%r12,4), %rax
  movq %rax, 8(%rsp)
  cmpl %r12d, (%rsp)
  jae cl_exhausted
  cmpl %r12d, 4(%rsp)
  jae cl_exhausted
  cmpl %r12d, 8(%rsp)
  jae cl_exhausted
  movl %ebx, %edi
  movl %ebp, %esi
  movl (%rsp), %edx
  callq subst_const_all
  movl %eax, %r13d
  movl %ebx, %edi
  movl %ebp, %esi
  movl 4(%rsp), %edx
  callq subst_const_all
  movl %eax, 16(%rsp)
  movl %ebx, %edi
  movl %ebp, %esi
  movl 8(%rsp), %edx
  callq subst_const_all
  movl %eax, 20(%rsp)
  cmpl (%rsp), %r13d
  jne subst_const_all__let_mk
  movl 16(%rsp), %ecx
  cmpl 4(%rsp), %ecx
  jne subst_const_all__let_mk
  cmpl 8(%rsp), %eax
  jne subst_const_all__let_mk
  movl %r12d, %eax
  jmp subst_const_all__put⸩

def b9 : Program := ⸨prog|
subst_const_all__let_mk:
  movl %r13d, %edi
  movl 16(%rsp), %esi
  movl 20(%rsp), %edx
  callq st_mk_let
  jmp subst_const_all__put⸩

def b10 : Program := ⸨prog|
subst_const_all__proj:
  movq 24(%r15,%r12,4), %rax
  movq %rax, 8(%rsp)
  cmpl %r12d, 4(%rsp)
  jae cl_exhausted
  movl %ebx, %edi
  movl %ebp, %esi
  movl 4(%rsp), %edx
  callq subst_const_all
  cmpl 4(%rsp), %eax
  jne subst_const_all__proj_mk
  movl %r12d, %eax
  jmp subst_const_all__put⸩

def b11 : Program := ⸨prog|
subst_const_all__proj_mk:
  movl %eax, %edx
  movl (%rsp), %edi
  movq 8(%rsp), %rsi
  callq st_mk_proj⸩

def b12 : Program := ⸨prog|
subst_const_all__put:
  movl %eax, %r13d
  movabsq $11400714819323198485, %rax
  imulq %r12, %rax
  shrq $44, %rax
  andq $-16, %rax
  addq 928(%r14), %rax
  addq $15728640, %rax
  movq %r12, 0(%rax)
  movl 532(%r14), %ecx
  movq %r13, %rdx
  shlq $32, %rdx
  orq %rcx, %rdx
  movq %rdx, 8(%rax)
  movl %r13d, %eax⸩

def b13 : Program := ⸨prog|
subst_const_all__out:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b4q ++ b4d ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.subst_const_all := by rfl

end ConLecheX86.F2.Prove.F9.PinsC.SCA
