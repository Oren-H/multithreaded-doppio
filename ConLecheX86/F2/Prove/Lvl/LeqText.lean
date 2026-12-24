import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP

namespace ConLecheX86.F2.Prove.Lvl.Leq

/-! ## The code -/

/-- `lvl_leq:` (22 instructions). -/
def b_leq0 : Program := ⸨prog|
lvl_leq:
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movl %esi, %ebp
  callq lvl_simplify
  movl %eax, %ebx
  movl %ebp, %edi
  callq lvl_simplify
  movl %eax, %ebp
  movl %eax, %esi
  movl %ebx, %edi
  callq lvl_flat
  testl %eax, %eax
  jne lvl_leq__form
  movl %ebp, %esi
  movl %ebx, %edi
  callq lvl_nf
  testl %eax, %eax
  je lvl_leq__split⸩

/-- `lvl_leq__form:` -/
def b_leq_form : Program := ⸨prog|
lvl_leq__form:
  andl $1, %eax
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

/-- `lvl_leq__split:` -/
def b_leq_split : Program := ⸨prog|
lvl_leq__split:
  movl %ebp, %esi
  movl %ebx, %edi
  xorl %edx, %edx
  movl $10000, %ecx
  addq $8, %rsp
  popq %rbp
  popq %rbx
  jmp lvl_leq_split⸩

/-- `lvl_leq` whole. -/
def b_leq : Program := b_leq0 ++ b_leq_form ++ b_leq_split

/-- `lvl_leq_core:` (22 instructions: the entry, then the probe of the answer table). -/
def b_core : Program := ⸨prog|
lvl_leq_core:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl %esi, %eax
  shlq $32, %rax
  orq %rdi, %rax
  movl %ecx, %ecx
  leaq (%rdx,%rcx), %r8
  shlq $20, %r8
  xorq %rax, %r8
  movabsq $11400714819323198485, %r9
  imulq %r9, %r8
  shrq $40, %r8
  andq $-32, %r8
  leaq 520093696(%r14,%r8), %r8
  cmpq %rax, 0(%r8)
  jne lvl_leq_core__miss
  cmpq %rdx, 8(%r8)
  jne lvl_leq_core__miss
  cmpl %ecx, 16(%r8)
  jne lvl_leq_core__miss
  movl 20(%r8), %eax
  retq⸩

/-- `lvl_leq_core__miss:` (13 instructions: the frame of a miss). -/
def b_c_miss : Program := ⸨prog|
lvl_leq_core__miss:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $56, %rsp
  movl %edi, %ebx
  movl %esi, %ebp
  movq %rdx, %r12
  movl %ecx, %r13d
  movq %r8, 24(%rsp)
  movq %rax, 32(%rsp)
  movq %r12, 40(%rsp)
  movq %r13, 48(%rsp)⸩

/-- `lvl_leq_core__top:` (7 instructions). -/
def b_c_top : Program := ⸨prog|
lvl_leq_core__top:
  testl %r13d, %r13d
  je lvl_leq_core__none
  subl $1, %r13d
  cmpb $16, 0(%r15,%rbx,4)
  jne lvl_leq_core__c2
  testq %r12, %r12
  jns lvl_leq_core__true⸩

/-- `lvl_leq_core__c2:` (4 instructions). -/
def b_c_c2 : Program := ⸨prog|
lvl_leq_core__c2:
  cmpb $16, 0(%r15,%rbp,4)
  jne lvl_leq_core__rest
  testq %r12, %r12
  js lvl_leq_core__false⸩

/-- `lvl_leq_core__rest:` (12 instructions). -/
def b_c_rest : Program := ⸨prog|
lvl_leq_core__rest:
  movzbl 0(%r15,%rbx,4), %eax
  movzbl 0(%r15,%rbp,4), %ecx
  cmpl $20, %eax
  jne lvl_leq_core__a3
  cmpl $20, %ecx
  jne lvl_leq_core__a2
  movl 8(%r15,%rbx,4), %edx
  cmpl 8(%r15,%rbp,4), %edx
  jne lvl_leq_core__false
  testq %r12, %r12
  jns lvl_leq_core__true
  jmp lvl_leq_core__false⸩

/-- `lvl_leq_core__a2:` (3 instructions). -/
def b_c_a2 : Program := ⸨prog|
lvl_leq_core__a2:
  cmpl $16, %ecx
  je lvl_leq_core__false
  jmp lvl_leq_core__a4⸩

/-- `lvl_leq_core__a3:` (7 instructions). -/
def b_c_a3 : Program := ⸨prog|
lvl_leq_core__a3:
  cmpl $16, %eax
  jne lvl_leq_core__a4
  cmpl $20, %ecx
  jne lvl_leq_core__a4
  testq %r12, %r12
  jns lvl_leq_core__true
  jmp lvl_leq_core__false⸩

/-- `lvl_leq_core__a4:` (5 instructions). -/
def b_c_a4 : Program := ⸨prog|
lvl_leq_core__a4:
  cmpl $17, %eax
  jne lvl_leq_core__a5
  movl 8(%r15,%rbx,4), %ebx
  subq $1, %r12
  jmp lvl_leq_core__top⸩

/-- `lvl_leq_core__a5:` (5 instructions). -/
def b_c_a5 : Program := ⸨prog|
lvl_leq_core__a5:
  cmpl $17, %ecx
  jne lvl_leq_core__a6
  movl 8(%r15,%rbp,4), %ebp
  addq $1, %r12
  jmp lvl_leq_core__top⸩

/-- `lvl_leq_core__a6:` (11 instructions). -/
def b_c_a6 : Program := ⸨prog|
lvl_leq_core__a6:
  cmpl $18, %eax
  jne lvl_leq_core__a7
  movl 8(%r15,%rbx,4), %edi
  movl %ebp, %esi
  movq %r12, %rdx
  movl %r13d, %ecx
  callq lvl_leq_core
  cmpl $1, %eax
  jne lvl_leq_core__out
  movl 12(%r15,%rbx,4), %ebx
  jmp lvl_leq_core__top⸩

/-- `lvl_leq_core__a7:` (13 instructions). -/
def b_c_a7 : Program := ⸨prog|
lvl_leq_core__a7:
  cmpl $18, %ecx
  jne lvl_leq_core__a9
  cmpl $19, %eax
  je lvl_leq_core__a9
  movl %ebx, %edi
  movl 8(%r15,%rbp,4), %esi
  movq %r12, %rdx
  movl %r13d, %ecx
  callq lvl_leq_core
  testl %eax, %eax
  jne lvl_leq_core__out
  movl 12(%r15,%rbp,4), %ebp
  jmp lvl_leq_core__top⸩

/-- `lvl_leq_core__a9:` (9 instructions). -/
def b_c_a9 : Program := ⸨prog|
lvl_leq_core__a9:
  cmpl $19, %eax
  jne lvl_leq_core__r1
  cmpl $19, %ecx
  jne lvl_leq_core__r1
  movq 8(%r15,%rbx,4), %rdx
  cmpq 8(%r15,%rbp,4), %rdx
  jne lvl_leq_core__r1
  testq %r12, %r12
  jns lvl_leq_core__true⸩

/-- `lvl_leq_core__r1:` (5 instructions). -/
def b_c_r1 : Program := ⸨prog|
lvl_leq_core__r1:
  cmpl $19, %eax
  jne lvl_leq_core__r2
  movl 12(%r15,%rbx,4), %edx
  cmpb $20, 0(%r15,%rdx,4)
  je lvl_leq_core__bycases⸩

/-- `lvl_leq_core__r2:` (5 instructions). -/
def b_c_r2 : Program := ⸨prog|
lvl_leq_core__r2:
  cmpl $19, %ecx
  jne lvl_leq_core__r3
  movl 12(%r15,%rbp,4), %edx
  cmpb $20, 0(%r15,%rdx,4)
  je lvl_leq_core__bycases⸩

/-- `lvl_leq_core__r3:` (8 instructions). -/
def b_c_r3 : Program := ⸨prog|
lvl_leq_core__r3:
  cmpl $19, %eax
  jne lvl_leq_core__r5
  movl 12(%r15,%rbx,4), %edx
  movzbl 0(%r15,%rdx,4), %esi
  cmpl $19, %esi
  je lvl_leq_core__r3do
  cmpl $18, %esi
  je lvl_leq_core__r4do⸩

/-- `lvl_leq_core__r5:` (9 instructions). -/
def b_c_r5 : Program := ⸨prog|
lvl_leq_core__r5:
  cmpl $19, %ecx
  jne lvl_leq_core__none
  movl 12(%r15,%rbp,4), %edx
  movzbl 0(%r15,%rdx,4), %esi
  cmpl $19, %esi
  je lvl_leq_core__r5do
  cmpl $18, %esi
  je lvl_leq_core__r6do
  jmp lvl_leq_core__none⸩

/-- `lvl_leq_core__r3do:` (9 instructions). -/
def b_c_r3do : Program := ⸨prog|
lvl_leq_core__r3do:
  movl %edx, 8(%rsp)
  movl 8(%r15,%rbx,4), %edi
  movl 12(%r15,%rdx,4), %esi
  callq st_mk_limax
  movl %eax, %edi
  movl 8(%rsp), %esi
  callq st_mk_lmax
  movl %eax, %ebx
  jmp lvl_leq_core__top⸩

/-- `lvl_leq_core__r4do:` (16 instructions). -/
def b_c_r4do : Program := ⸨prog|
lvl_leq_core__r4do:
  movl %edx, 8(%rsp)
  movl 8(%r15,%rbx,4), %edi
  movl 8(%r15,%rdx,4), %esi
  callq st_mk_limax
  movl %eax, 16(%rsp)
  movl 8(%rsp), %edx
  movl 8(%r15,%rbx,4), %edi
  movl 12(%r15,%rdx,4), %esi
  callq st_mk_limax
  movl %eax, %esi
  movl 16(%rsp), %edi
  callq st_mk_lmax
  movl %eax, %edi
  callq lvl_simplify
  movl %eax, %ebx
  jmp lvl_leq_core__top⸩

/-- `lvl_leq_core__r5do:` (9 instructions). -/
def b_c_r5do : Program := ⸨prog|
lvl_leq_core__r5do:
  movl %edx, 8(%rsp)
  movl 8(%r15,%rbp,4), %edi
  movl 12(%r15,%rdx,4), %esi
  callq st_mk_limax
  movl %eax, %edi
  movl 8(%rsp), %esi
  callq st_mk_lmax
  movl %eax, %ebp
  jmp lvl_leq_core__top⸩

/-- `lvl_leq_core__r6do:` (16 instructions). -/
def b_c_r6do : Program := ⸨prog|
lvl_leq_core__r6do:
  movl %edx, 8(%rsp)
  movl 8(%r15,%rbp,4), %edi
  movl 8(%r15,%rdx,4), %esi
  callq st_mk_limax
  movl %eax, 16(%rsp)
  movl 8(%rsp), %edx
  movl 8(%r15,%rbp,4), %edi
  movl 12(%r15,%rdx,4), %esi
  callq st_mk_limax
  movl %eax, %esi
  movl 16(%rsp), %edi
  callq st_mk_lmax
  movl %eax, %edi
  callq lvl_simplify
  movl %eax, %ebp
  jmp lvl_leq_core__top⸩

/-- `lvl_leq_core__bycases:` (48 instructions). -/
def b_c_bycases : Program := ⸨prog|
lvl_leq_core__bycases:
  movl %edx, 16(%rsp)
  movl 8(%r15,%rdx,4), %eax
  movl %eax, (%rsp)
  callq st_mk_lzero
  movl %eax, 4(%rsp)
  movq %rsp, %rdi
  leaq 4(%rsp), %rsi
  movl $1, %edx
  movl %ebx, %ecx
  callq lvl_subst_m
  movl %eax, %edi
  callq lvl_simplify
  movl %eax, 8(%rsp)
  movq %rsp, %rdi
  leaq 4(%rsp), %rsi
  movl $1, %edx
  movl %ebp, %ecx
  callq lvl_subst_m
  movl %eax, %edi
  callq lvl_simplify
  movl %eax, %esi
  movl 8(%rsp), %edi
  movq %r12, %rdx
  movl %r13d, %ecx
  callq lvl_leq_core
  cmpl $1, %eax
  jne lvl_leq_core__out
  movl 16(%rsp), %edi
  callq st_mk_lsucc
  movl %eax, 4(%rsp)
  movq %rsp, %rdi
  leaq 4(%rsp), %rsi
  movl $1, %edx
  movl %ebx, %ecx
  callq lvl_subst_m
  movl %eax, %edi
  callq lvl_simplify
  movl %eax, 8(%rsp)
  movq %rsp, %rdi
  leaq 4(%rsp), %rsi
  movl $1, %edx
  movl %ebp, %ecx
  callq lvl_subst_m
  movl %eax, %edi
  callq lvl_simplify
  movl %eax, %ebp
  movl 8(%rsp), %ebx
  jmp lvl_leq_core__top⸩

/-- `lvl_leq_core__true:` (2 instructions). -/
def b_c_true : Program := ⸨prog|
lvl_leq_core__true:
  movl $1, %eax
  jmp lvl_leq_core__out⸩

/-- `lvl_leq_core__false:` (2 instructions). -/
def b_c_false : Program := ⸨prog|
lvl_leq_core__false:
  xorl %eax, %eax
  jmp lvl_leq_core__out⸩

/-- `lvl_leq_core__none:` (1 instructions). -/
def b_c_none : Program := ⸨prog|
lvl_leq_core__none:
  movl $2, %eax⸩

/-- `lvl_leq_core__out:` (8 instructions: the write of the answer table's slot). -/
def b_c_out : Program := ⸨prog|
lvl_leq_core__out:
  movq 24(%rsp), %rcx
  movq 32(%rsp), %rdx
  movq %rdx, 0(%rcx)
  movq 40(%rsp), %rdx
  movq %rdx, 8(%rcx)
  movl 48(%rsp), %edx
  movl %edx, 16(%rcx)
  movl %eax, 20(%rcx)⸩

/-- `lvl_leq_core__ret:` (6 instructions). -/
def b_c_ret : Program := ⸨prog|
lvl_leq_core__ret:
  addq $56, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b_leq ++ b_core ++ b_c_miss ++ b_c_top ++ b_c_c2 ++ b_c_rest ++ b_c_a2 ++ b_c_a3 ++ b_c_a4 ++ b_c_a5 ++
  b_c_a6 ++ b_c_a7 ++ b_c_a9 ++ b_c_r1 ++ b_c_r2 ++ b_c_r3 ++ b_c_r5 ++ b_c_r3do ++ b_c_r4do ++ b_c_r5do ++
  b_c_r6do ++ b_c_bycases ++ b_c_true ++ b_c_false ++ b_c_none ++ b_c_out ++ b_c_ret

end ConLecheX86.F2.Prove.Lvl.Leq
