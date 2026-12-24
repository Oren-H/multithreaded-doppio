import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.LitMajor

/-- `lit_major_to_ctor:` (7 instructions). -/
def b0 : Program := ⸨prog|
lit_major_to_ctor:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl %edi, %eax
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $9, %ecx
  je lit_major_to_ctor__nat
  retq⸩

/-- `lit_major_to_ctor__nat:` (15 instructions). -/
def b2 : Program := ⸨prog|
lit_major_to_ctor__nat:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movl %edi, %ebx
  movl $1, %edi
  callq lit_ok
  testl %eax, %eax
  je lit_major_to_ctor__keep
  testl $2048, 0(%r15,%rbx,4)
  jne lit_major_to_ctor__big
  movq 8(%r15,%rbx,4), %rdi
  testq %rdi, %rdi
  je lit_major_to_ctor__zero
  subq $1, %rdi
  callq st_mk_natlit⸩

/-- `lit_major_to_ctor__succ:` (4 instructions). -/
def b3 : Program := ⸨prog|
lit_major_to_ctor__succ:
  movl 8476(%r14), %edi
  movl %eax, %esi
  callq st_mk_app
  jmp lit_major_to_ctor__out⸩

/-- `lit_major_to_ctor__zero:` (2 instructions). -/
def b4 : Program := ⸨prog|
lit_major_to_ctor__zero:
  movl 8472(%r14), %eax
  jmp lit_major_to_ctor__out⸩

/-- `lit_major_to_ctor__keep:` (1 instructions). -/
def b5 : Program := ⸨prog|
lit_major_to_ctor__keep:
  movl %ebx, %eax⸩

/-- `lit_major_to_ctor__out:` (4 instructions). -/
def b6 : Program := ⸨prog|
lit_major_to_ctor__out:
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `lit_major_to_ctor__big:` (10 instructions). -/
def b7 : Program := ⸨prog|
lit_major_to_ctor__big:
  movl 8(%r15,%rbx,4), %r12d
  movq 8(%r15,%r12,4), %rdx
  movq %rsp, %rbp
  movq 72(%r14), %rsi
  addq $11, %rsi
  andq $-2, %rsi
  leaq (%rsi,%rdx,2), %rcx
  cmpq 80(%r14), %rcx
  ja lit_major_to_ctor__stack
  leaq (%r15,%rsi,4), %rsi⸩

/-- `lit_major_to_ctor__less:` (2 instructions). -/
def b8 : Program := ⸨prog|
lit_major_to_ctor__less:
  leaq 16(%r15,%r12,4), %rdi
  xorl %ecx, %ecx⸩

/-- `lit_major_to_ctor__borrow:` (8 instructions). -/
def b9 : Program := ⸨prog|
lit_major_to_ctor__borrow:
  movq (%rdi,%rcx,8), %rax
  subq $1, %rax
  movq %rax, (%rsi,%rcx,8)
  leaq 1(%rcx), %rcx
  jb lit_major_to_ctor__borrow
  leaq 4(%rcx), %r8
  cmpq %rdx, %r8
  ja lit_major_to_ctor__rest⸩

/-- `lit_major_to_ctor__four:` (12 instructions). -/
def b10 : Program := ⸨prog|
lit_major_to_ctor__four:
  movq (%rdi,%rcx,8), %rax
  movq %rax, (%rsi,%rcx,8)
  movq 8(%rdi,%rcx,8), %r9
  movq %r9, 8(%rsi,%rcx,8)
  movq 16(%rdi,%rcx,8), %r10
  movq %r10, 16(%rsi,%rcx,8)
  movq 24(%rdi,%rcx,8), %r11
  movq %r11, 24(%rsi,%rcx,8)
  movq %r8, %rcx
  addq $4, %r8
  cmpq %rdx, %r8
  jbe lit_major_to_ctor__four⸩

/-- `lit_major_to_ctor__rest:` (6 instructions). -/
def b11 : Program := ⸨prog|
lit_major_to_ctor__rest:
  cmpq %rdx, %rcx
  je lit_major_to_ctor__limbs_done
  movq (%rdi,%rcx,8), %rax
  movq %rax, (%rsi,%rcx,8)
  addq $1, %rcx
  jmp lit_major_to_ctor__rest⸩

/-- `lit_major_to_ctor__limbs_done:` (3 instructions). -/
def b12 : Program := ⸨prog|
lit_major_to_ctor__limbs_done:
  cmpq $0, -8(%rsi,%rdx,8)
  jne lit_major_to_ctor__kset
  subq $1, %rdx⸩

/-- `lit_major_to_ctor__kset:` (7 instructions). -/
def b13 : Program := ⸨prog|
lit_major_to_ctor__kset:
  cmpq $1, %rdx
  je lit_major_to_ctor__small
  movq %rsi, %rdi
  movq %rdx, %rsi
  callq st_mk_bignat
  movq %rbp, %rsp
  jmp lit_major_to_ctor__succ_kept⸩

/-- `lit_major_to_ctor__small:` (4 instructions). -/
def b14 : Program := ⸨prog|
lit_major_to_ctor__small:
  movq (%rsi), %rdi
  callq st_mk_natlit
  movq %rbp, %rsp
  jmp lit_major_to_ctor__succ_kept⸩

/-- `lit_major_to_ctor__succ_kept:` (14 instructions). -/
def b15 : Program := ⸨prog|
lit_major_to_ctor__succ_kept:
  movl 8476(%r14), %edi
  movl %eax, %esi
  callq st_mk_app
  movq 8(%r15,%r12,4), %rcx
  shlq $3, %rcx
  cmpq $134217728, %rcx
  ja lit_major_to_ctor__out
  movl %eax, %r12d
  movl %eax, %edi
  movl $0, %esi
  movl %ebx, %edx
  callq kr_x_put
  movl %r12d, %eax
  jmp lit_major_to_ctor__out⸩

/-- `lit_major_to_ctor__stack:` (10 instructions). -/
def b16 : Program := ⸨prog|
lit_major_to_ctor__stack:
  leaq 15(,%rdx,8), %rcx
  andq $-16, %rcx
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted
  cmpq %rcx, %rax
  jb cl_exhausted
  subq %rcx, %rsp
  movq %rsp, %rsi
  jmp lit_major_to_ctor__less⸩

/-- The text's blocks, in order. -/
def code : Program := b0 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16

end ConLecheX86.F2.Prove.F7.LitMajor
