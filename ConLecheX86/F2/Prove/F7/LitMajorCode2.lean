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

/-- `lit_major_to_ctor__big:` (14 instructions). -/
def b7 : Program := ⸨prog|
lit_major_to_ctor__big:
  movl 8(%r15,%rbx,4), %r12d
  movq 8(%r15,%r12,4), %rdx
  leaq 15(,%rdx,8), %rcx
  andq $-16, %rcx
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted
  cmpq %rcx, %rax
  jb cl_exhausted
  movq %rsp, %rbp
  subq %rcx, %rsp
  leaq 16(%r15,%r12,4), %rdi
  xorl %esi, %esi
  movl $1, %r8d⸩

/-- `lit_major_to_ctor__limb:` (10 instructions). -/
def b8 : Program := ⸨prog|
lit_major_to_ctor__limb:
  cmpq %rdx, %rsi
  je lit_major_to_ctor__limbs_done
  movq (%rdi,%rsi,8), %rax
  xorl %r9d, %r9d
  subq %r8, %rax
  adcq $0, %r9
  movq %rax, (%rsp,%rsi,8)
  movq %r9, %r8
  addq $1, %rsi
  jmp lit_major_to_ctor__limb⸩

/-- `lit_major_to_ctor__limbs_done:` (3 instructions). -/
def b9 : Program := ⸨prog|
lit_major_to_ctor__limbs_done:
  cmpq $0, -8(%rsp,%rdx,8)
  jne lit_major_to_ctor__kset
  subq $1, %rdx⸩

/-- `lit_major_to_ctor__kset:` (7 instructions). -/
def b10 : Program := ⸨prog|
lit_major_to_ctor__kset:
  cmpq $1, %rdx
  je lit_major_to_ctor__small
  movq %rsp, %rdi
  movq %rdx, %rsi
  callq st_mk_bignat
  movq %rbp, %rsp
  jmp lit_major_to_ctor__succ⸩

/-- `lit_major_to_ctor__small:` (4 instructions). -/
def b11 : Program := ⸨prog|
lit_major_to_ctor__small:
  movq (%rsp), %rdi
  callq st_mk_natlit
  movq %rbp, %rsp
  jmp lit_major_to_ctor__succ⸩

/-- The text's blocks, in order. -/
def code : Program := b0 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11

end ConLecheX86.F2.Prove.F7.LitMajor
