import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.MaskTop

set_option maxRecDepth 8192

/-- `proj_mask:` (16 instructions). -/
def b_entry : Program := ⸨prog|
proj_mask:
  movq %rsi, %rcx
  shlq $48, %rcx
  orq %rdi, %rcx
  movabsq $11400714819323198485, %rax
  imulq %rcx, %rax
  shrq $49, %rax
  leaq 2850816(%r14,%rax,8), %r9
  movq (%r9), %rax
  cmpl %edi, %eax
  jne proj_mask__make
  shrq $32, %rax
  movl %eax, %ecx
  shrl $27, %ecx
  cmpl %esi, %ecx
  jne proj_mask__make
  retq⸩

/-- `proj_mask__make:` (32 instructions). -/
def b_make : Program := ⸨prog|
proj_mask__make:
  cmpw $0, 2(%r15,%rdi,4)
  jne proj_mask__none
  movq 680(%r14), %r10
  leaq 16384(%r10), %rax
  cmpq 688(%r14), %rax
  ja proj_mask__none
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rax, 680(%r14)
  movq %r10, %rbp
  movq $40, 0(%rbp)
  leaq 16128(%rbp), %rax
  movq %rax, 32(%rbp)
  movq $0, 8(%rbp)
  movq $1024, 16(%rbp)
  movq $0, 24(%rbp)
  movl %edi, %ebx
  movq %rsi, %r12
  shlq $27, %r12
  movq %r9, %r13
  movq %rsi, %rdx
  movq %rbp, %rsi
  callq proj_mask_walk
  movl 8(%rbp), %ecx
  testl %eax, %eax
  jne proj_mask__keep
  movl $117440512, %ecx
  cmpq $0, 24(%rbp)
  jne proj_mask__wait⸩

/-- `proj_mask__keep:` (9 instructions). -/
def b_keep : Program := ⸨prog|
proj_mask__keep:
  orq %r12, %rcx
  movq %rcx, %rax
  movq %rbp, 680(%r14)
  testl $1024, 0(%r15,%rbx,4)
  jne proj_mask__out
  shlq $32, %rcx
  orq %rbx, %rcx
  movq %rcx, (%r13)
  jmp proj_mask__out⸩

/-- `proj_mask__wait:` (2 instructions). -/
def b_wait : Program := ⸨prog|
proj_mask__wait:
  movl %ecx, %eax
  movq %rbp, 680(%r14)⸩

/-- `proj_mask__out:` (6 instructions). -/
def b_out : Program := ⸨prog|
proj_mask__out:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `proj_mask__none:` (2 instructions). -/
def b_none : Program := ⸨prog|
proj_mask__none:
  movl $117440512, %eax
  retq⸩

/-- `proj_mask`: its blocks in the order of the file. -/
def code : Program := b_entry ++ b_make ++ b_keep ++ b_wait ++ b_out ++ b_none

end ConLecheX86.F2.Prove.F7.MaskTop
