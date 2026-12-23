import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.Ira.Code
open_if_ns ConLecheX86.Prove.F7.Ira.Code ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `iota_rec_at:` (37 instructions). -/
def b0 : Program := ⸨prog|
iota_rec_at:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rsp, %rbp
  movq %rsi, 16(%rbp)
  movl %edi, %ebx
  callq spine_len
  cmpb $4, 0(%r15,%rdx,4)
  jne iota_rec_at__none
  movq %rax, %r12
  movq %rdx, %r13
  movl 8(%r15,%rdx,4), %edi
  callq env_find
  testq %rax, %rax
  je iota_rec_at__none
  cmpb $6, 0(%rax)
  jne iota_rec_at__none
  movq %rax, 0(%rbp)
  movq %rdx, 8(%rbp)
  movl 24(%rax), %ecx
  addq $1, %rcx
  cmpq %rcx, %r12
  jne iota_rec_at__none
  movl 12(%rax), %ecx
  movl (%rdx,%rcx,8), %ecx
  movl 12(%r15,%r13,4), %eax
  cmpl 8(%r15,%rax,4), %ecx
  jne iota_rec_at__none
  leaq 15(,%r12,4), %rcx
  andq $-16, %rcx
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted⸩

/-- `iota_rec_at__room:` (15 instructions). -/
def b1 : Program := ⸨prog|
iota_rec_at__room:
  cmpq %rcx, %rax
  jb cl_exhausted
  subq %rcx, %rsp
  movl %ebx, %edi
  movq %rsp, %rsi
  movq %r12, %rdx
  callq spine_fill
  movq 0(%rbp), %rdi
  movq 8(%rbp), %rsi
  movl 12(%r15,%r13,4), %edx
  movq %rsp, %rcx
  movq %r12, %r8
  movq 16(%rbp), %r9
  callq iota_rec
  jmp iota_rec_at__ret⸩

/-- `iota_rec_at__none:` (1 instructions). -/
def b2 : Program := ⸨prog|
iota_rec_at__none:
  xorl %eax, %eax⸩

/-- `iota_rec_at__ret:` (7 instructions). -/
def b3 : Program := ⸨prog|
iota_rec_at__ret:
  movq %rbp, %rsp
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code_iota_rec_at : Program := b0 ++ b1 ++ b2 ++ b3

def code : Program := code_iota_rec_at

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.iota_rec_at := by rfl

end ConLecheX86.F2.Prove.F7.Ira.Code
