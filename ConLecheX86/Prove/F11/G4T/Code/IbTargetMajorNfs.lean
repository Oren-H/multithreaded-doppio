import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11G4T1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.G4T.Code.IbTargetMajorNfs

/-- `ib_target_major_nfs:` (14 instructions). -/
def b0 : Program := ⸨prog|
ib_target_major_nfs:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdi, %rbx
  movq %rdx, %rbp
  movq %rsi, 0(%rsp)
  movq %rcx, 8(%rsp)
  movq %r8, %r12
  leaq 0(,%r8,8), %rdi
  callq ib_alloc
  leaq 0(%rax,%r12,8), %r13
  movq %r13, 16(%rsp)⸩

/-- `ib_target_major_nfs__loop:` (8 instructions). -/
def b1 : Program := ⸨prog|
ib_target_major_nfs__loop:
  testq %r12, %r12
  je ib_target_major_nfs__done
  subq $1, %r12
  movq 8(%rsp), %rax
  movq 0(%rax,%r12,8), %rdx
  movl 8(%rdx), %ecx
  movq 32(%rbp), %rsi
  movl 56(%rbp), %edi⸩

/-- `ib_target_major_nfs__any:` (7 instructions). -/
def b2 : Program := ⸨prog|
ib_target_major_nfs__any:
  testq %rdi, %rdi
  je ib_target_major_nfs__loop
  cmpl 0(%rsi), %ecx
  je ib_target_major_nfs__match
  addq $24, %rsi
  subq $1, %rdi
  jmp ib_target_major_nfs__any⸩

/-- `ib_target_major_nfs__match:` (14 instructions). -/
def b3 : Program := ⸨prog|
ib_target_major_nfs__match:
  movl 12(%rdx), %ecx
  movq 16(%rdx), %r8
  movl 24(%rdx), %r9d
  movq %rbx, %rdi
  movq 0(%rsp), %rsi
  movq %rbp, %rdx
  callq ib_target_class_match
  testl %eax, %eax
  je ib_target_major_nfs__loop
  movq 8(%rsp), %rax
  movq 0(%rax,%r12,8), %rax
  subq $8, %r13
  movq %rax, 0(%r13)
  jmp ib_target_major_nfs__loop⸩

/-- `ib_target_major_nfs__done:` (10 instructions). -/
def b4 : Program := ⸨prog|
ib_target_major_nfs__done:
  movq %r13, %rax
  movq 16(%rsp), %rdx
  subq %r13, %rdx
  shrq $3, %rdx
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

set_option maxRecDepth 16384 in
/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F11G4T1.fn.ib_target_major_nfs := by rfl

end ConLecheX86.Prove.F11.G4T.Code.IbTargetMajorNfs
