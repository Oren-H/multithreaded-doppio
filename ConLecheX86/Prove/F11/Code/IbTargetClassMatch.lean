import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11Class1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.Code.IbTargetClassMatch

/-- `ib_target_class_match:` (22 instructions). -/
def b0 : Program := ⸨prog|
ib_target_class_match:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq %rdi, %rbx
  movq %rdx, %rbp
  movq %rsi, 0(%rsp)
  movq %r8, 8(%rsp)
  movq %r9, 16(%rsp)
  movl 4(%rbp), %edi
  movl %ecx, %esi
  callq lvl_equiv_list
  cmpl $1, %eax
  jne ib_target_class_match__false
  movq 944(%r14), %rax
  movq %rax, 24(%rsp)
  movl 0(%rbx), %edi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 32(%rsp)
  xorl %r12d, %r12d⸩

/-- `ib_target_class_match__holes:` (12 instructions). -/
def b1 : Program := ⸨prog|
ib_target_class_match__holes:
  movl 0(%rbx), %eax
  cmpq %rax, %r12
  je ib_target_class_match__pd
  movl 20(%rbp), %edi
  addq %r12, %rdi
  movq 0(%rsp), %rax
  movl 0(%rax,%r12,4), %esi
  callq st_mk_fvar
  movq 32(%rsp), %rcx
  movl %eax, 0(%rcx,%r12,4)
  addq $1, %r12
  jmp ib_target_class_match__holes⸩

/-- `ib_target_class_match__pd:` (9 instructions). -/
def b2 : Program := ⸨prog|
ib_target_class_match__pd:
  movq %rbx, %rdi
  movq 32(%rsp), %rsi
  movq %rbp, %rdx
  movq 8(%rsp), %rcx
  movq 16(%rsp), %r8
  callq ib_target_params_defeq
  movq 24(%rsp), %rcx
  movq %rcx, 944(%r14)
  jmp ib_target_class_match__ret⸩

/-- `ib_target_class_match__false:` (1 instructions). -/
def b3 : Program := ⸨prog|
ib_target_class_match__false:
  xorl %eax, %eax⸩

/-- `ib_target_class_match__ret:` (6 instructions). -/
def b4 : Program := ⸨prog|
ib_target_class_match__ret:
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

end ConLecheX86.Prove.F11.Code.IbTargetClassMatch
