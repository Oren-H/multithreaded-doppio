import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11G4T1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.G4T.Code.IbClassFieldsOf

/-- `ib_class_fields_of:` (22 instructions). -/
def b0 : Program := ⸨prog|
ib_class_fields_of:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $56, %rsp
  movq %rdi, 0(%rsp)
  movq %rsi, 8(%rsp)
  movq %rdx, 16(%rsp)
  movq %rcx, 24(%rsp)
  movq %r8, 32(%rsp)
  imulq $8, %r8, %rdi
  callq ib_alloc
  movq %rax, 48(%rsp)
  movq 0(%rsp), %rax
  movl 0(%rax), %edi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 40(%rsp)
  movq 0(%rsp), %rdx
  movl 0(%rdx), %ecx
  movq 48(%rdx), %rsi
  xorl %r8d, %r8d⸩

/-- `ib_class_fields_of__names:` (7 instructions). -/
def b1 : Program := ⸨prog|
ib_class_fields_of__names:
  cmpq %rcx, %r8
  je ib_class_fields_of__start
  movl 0(%rsi), %edx
  movl %edx, 0(%rax,%r8,4)
  addq $40, %rsi
  addq $1, %r8
  jmp ib_class_fields_of__names⸩

/-- `ib_class_fields_of__start:` (2 instructions). -/
def b2 : Program := ⸨prog|
ib_class_fields_of__start:
  xorl %ebx, %ebx
  movq 48(%rsp), %r12⸩

/-- `ib_class_fields_of__loop:` (7 instructions). -/
def b3 : Program := ⸨prog|
ib_class_fields_of__loop:
  cmpq 32(%rsp), %rbx
  je ib_class_fields_of__done
  movq 24(%rsp), %rax
  movl 0(%rax,%rbx,4), %r13d
  cmpb $2, 0(%r15,%r13,8)
  jne ib_class_fields_of__w
  movl 12(%r15,%r13,8), %r13d⸩

/-- `ib_class_fields_of__w:` (12 instructions). -/
def b4 : Program := ⸨prog|
ib_class_fields_of__w:
  movq 40(%rsp), %rdi
  movq 0(%rsp), %rax
  movl 0(%rax), %esi
  xorl %edx, %edx
  xorl %ecx, %ecx
  movl %r13d, %r8d
  callq ib_nest_occ
  movl %eax, %ebp
  movq 8(%rsp), %rsi
  movq 16(%rsp), %rcx
  xorl %r8d, %r8d
  xorl %r9d, %r9d⸩

/-- `ib_class_fields_of__hits:` (7 instructions). -/
def b5 : Program := ⸨prog|
ib_class_fields_of__hits:
  testq %rcx, %rcx
  je ib_class_fields_of__judge
  cmpl 0(%rsi), %ebx
  jne ib_class_fields_of__hnext
  testq %r8, %r8
  jne ib_class_fields_of__hcount
  movl 4(%rsi), %r9d⸩

/-- `ib_class_fields_of__hcount:` (1 instructions). -/
def b6 : Program := ⸨prog|
ib_class_fields_of__hcount:
  addq $1, %r8⸩

/-- `ib_class_fields_of__hnext:` (3 instructions). -/
def b7 : Program := ⸨prog|
ib_class_fields_of__hnext:
  addq $8, %rsi
  subq $1, %rcx
  jmp ib_class_fields_of__hits⸩

/-- `ib_class_fields_of__judge:` (7 instructions). -/
def b8 : Program := ⸨prog|
ib_class_fields_of__judge:
  testl %ebp, %ebp
  jne ib_class_fields_of__occ
  testq %r8, %r8
  jne cl_reject
  movl $0, 0(%r12)
  movl $0, 4(%r12)
  jmp ib_class_fields_of__next⸩

/-- `ib_class_fields_of__occ:` (8 instructions). -/
def b9 : Program := ⸨prog|
ib_class_fields_of__occ:
  cmpq $1, %r8
  jne cl_reject
  movl %r9d, %ebp
  movl %r13d, %edi
  callq ib_pi_binders
  addl $1, %ebp
  movl %ebp, 0(%r12)
  movl %ecx, 4(%r12)⸩

/-- `ib_class_fields_of__next:` (3 instructions). -/
def b10 : Program := ⸨prog|
ib_class_fields_of__next:
  addq $8, %r12
  addq $1, %rbx
  jmp ib_class_fields_of__loop⸩

/-- `ib_class_fields_of__done:` (7 instructions). -/
def b11 : Program := ⸨prog|
ib_class_fields_of__done:
  movq 48(%rsp), %rax
  addq $56, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11

set_option maxRecDepth 16384 in
/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F11G4T1.fn.ib_class_fields_of := by rfl

end ConLecheX86.Prove.F11.G4T.Code.IbClassFieldsOf
