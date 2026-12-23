import ConLecheX86Text.Version14
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.StreamRecTyCode

/-- `ib_stream_pre:` (24 instructions). -/
def b0 : Program := ⸨prog|
ib_stream_pre:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  movq %rbp, %rdi
  movq %r12, %rsi
  callq ib_stream_closed
  testl %eax, %eax
  je cl_reject
  movq %rbx, %rdi
  movq %rbp, %rsi
  callq all_lparams_defined
  testl %eax, %eax
  je cl_reject
  movq %rbp, %rdi
  callq consts_resolve
  testl %eax, %eax
  je ib_stream_pre__unres
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_stream_pre__unres:` (5 instructions). -/
def b1 : Program := ⸨prog|
ib_stream_pre__unres:
  movq %rbp, %rdi
  popq %r12
  popq %rbp
  popq %rbx
  jmp unres_class⸩

/-- `ib_rec_ty_check:` (38 instructions). -/
def b2 : Program := ⸨prog|
ib_rec_ty_check:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rsi, 16(%rsp)
  movq %rdx, %rbp
  movq %rcx, %r12
  movq %rdx, %rsi
  movq %rcx, %rdx
  callq ib_stream_pre
  movq %rbp, %rdi
  xorl %esi, %esi
  xorl %edx, %edx
  callq infer
  movq %rax, %rdi
  xorl %esi, %esi
  callq ensure_sort
  movq 16(%rsp), %rdi
  movq %rbp, %rsi
  xorl %edx, %edx
  callq ib_open_pis
  movq %rax, 0(%rsp)
  movq %rdx, %rbx
  movq 16(%rsp), %rdi
  movq %r12, %rsi
  xorl %edx, %edx
  callq ib_open_pis
  movq %rax, 8(%rsp)
  movq %rdx, %r12
  cmpq $0, 0(%rsp)
  je cl_reject
  testq %rax, %rax
  je cl_exhausted
  xorl %r13d, %r13d
  movq 16(%rsp), %rbp
  testq %rbp, %rbp
  je ib_rec_ty_check__body⸩

/-- `ib_rec_ty_check__dom:` (13 instructions). -/
def b3 : Program := ⸨prog|
ib_rec_ty_check__dom:
  movl (%rbx), %eax
  movl 12(%r15,%rax,4), %edi
  movl (%r12), %eax
  movl 12(%r15,%rax,4), %esi
  movq %r13, %rdx
  callq defeq
  testl %eax, %eax
  je cl_reject
  addq $4, %rbx
  addq $4, %r12
  incq %r13
  decq %rbp
  jne ib_rec_ty_check__dom⸩

/-- `ib_rec_ty_check__body:` (12 instructions). -/
def b4 : Program := ⸨prog|
ib_rec_ty_check__body:
  movq 0(%rsp), %rdi
  movq 8(%rsp), %rsi
  movq 16(%rsp), %rdx
  callq defeq
  testl %eax, %eax
  je cl_reject
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-- The blocks are the text's `ib_rec_ty_check.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.ib_rec_ty_check := by rfl

end ConLecheX86.F2.Prove.F11.StreamRecTyCode
