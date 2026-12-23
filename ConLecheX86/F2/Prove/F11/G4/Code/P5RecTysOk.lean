import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.G4.P5.CodeRto

/-- `ib_class_rec_tys_ok:` (15 instructions). -/
def b0 : Program := ⸨prog|
ib_class_rec_tys_ok:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq %rdi, 0(%rsp)
  movq %rsi, 8(%rsp)
  movq 64(%rsi), %rbx
  movl 8(%rsi), %ebp
  movq 32(%rdi), %rax
  movq 16(%rax), %r13
  imulq $16, %rbp, %rdi
  callq ib_alloc
  movq %rax, 16(%rsp)
  movq %rax, %r12⸩

/-- `ib_class_rec_tys_ok__loop:` (12 instructions). -/
def b1 : Program := ⸨prog|
ib_class_rec_tys_ok__loop:
  testq %rbp, %rbp
  je ib_class_rec_tys_ok__done
  movl 0(%r13), %eax
  movq 0(%rsp), %rcx
  movq 16(%rcx), %rdx
  imulq $64, %rax, %r8
  addq %rdx, %r8
  movl 16(%r8), %r9d
  cmpl $4294967295, %r9d
  jne ib_class_rec_tys_ok__tgt
  movq 8(%rsp), %r9
  movl 0(%r9), %r9d⸩

/-- `ib_class_rec_tys_ok__tgt:` (40 instructions). -/
def b2 : Program := ⸨prog|
ib_class_rec_tys_ok__tgt:
  cmpl 16(%rbx), %r9d
  jne cl_reject
  movl 0(%rcx), %r10d
  movq 32(%rcx), %r11
  movl 0(%r11), %r11d
  addq %r11, %r10
  movl 12(%rbx), %r11d
  cmpq %r10, %r11
  jne cl_reject
  movl 12(%r8), %r10d
  addq %r11, %r10
  movl 8(%rbx), %r11d
  cmpq %r10, %r11
  jne cl_reject
  movq %rcx, %rdi
  movl %eax, %esi
  callq ib_class_gen_rec_ty
  testq %rax, %rax
  je cl_exhausted
  movq %rax, 24(%rsp)
  movl 0(%rbx), %edi
  callq env_find
  testq %rax, %rax
  jne cl_reject
  movl 0(%rbx), %edi
  movq 24(%rbx), %rsi
  movl 24(%rsp), %edx
  callq lit_shape_ok
  testl %eax, %eax
  je cl_decline
  movq 24(%rbx), %rax
  movl 0(%rax), %esi
  leaq 4(%rax), %rdi
  callq ib_name_nodup
  testl %eax, %eax
  je cl_reject
  movq 24(%rsp), %rax
  movl 0(%r15,%rax,4), %eax
  testl $4294901760, %eax
  jne ib_class_rec_tys_ok__range⸩

/-- `ib_class_rec_tys_ok__fv:` (35 instructions). -/
def b3 : Program := ⸨prog|
ib_class_rec_tys_ok__fv:
  testl $256, %eax
  jne cl_exhausted
  movq 24(%rbx), %rdi
  movl 24(%rsp), %esi
  callq all_lparams_defined
  testl %eax, %eax
  je cl_reject
  movl 24(%rsp), %edi
  callq consts_resolve
  testl %eax, %eax
  je ib_class_rec_tys_ok__unres
  movl 24(%rsp), %edi
  xorl %esi, %esi
  xorl %edx, %edx
  callq infer
  movl %eax, %edi
  xorl %esi, %esi
  callq ensure_sort
  movl 4(%rbx), %edi
  movl 24(%rsp), %esi
  xorl %edx, %edx
  callq defeq
  testl %eax, %eax
  je cl_reject
  movl 0(%rbx), %eax
  movl 24(%rsp), %ecx
  movq 24(%rbx), %rdx
  movl %eax, 0(%r12)
  movl %ecx, 4(%r12)
  movq %rdx, 8(%r12)
  addq $48, %rbx
  addq $16, %r12
  addq $4, %r13
  subq $1, %rbp
  jmp ib_class_rec_tys_ok__loop⸩

/-- `ib_class_rec_tys_ok__done:` (7 instructions). -/
def b4 : Program := ⸨prog|
ib_class_rec_tys_ok__done:
  movq 16(%rsp), %rax
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_class_rec_tys_ok__range:` (12 instructions). -/
def b5 : Program := ⸨prog|
ib_class_rec_tys_ok__range:
  andl $4294901760, %eax
  cmpl $4294901760, %eax
  jne cl_exhausted
  xorl %edi, %edi
  movl $-1, %esi
  movl 24(%rsp), %edx
  callq has_loose_bvar_in
  testl %eax, %eax
  jne cl_exhausted
  movq 24(%rsp), %rax
  movl 0(%r15,%rax,4), %eax
  jmp ib_class_rec_tys_ok__fv⸩

/-- `ib_class_rec_tys_ok__unres:` (7 instructions). -/
def b6 : Program := ⸨prog|
ib_class_rec_tys_ok__unres:
  leaq 8288(%r14), %rdi
  movl $1, %esi
  movl 24(%rsp), %edx
  callq ib_mentions_any
  testl %eax, %eax
  jne cl_decline
  jmp cl_reject⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

set_option maxRecDepth 16384 in
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_class_rec_tys_ok := by rfl

end ConLecheX86.F2.Prove.F11.G4.P5.CodeRto
