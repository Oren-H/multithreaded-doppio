import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11G4T1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.G4T.Code.IbClassesCtors

/-- `ib_classes_ctors:` (14 instructions). -/
def b0 : Program := ⸨prog|
ib_classes_ctors:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $120, %rsp
  movq %rdi, 0(%rsp)
  movq %rsi, 8(%rsp)
  movq %rdx, 16(%rsp)
  movq %rcx, 24(%rsp)
  movq %r8, 32(%rsp)
  leaq 0(,%r8,8), %rdi
  callq ib_alloc
  movq %rax, 40(%rsp)
  xorl %ebx, %ebx⸩

/-- `ib_classes_ctors__cls:` (14 instructions). -/
def b1 : Program := ⸨prog|
ib_classes_ctors__cls:
  cmpq 32(%rsp), %rbx
  je ib_classes_ctors__done
  imulq $64, %rbx, %r12
  addq 24(%rsp), %r12
  movl 56(%r12), %edi
  imulq $24, %rdi, %rdi
  addq $8, %rdi
  callq ib_alloc
  movl 56(%r12), %ecx
  movq %rcx, 0(%rax)
  movq 40(%rsp), %rdx
  movq %rax, 0(%rdx,%rbx,8)
  leaq 8(%rax), %r13
  xorl %ebp, %ebp⸩

/-- `ib_classes_ctors__ctor:` (15 instructions). -/
def b2 : Program := ⸨prog|
ib_classes_ctors__ctor:
  movl 56(%r12), %eax
  cmpq %rax, %rbp
  je ib_classes_ctors__cnext
  imulq $24, %rbp, %rax
  addq 32(%r12), %rax
  movq %rax, 48(%rsp)
  movl 60(%r12), %edi
  leaq 8(,%rdi,8), %rdi
  callq ib_alloc
  movq %rax, 56(%rsp)
  movq 48(%rsp), %rdx
  movl 0(%rdx), %edx
  movq 40(%r12), %rsi
  movl 60(%r12), %ecx
  xorl %r8d, %r8d⸩

/-- `ib_classes_ctors__filt:` (7 instructions). -/
def b3 : Program := ⸨prog|
ib_classes_ctors__filt:
  testq %rcx, %rcx
  je ib_classes_ctors__filtd
  movq 0(%rsi), %r9
  cmpl 8(%r9), %edx
  jne ib_classes_ctors__fnext
  movq %r9, 0(%rax,%r8,8)
  addq $1, %r8⸩

/-- `ib_classes_ctors__fnext:` (3 instructions). -/
def b4 : Program := ⸨prog|
ib_classes_ctors__fnext:
  addq $8, %rsi
  subq $1, %rcx
  jmp ib_classes_ctors__filt⸩

/-- `ib_classes_ctors__filtd:` (78 instructions). -/
def b5 : Program := ⸨prog|
ib_classes_ctors__filtd:
  testq %r8, %r8
  je cl_exhausted
  movq %r8, 64(%rsp)
  movq 0(%rax), %rax
  movl 32(%rax), %eax
  movq %rax, 104(%rsp)
  movq 16(%rsp), %rdi
  movq %rbx, %rsi
  movq 48(%rsp), %rax
  movl 0(%rax), %edx
  callq ib_class_minor_slot
  movq %rax, 72(%rsp)
  movq %rdx, 80(%rsp)
  movq 48(%rsp), %rax
  movl 8(%rax), %edi
  movq 104(%rsp), %rsi
  movq 0(%rsp), %rax
  movl 12(%rax), %edx
  movl 0(%rax), %ecx
  addq %rcx, %rdx
  callq ib_open_pis
  testq %rax, %rax
  je cl_exhausted
  movq %rdx, 88(%rsp)
  movq 0(%rsp), %rdi
  movq 72(%rsp), %rsi
  movq 80(%rsp), %rdx
  movq 88(%rsp), %rcx
  movq 48(%rsp), %rax
  movl 8(%rax), %r8d
  callq ib_class_fields_of
  movq %rax, 96(%rsp)
  movl $64, %edi
  callq ib_alloc
  movq %rax, 112(%rsp)
  movq 0(%rsp), %rcx
  movq %rcx, 0(%rax)
  movq 8(%rsp), %rcx
  movq %rcx, 8(%rax)
  movq 32(%rsp), %rcx
  movl %ecx, 16(%rax)
  movq 48(%rsp), %rcx
  movl 8(%rcx), %ecx
  movl %ecx, 20(%rax)
  movq 24(%rsp), %rcx
  movq %rcx, 24(%rax)
  movq 88(%rsp), %rcx
  movq %rcx, 32(%rax)
  movq 56(%rsp), %rcx
  movq %rcx, 40(%rax)
  movq 64(%rsp), %rcx
  movq %rcx, 48(%rax)
  movq 96(%rsp), %rcx
  movq %rcx, 56(%rax)
  movq %rax, %rdi
  callq ib_class_fields_agree
  movq %r12, %rdi
  movq 48(%rsp), %rsi
  callq ib_target_ctor_at
  movq 24(%r12), %rdi
  movl 8(%r12), %esi
  movl %eax, %edx
  callq ib_inst_pis_with
  testq %rax, %rax
  je cl_exhausted
  movq 48(%rsp), %rcx
  movl 0(%rcx), %edx
  movl %edx, 0(%r13)
  movl 8(%rcx), %edx
  movl %edx, 4(%r13)
  movl %eax, 8(%r13)
  movq 104(%rsp), %rax
  movl %eax, 12(%r13)
  movq 96(%rsp), %rax
  movq %rax, 16(%r13)
  addq $24, %r13
  addq $1, %rbp
  jmp ib_classes_ctors__ctor⸩

/-- `ib_classes_ctors__cnext:` (2 instructions). -/
def b6 : Program := ⸨prog|
ib_classes_ctors__cnext:
  addq $1, %rbx
  jmp ib_classes_ctors__cls⸩

/-- `ib_classes_ctors__done:` (7 instructions). -/
def b7 : Program := ⸨prog|
ib_classes_ctors__done:
  movq 40(%rsp), %rax
  addq $120, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

set_option maxRecDepth 16384 in
/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F11G4T1.fn.ib_classes_ctors := by rfl

end ConLecheX86.Prove.F11.G4T.Code.IbClassesCtors
