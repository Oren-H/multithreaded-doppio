import ConLecheX86Text.F2
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree

/-- `ib_class_fields_agree:` (7 instructions). -/
def b0 : Program := ⸨prog|
ib_class_fields_agree:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdi, %rbx
  xorl %r12d, %r12d⸩

/-- `ib_class_fields_agree__loop:` (15 instructions). -/
def b1 : Program := ⸨prog|
ib_class_fields_agree__loop:
  movl 20(%rbx), %eax
  cmpq %rax, %r12
  je ib_class_fields_agree__done
  imulq $8, %r12, %rax
  addq 56(%rbx), %rax
  movl 0(%rax), %ebp
  testl %ebp, %ebp
  je ib_class_fields_agree__next
  movl 4(%rax), %r13d
  subl $1, %ebp
  movq 32(%rbx), %rax
  movl 0(%rax,%r12,4), %esi
  cmpb $2, 0(%r15,%rsi,4)
  jne ib_class_fields_agree__strip
  movl 12(%r15,%rsi,4), %esi⸩

/-- `ib_class_fields_agree__strip:` (12 instructions). -/
def b2 : Program := ⸨prog|
ib_class_fields_agree__strip:
  movq %r13, %rdi
  callq ib_strip_pis
  testq %rax, %rax
  je cl_exhausted
  movq %rax, 0(%rsp)
  movq %rdx, 8(%rsp)
  movq 24(%rbx), %rdi
  movl 16(%rbx), %esi
  movl %ebp, %edx
  callq ib_tmaj_at
  movq %rax, %rbp
  movq 0(%rsp), %rcx⸩

/-- `ib_class_fields_agree__spine:` (4 instructions). -/
def b3 : Program := ⸨prog|
ib_class_fields_agree__spine:
  cmpb $5, 0(%r15,%rcx,4)
  jne ib_class_fields_agree__head
  movl 4(%r15,%rcx,4), %ecx
  jmp ib_class_fields_agree__spine⸩

/-- `ib_class_fields_agree__head:` (12 instructions). -/
def b4 : Program := ⸨prog|
ib_class_fields_agree__head:
  cmpb $4, 0(%r15,%rcx,4)
  jne cl_reject
  movl 8(%r15,%rcx,4), %ecx
  cmpl 0(%rbp), %ecx
  jne cl_reject
  movq %rbx, %rdi
  movq %rbp, %rsi
  movq 8(%rsp), %rdx
  movq %r13, %rcx
  movq 0(%rsp), %r8
  movq %r12, %r9
  callq ib_class_nodes_agree⸩

/-- `ib_class_fields_agree__next:` (2 instructions). -/
def b5 : Program := ⸨prog|
ib_class_fields_agree__next:
  addq $1, %r12
  jmp ib_class_fields_agree__loop⸩

/-- `ib_class_fields_agree__done:` (6 instructions). -/
def b6 : Program := ⸨prog|
ib_class_fields_agree__done:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `ib_class_nodes_agree:` (14 instructions). -/
def b7 : Program := ⸨prog|
ib_class_nodes_agree:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdi, 0(%rsp)
  movq %r9, 8(%rsp)
  movq %rsi, %rbx
  movq %rdx, %rbp
  shlq $32, %r8
  orq %r8, %rcx
  movq %rcx, 16(%rsp)
  movq 40(%rdi), %r12
  movq 48(%rdi), %r13⸩

/-- `ib_class_nodes_agree__eloop:` (29 instructions). -/
def b8 : Program := ⸨prog|
ib_class_nodes_agree__eloop:
  testq %r13, %r13
  je ib_class_nodes_agree__done
  movq 0(%rsp), %rax
  movq 32(%rax), %rdi
  movl 20(%rax), %esi
  movq 0(%r12), %rdx
  movl 32(%rdx), %edx
  callq ib_target_pi_doms_with
  testq %rax, %rax
  je cl_reject
  movq 8(%rsp), %rax
  movl 0(%rdx,%rax,4), %r9d
  shlq $32, %r9
  movq 16(%rsp), %r8
  movq %r8, %rax
  shrq $32, %rax
  orq %rax, %r9
  movl %r8d, %r8d
  movq 0(%rsp), %rax
  movq 0(%rax), %rdi
  movq 8(%rax), %rsi
  movq %rbx, %rdx
  movq %rbp, %rcx
  callq ib_target_k53
  testl %eax, %eax
  je cl_reject
  addq $8, %r12
  subq $1, %r13
  jmp ib_class_nodes_agree__eloop⸩

/-- `ib_class_nodes_agree__done:` (6 instructions). -/
def b9 : Program := ⸨prog|
ib_class_nodes_agree__done:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9

set_option maxRecDepth 16384 in
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_class_fields_agree := by rfl

end ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree
