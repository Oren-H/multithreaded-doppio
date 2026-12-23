import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainer

/-- `ib_nest_container:` (24 instructions). -/
def b0 : Program := ⸨prog|
ib_nest_container:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movl %edi, %edi
  movq %rdi, 0(%rsp)
  callq env_find
  testq %rax, %rax
  je ib_nest_container__none
  cmpb $4, 0(%rax)
  jne ib_nest_container__none
  movl 24(%rax), %ecx
  movq %rcx, 32(%rsp)
  movl 36(%rax), %ecx
  leaq (%rdx,%rcx,8), %rbx
  movl 0(%rbx), %ebp
  leaq (%rbp,%rbp,2), %rdi
  shlq $3, %rdi
  addq $8, %rdi
  callq ib_alloc
  movq %rax, 24(%rsp)
  xorl %r12d, %r12d
  xorl %r13d, %r13d⸩

/-- `ib_nest_container__loop:` (43 instructions). -/
def b1 : Program := ⸨prog|
ib_nest_container__loop:
  cmpq %rbp, %r12
  jae ib_nest_container__done
  movl 4(%rbx,%r12,4), %edi
  callq env_find
  testq %rax, %rax
  je ib_nest_container__next
  cmpb $5, 0(%rax)
  jne ib_nest_container__next
  movq %rax, 8(%rsp)
  movq %rdx, 16(%rsp)
  movl 24(%rax), %edi
  movl 28(%rax), %ecx
  addq %rcx, %rdi
  movl 16(%rax), %esi
  callq ib_strip_pis_body
  testq %rax, %rax
  je ib_nest_container__next
  movl %eax, %edi
  callq spine_len
  cmpb $4, 0(%r15,%rdx,4)
  jne ib_nest_container__next
  movl 8(%r15,%rdx,4), %eax
  cmpq 0(%rsp), %rax
  jne ib_nest_container__next
  movq 24(%rsp), %rcx
  leaq (%r13,%r13,2), %rax
  leaq 8(%rcx,%rax,8), %rcx
  movq 8(%rsp), %rax
  movl 8(%rax), %edx
  movl %edx, 0(%rcx)
  movl 16(%rax), %edx
  movl %edx, 4(%rcx)
  movl 28(%rax), %edx
  movl %edx, 8(%rcx)
  movl $0, 12(%rcx)
  movl 12(%rax), %edx
  movq 16(%rsp), %rsi
  leaq (%rsi,%rdx,8), %rdx
  movq %rdx, 16(%rcx)
  testq %r13, %r13
  jne ib_nest_container__count
  movl 24(%rax), %edx
  movq %rdx, 32(%rsp)⸩

/-- `ib_nest_container__count:` (1 instructions). -/
def b2 : Program := ⸨prog|
ib_nest_container__count:
  addq $1, %r13⸩

/-- `ib_nest_container__next:` (2 instructions). -/
def b3 : Program := ⸨prog|
ib_nest_container__next:
  addq $1, %r12
  jmp ib_nest_container__loop⸩

/-- `ib_nest_container__done:` (4 instructions). -/
def b4 : Program := ⸨prog|
ib_nest_container__done:
  movq 24(%rsp), %rdx
  movq %r13, 0(%rdx)
  movq 32(%rsp), %rax
  jmp ib_nest_container__ret⸩

/-- `ib_nest_container__none:` (2 instructions). -/
def b5 : Program := ⸨prog|
ib_nest_container__none:
  movq $-1, %rax
  xorl %edx, %edx⸩

/-- `ib_nest_container__ret:` (6 instructions). -/
def b6 : Program := ⸨prog|
ib_nest_container__ret:
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- The code of `ib_nest_container`. -/
def code_ib_nest_container : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

def code : Program := code_ib_nest_container

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_nest_container := by rfl

end ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainer
