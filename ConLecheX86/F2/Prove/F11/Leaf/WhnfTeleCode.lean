import ConLecheX86Text.Version14
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Leaf.WhnfTeleCode

/-- `ib_whnf_tele:` (13 instructions). -/
def b0 : Program := ⸨prog|
ib_whnf_tele:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movl %edi, %ebx
  movq %rsi, %rbp
  movq %rdx, %r12
  movq %rdx, 0(%rsp)
  movq %rsi, %rdi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, %r13⸩

/-- `ib_whnf_tele__loop:` (25 instructions). -/
def b1 : Program := ⸨prog|
ib_whnf_tele__loop:
  movl %ebx, %edi
  movq %r12, %rsi
  callq whnf
  movzbl (%r15,%rax,4), %ecx
  cmpl $3, %ecx
  je ib_whnf_tele__sort
  cmpl $7, %ecx
  jne cl_reject
  testq %rbp, %rbp
  je cl_reject
  movl 4(%r15,%rax,4), %esi
  movl 8(%r15,%rax,4), %ebx
  movq %r12, %rcx
  subq 0(%rsp), %rcx
  movl %esi, (%r13,%rcx,4)
  movq %r12, %rdi
  callq st_mk_fvar
  movl %ebx, %edi
  movl %eax, %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %ebx
  addq $1, %r12
  subq $1, %rbp
  jmp ib_whnf_tele__loop⸩

/-- `ib_whnf_tele__sort:` (10 instructions). -/
def b2 : Program := ⸨prog|
ib_whnf_tele__sort:
  testq %rbp, %rbp
  jne cl_reject
  movl 8(%r15,%rax,4), %eax
  movq %r13, %rdx
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.ib_whnf_tele := by rfl

end ConLecheX86.F2.Prove.F11.Leaf.WhnfTeleCode
