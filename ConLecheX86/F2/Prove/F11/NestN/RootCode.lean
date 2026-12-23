import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.NestN.RootCode

/-- `ib_nest_root:` (32 instructions). -/
def b0 : Program := ⸨prog|
ib_nest_root:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  subq $136, %rsp
  movq %rdi, 0(%rsp)
  leaq 80(%rdi), %rax
  movq %rax, 8(%rsp)
  movl 4(%rdi), %eax
  movl 0(%rdi), %r8d
  leaq (%rax,%r8), %r9
  movq %r9, 16(%rsp)
  movl 60(%rdi), %r9d
  movq %r9, 24(%rsp)
  movq 32(%rdi), %r9
  movq %r9, 32(%rsp)
  movq %rax, 40(%rsp)
  movq 8(%rdi), %r10
  movq %r10, 48(%rsp)
  movq %r8, 56(%rsp)
  movq 72(%rdi), %r10
  movq %r10, 64(%rsp)
  movq $0, 72(%rsp)
  movq $1, 80(%rsp)
  leaq 88(%rsp), %rdi
  movq $1, 0(%rdi)
  movq %r9, 8(%rdi)
  movq %rax, 16(%rdi)
  movq %r10, 24(%rdi)
  movq %r8, 32(%rdi)
  movq %rsp, %rdi
  callq ib_nest_ctors
  addq $136, %rsp
  retq⸩

def code : Program := b0

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_nest_root := by rfl

end ConLecheX86.F2.Prove.F11.NestN.RootCode
