import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Leaf.FamTeleCode

/-- `ib_family_telescope:` (26 instructions). -/
def b0 : Program := ⸨prog|
ib_family_telescope:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movl 16(%rdi), %ebx
  movl 24(%rdi), %ebp
  movl 28(%rdi), %eax
  addq %rax, %rbp
  movq 944(%r14), %r12
  movl %ebx, %edi
  callq ib_pi_result
  cmpb $3, 0(%r15,%rax,4)
  je ib_family_telescope__stored
  movl %ebx, %edi
  movq %rbp, %rsi
  xorl %edx, %edx
  callq ib_whnf_tele
  movq %rdx, %rbx
  movl %eax, %edi
  callq st_mk_sort
  movq %rbx, %rdi
  movq %rbp, %rsi
  xorl %edx, %edx
  movl %eax, %ecx
  callq ib_close_tele
  movq %r12, 944(%r14)
  jmp ib_family_telescope__out⸩

/-- `ib_family_telescope__stored:` (1 instructions). -/
def b1 : Program := ⸨prog|
ib_family_telescope__stored:
  movl %ebx, %eax⸩

/-- `ib_family_telescope__out:` (4 instructions). -/
def b2 : Program := ⸨prog|
ib_family_telescope__out:
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_family_telescope := by rfl

end ConLecheX86.F2.Prove.F11.Leaf.FamTeleCode
