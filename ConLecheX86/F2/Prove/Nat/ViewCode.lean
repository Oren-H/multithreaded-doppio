import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Nat.View

/-- `nat_view:` (7 instructions). -/
def b0 : Program := ⸨prog|
nat_view:
  testl $2048, (%r15,%rdi,4)
  jne nat_view__big
  leaq 8(%r15,%rdi,4), %rax
  xorl %edx, %edx
  cmpq $0, (%rax)
  je nat_view__done
  movl $1, %edx⸩

/-- `nat_view__done:` (1 instructions). -/
def b1 : Program := ⸨prog|
nat_view__done:
  retq⸩

/-- `nat_view__big:` (4 instructions). -/
def b2 : Program := ⸨prog|
nat_view__big:
  movq 8(%r15,%rdi,4), %rdx
  leaq 16(%r15,%rdx,4), %rax
  movq 8(%r15,%rdx,4), %rdx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.nat_view := by rfl

end ConLecheX86.F2.Prove.Nat.View
