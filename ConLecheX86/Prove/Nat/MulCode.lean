import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.NatMul1

open Kraken.X64.Parser

namespace ConLecheX86.Prove.Nat.Mul

/-- `nat_mul:` (9 instructions). -/
def b0 : Program := ⸨prog|
nat_mul:
  leaq (%rsi,%rcx), %rax
  cmpq %rax, %r9
  jb nat_mul__nofit
  testq %rsi, %rsi
  je nat_mul__zero
  testq %rcx, %rcx
  je nat_mul__zero
  movq %rdx, %r9
  xorl %r10d, %r10d⸩

/-- `nat_mul__clear:` (5 instructions). -/
def b1 : Program := ⸨prog|
nat_mul__clear:
  cmpq %rax, %r10
  jae nat_mul__cleared
  movq $0, (%r8,%r10,8)
  incq %r10
  jmp nat_mul__clear⸩

/-- `nat_mul__cleared:` (1 instructions). -/
def b2 : Program := ⸨prog|
nat_mul__cleared:
  pushq %rax⸩

/-- `nat_mul__row:` (2 instructions). -/
def b3 : Program := ⸨prog|
nat_mul__row:
  xorl %r10d, %r10d
  xorl %r11d, %r11d⸩

/-- `nat_mul__col:` (11 instructions). -/
def b4 : Program := ⸨prog|
nat_mul__col:
  cmpq %rcx, %r10
  jae nat_mul__col_done
  movq (%r9,%r10,8), %rax
  mulq (%rdi)
  addq %r11, %rax
  adcq $0, %rdx
  addq %rax, (%r8,%r10,8)
  adcq $0, %rdx
  movq %rdx, %r11
  incq %r10
  jmp nat_mul__col⸩

/-- `nat_mul__col_done:` (9 instructions). -/
def b5 : Program := ⸨prog|
nat_mul__col_done:
  movq %r11, (%r8,%rcx,8)
  addq $8, %rdi
  addq $8, %r8
  decq %rsi
  jne nat_mul__row
  cmpq $0, -8(%r8,%rcx,8)
  popq %rax
  jne nat_mul__done
  decq %rax⸩

/-- `nat_mul__done:` (1 instructions). -/
def b6 : Program := ⸨prog|
nat_mul__done:
  retq⸩

/-- `nat_mul__zero:` (2 instructions). -/
def b7 : Program := ⸨prog|
nat_mul__zero:
  xorl %eax, %eax
  retq⸩

/-- `nat_mul__nofit:` (2 instructions). -/
def b8 : Program := ⸨prog|
nat_mul__nofit:
  movq $-1, %rax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.NatMul1.fn.nat_mul := by rfl

end ConLecheX86.Prove.Nat.Mul
