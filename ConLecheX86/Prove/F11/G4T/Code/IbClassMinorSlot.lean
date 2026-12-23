import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11G4T1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.G4T.Code.IbClassMinorSlot

/-- `ib_class_minor_slot:` (5 instructions). -/
def b0 : Program := ⸨prog|
ib_class_minor_slot:
  movl 0(%rdi), %ecx
  movq 8(%rdi), %r8
  xorl %r9d, %r9d
  xorl %eax, %eax
  xorl %r10d, %r10d⸩

/-- `ib_class_minor_slot__loop:` (12 instructions). -/
def b1 : Program := ⸨prog|
ib_class_minor_slot__loop:
  testq %rcx, %rcx
  je ib_class_minor_slot__done
  cmpl $1, 0(%r8)
  jne ib_class_minor_slot__next
  cmpl %esi, 12(%r8)
  jne ib_class_minor_slot__next
  cmpl %edx, 8(%r8)
  jne ib_class_minor_slot__next
  testq %r9, %r9
  jne ib_class_minor_slot__count
  movq 16(%r8), %rax
  movl 4(%r8), %r10d⸩

/-- `ib_class_minor_slot__count:` (1 instructions). -/
def b2 : Program := ⸨prog|
ib_class_minor_slot__count:
  addq $1, %r9⸩

/-- `ib_class_minor_slot__next:` (3 instructions). -/
def b3 : Program := ⸨prog|
ib_class_minor_slot__next:
  addq $24, %r8
  subq $1, %rcx
  jmp ib_class_minor_slot__loop⸩

/-- `ib_class_minor_slot__done:` (4 instructions). -/
def b4 : Program := ⸨prog|
ib_class_minor_slot__done:
  cmpq $1, %r9
  jne cl_reject
  movq %r10, %rdx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

set_option maxRecDepth 16384 in
/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F11G4T1.fn.ib_class_minor_slot := by rfl

end ConLecheX86.Prove.F11.G4T.Code.IbClassMinorSlot
