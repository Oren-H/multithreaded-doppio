import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11Nest2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.Nest.Code.IbNestHoles

/-- `ib_nest_holes:` (11 instructions). -/
def b0 : Program := ⸨prog|
ib_nest_holes:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movl 0(%rbx), %ebp
  leaq (,%rbp,4), %rdi
  callq ib_alloc
  movq %rax, %r13
  xorl %r12d, %r12d⸩

/-- `ib_nest_holes__loop:` (16 instructions). -/
def b1 : Program := ⸨prog|
ib_nest_holes__loop:
  cmpq %rbp, %r12
  jae ib_nest_holes__done
  movq 48(%rbx), %rax
  movl (%rax,%r12,4), %edx
  movq 32(%rbx), %rdi
  movl 4(%rbx), %esi
  callq ib_inst_pis_with
  testq %rax, %rax
  je ib_nest_holes__none
  movl %eax, %esi
  movl 4(%rbx), %edi
  addq %r12, %rdi
  callq st_mk_fvar
  movl %eax, (%r13,%r12,4)
  addq $1, %r12
  jmp ib_nest_holes__loop⸩

/-- `ib_nest_holes__done:` (3 instructions). -/
def b2 : Program := ⸨prog|
ib_nest_holes__done:
  movq %r13, 72(%rbx)
  movl $1, %eax
  jmp ib_nest_holes__ret⸩

/-- `ib_nest_holes__none:` (1 instructions). -/
def b3 : Program := ⸨prog|
ib_nest_holes__none:
  xorl %eax, %eax⸩

/-- `ib_nest_holes__ret:` (6 instructions). -/
def b4 : Program := ⸨prog|
ib_nest_holes__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- The code of `ib_nest_holes`. -/
def code_ib_nest_holes : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

def code : Program := code_ib_nest_holes

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F11Nest2.fn.ib_nest_holes := by rfl

end ConLecheX86.Prove.F11.Nest.Code.IbNestHoles
