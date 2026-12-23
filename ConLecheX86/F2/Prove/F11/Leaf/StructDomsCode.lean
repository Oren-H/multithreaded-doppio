import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Leaf.StructDomsCode

/-- `ib_check_struct_doms:` (9 instructions). -/
def b0 : Program := ⸨prog|
ib_check_struct_doms:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbp
  movq %rsi, %r12
  movq %rdx, %r13
  movq %rcx, %rbx⸩

/-- `ib_check_struct_doms__loop:` (7 instructions). -/
def b1 : Program := ⸨prog|
ib_check_struct_doms__loop:
  testq %r13, %r13
  je ib_check_struct_doms__yes
  subq $1, %r13
  movl (%rbp,%r13,4), %edi
  cmpb $2, (%r15,%rdi,4)
  jne ib_check_struct_doms__a
  movl 12(%r15,%rdi,4), %edi⸩

/-- `ib_check_struct_doms__a:` (4 instructions). -/
def b2 : Program := ⸨prog|
ib_check_struct_doms__a:
  movl (%r12,%r13,4), %esi
  cmpb $2, (%r15,%rsi,4)
  jne ib_check_struct_doms__b
  movl 12(%r15,%rsi,4), %esi⸩

/-- `ib_check_struct_doms__b:` (6 instructions). -/
def b3 : Program := ⸨prog|
ib_check_struct_doms__b:
  leaq (%rbx,%r13), %rdx
  callq defeq
  testl %eax, %eax
  jne ib_check_struct_doms__loop
  xorl %eax, %eax
  jmp ib_check_struct_doms__out⸩

/-- `ib_check_struct_doms__yes:` (1 instructions). -/
def b4 : Program := ⸨prog|
ib_check_struct_doms__yes:
  movl $1, %eax⸩

/-- `ib_check_struct_doms__out:` (6 instructions). -/
def b5 : Program := ⸨prog|
ib_check_struct_doms__out:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_check_struct_doms := by rfl

end ConLecheX86.F2.Prove.F11.Leaf.StructDomsCode
