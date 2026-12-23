import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Lvl.Zww
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Lvl.Zww

/-! ## The code (the reader's reading of the text, by `rfl`) -/

/-- `lvl_zero_where_zero:` (14 instructions). -/
def z0 : Program := ⸨prog|
lvl_zero_where_zero:
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movl %edi, %ebx
  movl %esi, %ebp
  callq lvl_zeroness
  testl %eax, %eax
  je lvl_zero_where_zero__one
  movl %ebp, %edi
  movl %ebx, %esi
  addq $8, %rsp
  popq %rbp
  popq %rbx
  jmp lvl_zww_all⸩

/-- `lvl_zero_where_zero__one:` (5 instructions). -/
def z1 : Program := ⸨prog|
lvl_zero_where_zero__one:
  movl $1, %eax
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

/-- `lvl_zww_all:` (10 instructions): the guard, the list's frame, the walk. -/
def a0 : Program := ⸨prog|
lvl_zww_all:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %r12
  subq $262144, %rsp
  movq %rsp, %r12
  movl $0, 0(%r12)
  callq lvl_zww_all_go
  addq $262144, %rsp
  popq %r12
  retq⸩

/-- `lvl_zww_all_go:` (7 instructions). -/
def g0 : Program := ⸨prog|
lvl_zww_all_go:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movl %edi, %ebx
  movl %esi, %ebp⸩

/-- `lvl_zww_all_go__loop:` (12 instructions). -/
def g1 : Program := ⸨prog|
lvl_zww_all_go__loop:
  movzbl 0(%r15,%rbx,4), %eax
  cmpl $18, %eax
  je lvl_zww_all_go__max
  cmpl $19, %eax
  je lvl_zww_all_go__imax
  cmpl $20, %eax
  je lvl_zww_all_go__param
  cmpl $16, %eax
  je lvl_zww_all_go__true
  cmpl $17, %eax
  je lvl_zww_all_go__false
  jmp cl_exhausted⸩

/-- `lvl_zww_all_go__imax:` (2 instructions). -/
def g2 : Program := ⸨prog|
lvl_zww_all_go__imax:
  movl 12(%r15,%rbx,4), %ebx
  jmp lvl_zww_all_go__loop⸩

/-- `lvl_zww_all_go__max:` (7 instructions). -/
def g3 : Program := ⸨prog|
lvl_zww_all_go__max:
  movl 8(%r15,%rbx,4), %edi
  movl %ebp, %esi
  callq lvl_zww_all_go
  testl %eax, %eax
  je lvl_zww_all_go__out
  movl 12(%r15,%rbx,4), %ebx
  jmp lvl_zww_all_go__loop⸩

/-- `lvl_zww_all_go__param:` (1 instruction). -/
def g4 : Program := ⸨prog|
lvl_zww_all_go__param:
  movl 0(%r12), %ecx⸩

/-- `lvl_zww_all_go__seek:` (6 instructions). -/
def g5 : Program := ⸨prog|
lvl_zww_all_go__seek:
  testl %ecx, %ecx
  je lvl_zww_all_go__ask
  cmpl %ebx, 0(%r12,%rcx,4)
  je lvl_zww_all_go__true
  subl $1, %ecx
  jmp lvl_zww_all_go__seek⸩

/-- `lvl_zww_all_go__ask:` (12 instructions). -/
def g6 : Program := ⸨prog|
lvl_zww_all_go__ask:
  movl %ebp, %edi
  movl %ebx, %esi
  callq lvl_zww_has
  testl %eax, %eax
  je lvl_zww_all_go__out
  movl 0(%r12), %ecx
  addl $1, %ecx
  cmpl $65536, %ecx
  jae lvl_zww_all_go__out
  movl %ecx, 0(%r12)
  movl %ebx, 0(%r12,%rcx,4)
  jmp lvl_zww_all_go__out⸩

/-- `lvl_zww_all_go__true:` (2 instructions). -/
def g7 : Program := ⸨prog|
lvl_zww_all_go__true:
  movl $1, %eax
  jmp lvl_zww_all_go__out⸩

/-- `lvl_zww_all_go__false:` (1 instructions). -/
def g8 : Program := ⸨prog|
lvl_zww_all_go__false:
  xorl %eax, %eax⸩

/-- `lvl_zww_all_go__out:` (4 instructions). -/
def g9 : Program := ⸨prog|
lvl_zww_all_go__out:
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

/-- `lvl_zww_has:` (7 instructions). -/
def h0 : Program := ⸨prog|
lvl_zww_has:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movl %edi, %ebx
  movl %esi, %ebp⸩

/-- `lvl_zww_has__loop:` (11 instructions). -/
def h1 : Program := ⸨prog|
lvl_zww_has__loop:
  movzbl 0(%r15,%rbx,4), %eax
  cmpl $18, %eax
  je lvl_zww_has__max
  cmpl $19, %eax
  je lvl_zww_has__imax
  cmpl $20, %eax
  je lvl_zww_has__param
  cmpl $16, %eax
  jne cl_exhausted
  xorl %eax, %eax
  jmp lvl_zww_has__out⸩

/-- `lvl_zww_has__imax:` (2 instructions). -/
def h2 : Program := ⸨prog|
lvl_zww_has__imax:
  movl 12(%r15,%rbx,4), %ebx
  jmp lvl_zww_has__loop⸩

/-- `lvl_zww_has__max:` (7 instructions). -/
def h3 : Program := ⸨prog|
lvl_zww_has__max:
  movl 8(%r15,%rbx,4), %edi
  movl %ebp, %esi
  callq lvl_zww_has
  testl %eax, %eax
  jne lvl_zww_has__out
  movl 12(%r15,%rbx,4), %ebx
  jmp lvl_zww_has__loop⸩

/-- `lvl_zww_has__param:` (3 instructions). -/
def h4 : Program := ⸨prog|
lvl_zww_has__param:
  xorl %eax, %eax
  cmpl %ebx, %ebp
  sete %al⸩

/-- `lvl_zww_has__out:` (4 instructions). -/
def h5 : Program := ⸨prog|
lvl_zww_has__out:
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

def zwwCode : Program := z0 ++ z1
def allCode : Program := a0
def goCode : Program := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9
def hasCode : Program := h0 ++ h1 ++ h2 ++ h3 ++ h4 ++ h5
def code : Program := zwwCode ++ (allCode ++ (goCode ++ hasCode))

/-- The blocks are the text's. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.lvl_zero_where_zero := by rfl

theorem code_at {k : Nat} [XHost] (hk : XInfixAt ConLecheX86.Text.Version14.fn.lvl_zero_where_zero k) :
    XInfixAt (zwwCode ++ (allCode ++ (goCode ++ hasCode))) k := by
  have h : XInfixAt code k := code_eq_text ▸ hk
  exact h

end ConLecheX86.F2.Prove.Lvl.Zww
