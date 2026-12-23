import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Leaf.CloseTeleCode

/-- `ib_close_tele:` (11 instructions). -/
def b0 : Program := ⸨prog|
ib_close_tele:
  pushq   %rbx
  pushq   %rbp
  pushq   %r12
  pushq   %r13
  subq    $8, %rsp
  movq    %rdi, %rbx
  movq    %rsi, %rbp
  movq    %rdx, %r12
  movl    %ecx, %r13d
  leaq    19(,%rbp,4), %rcx
  andq    $-16, %rcx⸩

/-- `ib_close_tele__room:` (8 instructions). -/
def b1 : Program := ⸨prog|
ib_close_tele__room:
  movq    %rsp, %rax
  subq    56(%r14), %rax
  jb      cl_exhausted
  cmpq    %rcx, %rax
  jb      cl_exhausted
  subq    %rcx, %rsp
  movl    %r13d, (%rsp,%rbp,4)
  xorl    %r13d, %r13d⸩

/-- `ib_close_tele__dom:` (10 instructions). -/
def b2 : Program := ⸨prog|
ib_close_tele__dom:
  cmpq    %rbp, %r13
  je      ib_close_tele__body
  movl    (%rbx,%r13,4), %edi
  movq    %r12, %rsi
  movq    %r13, %rdx
  xorl    %ecx, %ecx
  callq   abs_range
  movl    %eax, (%rsp,%r13,4)
  addq    $1, %r13
  jmp     ib_close_tele__dom⸩

/-- `ib_close_tele__body:` (5 instructions). -/
def b3 : Program := ⸨prog|
ib_close_tele__body:
  movl    (%rsp,%rbp,4), %edi
  movq    %r12, %rsi
  movq    %rbp, %rdx
  xorl    %ecx, %ecx
  callq   abs_range⸩

/-- `ib_close_tele__pis:` (7 instructions). -/
def b4 : Program := ⸨prog|
ib_close_tele__pis:
  testq   %r13, %r13
  je      ib_close_tele__done
  subq    $1, %r13
  movl    (%rsp,%r13,4), %edi
  movl    %eax, %esi
  callq   st_mk_pi
  jmp     ib_close_tele__pis⸩

/-- `ib_close_tele__done:` (9 instructions). -/
def b5 : Program := ⸨prog|
ib_close_tele__done:
  leaq    19(,%rbp,4), %rcx
  andq    $-16, %rcx
  addq    %rcx, %rsp
  addq    $8, %rsp
  popq    %r13
  popq    %r12
  popq    %rbp
  popq    %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_close_tele := by rfl

end ConLecheX86.F2.Prove.F11.Leaf.CloseTeleCode
