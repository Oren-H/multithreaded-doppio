import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsCode

/-- `ib_param_levels:` (7 instructions). -/
def b0 : Program := ⸨prog|
ib_param_levels:
  pushq   %rbx
  pushq   %r12
  pushq   %r13
  movq    %rdi, %rbx
  movl    (%rdi), %r12d
  leaq    15(,%r12,4), %rcx
  andq    $-16, %rcx⸩

/-- `ib_param_levels__room:` (7 instructions). -/
def b1 : Program := ⸨prog|
ib_param_levels__room:
  movq    %rsp, %rax
  subq    56(%r14), %rax
  jb      cl_exhausted
  cmpq    %rcx, %rax
  jb      cl_exhausted
  subq    %rcx, %rsp
  xorl    %r13d, %r13d⸩

/-- `ib_param_levels__loop:` (7 instructions). -/
def b2 : Program := ⸨prog|
ib_param_levels__loop:
  cmpq    %r12, %r13
  je      ib_param_levels__list
  movl    4(%rbx,%r13,4), %edi
  callq   st_mk_lparam
  movl    %eax, (%rsp,%r13,4)
  addq    $1, %r13
  jmp     ib_param_levels__loop⸩

/-- `ib_param_levels__list:` (10 instructions). -/
def b3 : Program := ⸨prog|
ib_param_levels__list:
  movq    %rsp, %rdi
  movq    %r12, %rsi
  callq   st_mk_llist
  leaq    15(,%r12,4), %rcx
  andq    $-16, %rcx
  addq    %rcx, %rsp
  popq    %r13
  popq    %r12
  popq    %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_param_levels := by rfl

end ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsCode
