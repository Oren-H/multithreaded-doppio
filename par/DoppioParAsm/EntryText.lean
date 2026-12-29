import ConLecheX86.F2.Again.GoTail
import DoppioParAsm.FoldText

/-!
# The code of `rg_cl_fold`

What a child calls: `checker/par/asm/rg_cl_fold.s` as a program, in the pieces that the proof takes one by one. It is the
release's `cl_fold` (`ConLecheX86/F2/Again/FoldHead.lean`) with five instructions more: the first place of the range goes
to `2560(%r14)`, and the number of declarations at `1200(%r14)` is lowered to the end of the range if it is larger.
`Text.lean` proves that this is the file.
-/

open Kraken.X64

open Kraken.X64.Parser

namespace Doppio.Par.EntryR

/-- `rg_cl_fold` to its return; behind the call of `cl_mark` it is `rest`. -/
def main : Program := ⸨prog|
rg_cl_fold:
  movq %r8, %rax
  negq %rax
  andl $2097151, %eax
  leaq 2097152(%rax), %r11
  cmpq %r11, %r9
  jb rg_cl_fold__noclaim
  leaq (%r8,%rax), %r10
  leaq 0(%r10), %r11
  cmpq %r11, 4088(%r11)
  jne rg_cl_fold__noclaim
  cmpq %r10, 512(%r11)
  jne rg_cl_fold__noclaim
  movq 1208(%r11), %r10
  addq %rax, %r10
  cmpq %r9, %r10
  jne rg_cl_fold__noclaim
  cmpq %rdi, 1408(%r11)
  jne rg_cl_fold__noclaim
  cmpq %rsi, 520(%r11)
  jne rg_cl_fold__noclaim
  movq %rsp, 0(%r11)
  movq %rbx, 8(%r11)
  movq %rbp, 16(%r11)
  movq %r12, 24(%r11)
  movq %r13, 32(%r11)
  movq %r14, 40(%r11)
  movq %r15, 48(%r11)
  movq %r11, %r14
  movq $0, 4088(%r14)
  movq %rdx, 2560(%r14)
  movq 1200(%r14), %rax
  cmpq %rcx, %rax
  cmovaq %rcx, %rax
  movq %rax, 1200(%r14)
  movq 2144(%r14), %r15
  movq 1216(%r14), %rsp
  callq cl_mark
  callq rg_drv_fold
  movl $0, %eax
  movq 8(%r14), %rbx
  movq 16(%r14), %rbp
  movq 24(%r14), %r12
  movq 32(%r14), %r13
  movq 48(%r14), %r15
  movq 0(%r14), %rsp
  movq 40(%r14), %r14
  retq⸩

/-- The call of the loop. -/
def drvCall : Program := ⸨prog|
  callq rg_drv_fold⸩

/-- What stands behind the call of `cl_mark`: the loop, and the return with 0 (the release's own `outTail`). -/
def rest : Program := drvCall ++ ConLecheX86.F2.Again.outTail

/-- The guards' exit. -/
def no : Program := ⸨prog|
rg_cl_fold__noclaim:
  movl $3, %eax
  retq⸩

/-- `rg_cl_fold`. -/
def code : Program := main ++ no

end Doppio.Par.EntryR
