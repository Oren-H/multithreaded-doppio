import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetOutsideInst
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.Code

/-- `ib_target_outside_inst:` (31 instructions). -/
def b0 : Program := ⸨prog|
ib_target_outside_inst:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rsi, %r12
  movq %rdx, %r13
  movq %rcx, 0(%rsp)
  movq 944(%r14), %rax
  movq %rax, 8(%rsp)
  callq env_find
  testq %rax, %rax
  je cl_reject
  cmpb $4, 0(%rax)
  jne cl_reject
  movq %rax, %rbx
  movq %rdx, %rbp
  movq %rbx, %rdi
  movq %rbp, %rsi
  callq ib_family_telescope
  movq %rax, %rcx
  movl 12(%rbx), %eax
  leaq 0(%rbp,%rax,8), %rdi
  movl 0(%rdi), %edx
  addq $4, %rdi
  movl %r12d, %eax
  leaq 16(%r15,%rax,4), %rsi
  movl 8(%r15,%rax,4), %eax
  cmpq %rax, %rdx
  jbe ib_target_outside_inst__n
  movq %rax, %rdx⸩

/-- `ib_target_outside_inst__n:` (22 instructions). -/
def b1 : Program := ⸨prog|
ib_target_outside_inst__n:
  callq inst_lparams
  movq %r13, %rdi
  movq 0(%rsp), %rsi
  movq %rax, %rdx
  callq ib_inst_pis_with
  testq %rax, %rax
  je cl_reject
  movq %rax, %rdi
  callq ib_pi_binders
  movzbl 0(%r15,%rax,4), %edx
  cmpl $3, %edx
  jne cl_reject
  movl 8(%r15,%rax,4), %edx
  movq %rcx, %rax
  movq 8(%rsp), %rcx
  movq %rcx, 944(%r14)
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1

set_option maxRecDepth 16384 in
/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_target_outside_inst := by rfl

end ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetOutsideInst
