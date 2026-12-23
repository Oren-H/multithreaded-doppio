import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFormerTy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.Code

/-- `ib_class_former_ty:` (12 instructions). -/
def b0 : Program := ⸨prog|
ib_class_former_ty:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movl 16(%rsi), %eax
  cmpl $4294967295, %eax
  je ib_class_former_ty__out
  cmpl 0(%rdi), %eax
  jae ib_class_former_ty__bv
  movq 48(%rdi), %rcx
  imulq $40, %rax, %rax
  movl 4(%rcx,%rax), %eax
  jmp ib_class_former_ty__ret⸩

/-- `ib_class_former_ty__bv:` (3 instructions). -/
def b1 : Program := ⸨prog|
ib_class_former_ty__bv:
  xorl %edi, %edi
  callq st_mk_bvar
  jmp ib_class_former_ty__ret⸩

/-- `ib_class_former_ty__out:` (23 instructions). -/
def b2 : Program := ⸨prog|
ib_class_former_ty__out:
  movl 4(%rsi), %r12d
  movl 0(%rsi), %edi
  callq env_find
  testq %rax, %rax
  je cl_exhausted
  cmpb $4, 0(%rax)
  jne cl_exhausted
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
  jbe ib_class_former_ty__n
  movq %rax, %rdx⸩

/-- `ib_class_former_ty__n:` (1 instructions). -/
def b3 : Program := ⸨prog|
ib_class_former_ty__n:
  callq inst_lparams⸩

/-- `ib_class_former_ty__ret:` (4 instructions). -/
def b4 : Program := ⸨prog|
ib_class_former_ty__ret:
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

set_option maxRecDepth 16384 in
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_class_former_ty := by rfl

end ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFormerTy
