import ConLecheX86Text.Version14
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F5c.CtyCode

set_option maxRecDepth 8192

/-- `const_ty_at:` (21 instructions). -/
def b0 : Program := ⸨prog|
const_ty_at:
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movl %edi, %ebx
  callq kr_ctty_get
  testl %eax, %eax
  jne const_ty_at__done
  movl 8(%r15,%rbx,4), %edi
  callq env_find
  testq %rax, %rax
  je cl_exhausted
  movl 12(%rax), %ecx
  leaq (%rdx,%rcx,8), %rdi
  movl (%rdi), %r8d
  addq $4, %rdi
  movl 12(%r15,%rbx,4), %esi
  movq 8(%r15,%rsi,4), %rdx
  leaq 16(%r15,%rsi,4), %rsi
  cmpq %r8, %rdx
  jbe const_ty_at__n
  movq %r8, %rdx⸩

/-- `const_ty_at__n:` (7 instructions). -/
def b1 : Program := ⸨prog|
const_ty_at__n:
  movl 16(%rax), %ecx
  callq inst_lparams_x
  movl %eax, %ebp
  movl %ebx, %edi
  movl %eax, %esi
  callq kr_ctty_put
  movl %ebp, %eax⸩

/-- `const_ty_at__done:` (4 instructions). -/
def b2 : Program := ⸨prog|
const_ty_at__done:
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.const_ty_at := by rfl

end ConLecheX86.F2.Prove.F5c.CtyCode
