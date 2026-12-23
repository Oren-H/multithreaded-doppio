import ConLecheX86Text.Version14
import Kraken.X64.Parser
import X86WP.Core
import X86WP.Policy
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F5c.CvalCode

set_option maxRecDepth 8192

/-- `const_val_at:` (23 instructions). -/
def b0 : Program := ⸨prog|
const_val_at:
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movl %edi, %ebx
  callq kr_ctval_get
  testl %eax, %eax
  jne const_val_at__done
  movl 8(%r15,%rbx,4), %edi
  callq env_find
  testq %rax, %rax
  je cl_exhausted
  cmpb $2, 0(%rax)
  jne cl_exhausted
  movl 12(%rax), %ecx
  leaq (%rdx,%rcx,8), %rdi
  movl (%rdi), %r8d
  addq $4, %rdi
  movl 12(%r15,%rbx,4), %esi
  movq 8(%r15,%rsi,4), %rdx
  leaq 16(%r15,%rsi,4), %rsi
  cmpq %r8, %rdx
  jbe const_val_at__n
  movq %r8, %rdx⸩

/-- `const_val_at__n:` (7 instructions). -/
def b1 : Program := ⸨prog|
const_val_at__n:
  movl 20(%rax), %ecx
  callq inst_lparams_x
  movl %eax, %ebp
  movl %ebx, %edi
  movl %eax, %esi
  callq kr_ctval_put
  movl %ebp, %eax⸩

/-- `const_val_at__done:` (4 instructions). -/
def b2 : Program := ⸨prog|
const_val_at__done:
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

/-- `const_inst_at:` (19 instructions). -/
def i0 : Program := ⸨prog|
const_inst_at:
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movl %edi, %ebx
  movl %esi, %ebp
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
  jbe const_inst_at__n
  movq %r8, %rdx⸩

/-- `const_inst_at__n:` (6 instructions). -/
def i1 : Program := ⸨prog|
const_inst_at__n:
  movl %ebp, %ecx
  callq inst_lparams_x
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

/-- `const_inst_at`, the second routine of the file. -/
def codeI : Program := i0 ++ i1

/-- The blocks are the pinned text's `const_val_at.s`. -/
theorem code_eq_text : code ++ codeI = ConLecheX86.Text.Version14.fn.const_val_at := by rfl

variable [X86WP.XHost]

/-- Where `const_val_at` sits in a placement of the pinned `const_val_at.s`. -/
theorem cval_infix {k : Nat} (hk : X86WP.XInfixAt ConLecheX86.Text.Version14.fn.const_val_at k) :
    X86WP.XInfixAt code k := by
  rw [← code_eq_text] at hk
  exact X86WP.XInfixAt.append_left hk

/-- Where `const_inst_at` sits in a placement of the pinned `const_val_at.s`. -/
theorem cinst_infix {k : Nat} (hk : X86WP.XInfixAt ConLecheX86.Text.Version14.fn.const_val_at k) :
    X86WP.XInfixAt codeI (k + code.length) := by
  rw [← code_eq_text] at hk
  exact X86WP.XInfixAt.append_right hk

end ConLecheX86.F2.Prove.F5c.CvalCode
