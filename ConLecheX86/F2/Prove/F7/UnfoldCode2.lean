import ConLecheX86Text.Version14
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F2
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode
import ConLecheX86.F2.Prove.UwL.Code

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.UnfoldCode

set_option maxRecDepth 8192

/-- `unfold_def:` (10 instructions). -/
def d0 : Program := ⸨prog|
unfold_def:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movl %edi, %ebx
  movl %edi, %edx
  xorl %r12d, %r12d
  cmpb $5, 0(%r15,%rdx,4)
  jne unfold_def__sl_done⸩

/-- `unfold_def__sl_loop:` (7 instructions). -/
def d1 : Program := ⸨prog|
unfold_def__sl_loop:
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, 0(%r15,%rdx,4)
  jne unfold_def__sl_one
  movl 4(%r15,%rdx,4), %edx
  subq $2, %r12
  cmpb $5, 0(%r15,%rdx,4)
  je unfold_def__sl_loop⸩

/-- `unfold_def__sl_done:` (9 instructions). -/
def d2 : Program := ⸨prog|
unfold_def__sl_done:
  cmpb $4, (%r15,%rdx,4)
  jne unfold_def__none
  movl %edx, %ebp
  movl 8(%r15,%rdx,4), %edi
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  je unfold_def__ef0
  movq 1248(%r14), %rdx
  leaq (%rdx,%rax,8), %rax⸩

/-- `unfold_def__ef_k:` (12 instructions). -/
def d2k : Program := ⸨prog|
unfold_def__ef_k:
  cmpb $2, 0(%rax)
  jne unfold_def__none
  movl 12(%r15,%rbp,4), %ecx
  movl 12(%rax), %esi
  movl (%rdx,%rsi,8), %esi
  cmpq %rsi, 8(%r15,%rcx,4)
  jne unfold_def__none
  movl %ebp, %edi
  movl 28(%r15,%rdi,4), %eax
  testl %eax, %eax
  jne unfold_def__cv_k
  callq const_val_at⸩

/-- `unfold_def__cv_k:` (10 instructions). -/
def d2c : Program := ⸨prog|
unfold_def__cv_k:
  testq %r12, %r12
  je unfold_def__ret
  movl %eax, %ebp
  leaq (,%r12,4), %rcx
  andq $-16, %rcx
  movq %rsp, %r8
  subq 56(%r14), %r8
  jb cl_exhausted
  addq %rcx, %r8
  jae cl_exhausted⸩

/-- `unfold_def__buf:` (6 instructions). -/
def d3 : Program := ⸨prog|
unfold_def__buf:
  movq %rsp, %r13
  addq %rcx, %rsp
  movl %ebx, %edi
  leaq (%r13,%r12,4), %rsi
  movq %r12, %rdx
  negq %rdx⸩

/-- `unfold_def__wm2f0l:` (7 instructions). -/
def d4 : Program := ⸨prog|
unfold_def__wm2f0l:
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, -4(%rsi,%rdx,4)
  subq $1, %rdx
  jne unfold_def__wm2f0l
  movl %ebp, %eax
  movq %r12, %rbx⸩

/-- `unfold_def__mk:` (7 instructions). -/
def d5 : Program := ⸨prog|
unfold_def__mk:
  movl %eax, %edi
  movl (%r13,%rbx,4), %esi
  callq st_mk_app
  addq $1, %rbx
  jne unfold_def__mk
  movq %r13, %rsp
  jmp unfold_def__ret⸩

/-- `unfold_def__none:` (1 instructions). -/
def d6 : Program := ⸨prog|
unfold_def__none:
  xorl %eax, %eax⸩

/-- `unfold_def__ret:` (6 instructions). -/
def d7 : Program := ⸨prog|
unfold_def__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `unfold_def__sl_one:` (2 instructions). -/
def d8 : Program := ⸨prog|
unfold_def__sl_one:
  subq $1, %r12
  jmp unfold_def__sl_done⸩

/-- `unfold_def__ef0:` (4 instructions). -/
def d9 : Program := ⸨prog|
unfold_def__ef0:
  callq env_find
  testq %rax, %rax
  je unfold_def__none
  jmp unfold_def__ef_k⸩

def codeUD : Program := d0 ++ d1 ++ d2 ++ d2k ++ d2c ++ d3 ++ d4 ++ d5 ++ d6 ++ d7 ++ d8 ++ d9

def codeUWC : Program := ConLecheX86.F2.Prove.UwL.Code.code

theorem code_eq_text : ConLecheX86.Text.Version14.fn.unfold_def =
    codeUD ++ ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.codeUA ++ codeUWC := by rfl

/-- `unfold_whnf_c`'s blocks inside the text of the file. -/
theorem uwc_at [X86WP.XHost] {k : Nat} (hk : X86WP.XInfixAt ConLecheX86.Text.Version14.fn.unfold_def k) :
    ∃ k', X86WP.XInfixAt ConLecheX86.F2.Prove.UwL.Code.code k' := by
  rw [code_eq_text] at hk
  exact ⟨_, hk.append_right⟩

end ConLecheX86.F2.Prove.F7.UnfoldCode
