import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.PropIrrel
open_if_ns ConLecheX86.Prove.F7.PropIrrel ConLecheX86.Prove.F7 ConLecheX86.Prove

end ConLecheX86.F2.Prove.F7.PropIrrel

namespace ConLecheX86.F2.Prove.F7.ProofIrrel
open_if_ns ConLecheX86.Prove.F7.ProofIrrel ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `proof_irrel:` (47 instructions). -/
def b0 : Program := ⸨prog|
proof_irrel:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movl %edi, %ebx
  movl %esi, %ebp
  movq %rdx, %r12
  movl $1, %esi
  callq infer
  movl %eax, %edi
  movl $1, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  cmpb $3, 0(%r15,%rax,4)
  jne proof_irrel__false
  movl 8(%r15,%rax,4), %edi
  movl 8456(%r14), %esi
  callq lvl_equiv
  cmpl $2, %eax
  je cl_decline
  movl %eax, %r13d
  movl %ebp, %edi
  movl $1, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movl $1, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  cmpb $3, 0(%r15,%rax,4)
  jne proof_irrel__false
  movl 8(%r15,%rax,4), %edi
  movl 8456(%r14), %esi
  callq lvl_equiv
  cmpl $2, %eax
  je cl_decline
  andl %r13d, %eax
  jmp proof_irrel__ret⸩

/-- `proof_irrel__false:` (1 instructions). -/
def b1 : Program := ⸨prog|
proof_irrel__false:
  xorl %eax, %eax⸩

/-- `proof_irrel__ret:` (6 instructions). -/
def b2 : Program := ⸨prog|
proof_irrel__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

end ConLecheX86.F2.Prove.F7.ProofIrrel

namespace ConLecheX86.F2.Prove.F7.DefeqStuck
open_if_ns ConLecheX86.Prove.F7.DefeqStuck ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `defeq_stuck:` (23 instructions). -/
def b0 : Program := ⸨prog|
defeq_stuck:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movl %edi, %ebx
  movl %esi, %ebp
  movq %rdx, %r12
  movzbl 0(%r15,%rbx,4), %eax
  movzbl 0(%r15,%rbp,4), %ecx
  cmpl $5, %eax
  je defeq_stuck__app_a
  cmpl $6, %eax
  je defeq_stuck__lam_a
  cmpl $6, %ecx
  je defeq_stuck__lam_b
  cmpl $2, %eax
  je defeq_stuck__fvar
  cmpl $4, %eax
  je defeq_stuck__const
  jmp defeq_stuck__irrel⸩

/-- `defeq_stuck__app_a:` (5 instructions). -/
def b1 : Program := ⸨prog|
defeq_stuck__app_a:
  cmpl $5, %ecx
  je defeq_stuck__app_app
  cmpl $6, %ecx
  je defeq_stuck__lam_b
  jmp defeq_stuck__irrel⸩

/-- `defeq_stuck__fvar:` (8 instructions). -/
def b4 : Program := ⸨prog|
defeq_stuck__fvar:
  cmpl $2, %ecx
  jne defeq_stuck__irrel
  movl 8(%r15,%rbx,4), %eax
  cmpq $536870912, %rax
  jae defeq_stuck__named
  cmpl 8(%r15,%rbp,4), %eax
  je defeq_stuck__true
  jmp defeq_stuck__irrel⸩

/-- `defeq_stuck__named:` (3 instructions). -/
def b4a : Program := ⸨prog|
defeq_stuck__named:
  cmpl %ebp, %ebx
  je defeq_stuck__true
  jmp defeq_stuck__irrel⸩

/-- `defeq_stuck__const:` (13 instructions). -/
def b5 : Program := ⸨prog|
defeq_stuck__const:
  cmpl $4, %ecx
  jne defeq_stuck__irrel
  movl 8(%r15,%rbx,4), %eax
  cmpl 8(%r15,%rbp,4), %eax
  jne defeq_stuck__irrel
  movl 12(%r15,%rbx,4), %edi
  movl 12(%r15,%rbp,4), %esi
  callq lvl_equiv_list
  cmpl $2, %eax
  je cl_decline
  testl %eax, %eax
  jne defeq_stuck__true
  jmp defeq_stuck__irrel⸩

/-- `defeq_stuck__aa_sl_one:` (2 instructions). -/
def b6o : Program := ⸨prog|
defeq_stuck__aa_sl_one:
  addq $1, %r13
  jmp defeq_stuck__aa_k⸩

/-- `defeq_stuck__ab_sl_one:` (2 instructions). -/
def b6p : Program := ⸨prog|
defeq_stuck__ab_sl_one:
  addq $1, %rax
  jmp defeq_stuck__ab_k⸩

/-- `defeq_stuck__app_app:` (1 instruction). -/
def b6 : Program := ⸨prog|
defeq_stuck__app_app:
  xorl %r13d, %r13d⸩

/-- `defeq_stuck__aa_sl:` (7 instructions). -/
def b6a : Program := ⸨prog|
defeq_stuck__aa_sl:
  movl 4(%r15,%rdi,4), %edi
  cmpb $5, (%r15,%rdi,4)
  jne defeq_stuck__aa_sl_one
  movl 4(%r15,%rdi,4), %edi
  addq $2, %r13
  cmpb $5, (%r15,%rdi,4)
  je defeq_stuck__aa_sl⸩

/-- `defeq_stuck__aa_k:` (1 instruction). -/
def b6k : Program := ⸨prog|
defeq_stuck__aa_k:
  xorl %eax, %eax⸩

/-- `defeq_stuck__ab_sl:` (7 instructions). -/
def b6b : Program := ⸨prog|
defeq_stuck__ab_sl:
  movl 4(%r15,%rsi,4), %esi
  cmpb $5, (%r15,%rsi,4)
  jne defeq_stuck__ab_sl_one
  movl 4(%r15,%rsi,4), %esi
  addq $2, %rax
  cmpb $5, (%r15,%rsi,4)
  je defeq_stuck__ab_sl⸩

/-- `defeq_stuck__ab_k:` (9 instructions). -/
def b6m : Program := ⸨prog|
defeq_stuck__ab_k:
  cmpq %rax, %r13
  jne defeq_stuck__irrel
  callq defeq
  testl %eax, %eax
  je defeq_stuck__irrel
  movl %ebx, (%rsp)
  movl %ebp, 4(%rsp)
  leaq 15(,%r13,8), %rcx
  andq $-16, %rcx⸩

/-- `defeq_stuck__room:` (7 instructions). -/
def b7 : Program := ⸨prog|
defeq_stuck__room:
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted
  cmpq %rcx, %rax
  jb cl_exhausted
  subq %rcx, %rsp
  movq %r13, %rdx⸩

/-- `defeq_stuck__wm2f0l:` (7 instructions). -/
def b7f : Program := ⸨prog|
defeq_stuck__wm2f0l:
  movl 8(%r15,%rbx,4), %eax
  movl 4(%r15,%rbx,4), %ebx
  movl %eax, -4(%rsp,%rdx,4)
  subq $1, %rdx
  jne defeq_stuck__wm2f0l
  leaq (%rsp,%r13,4), %rbx
  movq %r13, %rdx⸩

/-- `defeq_stuck__wm2f1l:` (7 instructions). -/
def b7g : Program := ⸨prog|
defeq_stuck__wm2f1l:
  movl 8(%r15,%rbp,4), %eax
  movl 4(%r15,%rbp,4), %ebp
  movl %eax, -4(%rbx,%rdx,4)
  subq $1, %rdx
  jne defeq_stuck__wm2f1l
  leaq (%rbx,%r13,4), %rbp
  negq %r13⸩

/-- `defeq_stuck__dl_loop:` (5 instructions). -/
def b7h : Program := ⸨prog|
defeq_stuck__dl_loop:
  movl (%rbx,%r13,4), %edi
  cmpl (%rbp,%r13,4), %edi
  jne defeq_stuck__dl_call
  subq $1, 64(%r14)
  jb cl_exhausted⸩

/-- `defeq_stuck__dl_next:` (10 instructions). -/
def b7i : Program := ⸨prog|
defeq_stuck__dl_next:
  addq $1, %r13
  jne defeq_stuck__dl_loop
  movq %rbp, %rcx
  subq %rbx, %rcx
  leaq 15(,%rcx,2), %rcx
  andq $-16, %rcx
  addq %rcx, %rsp
  movl (%rsp), %ebx
  movl 4(%rsp), %ebp
  jmp defeq_stuck__true⸩

/-- `defeq_stuck__dl_call:` (15 instructions). -/
def b7j : Program := ⸨prog|
defeq_stuck__dl_call:
  movl (%rbp,%r13,4), %esi
  movq %r12, %rdx
  cmpq $-1, %r13
  je defeq_stuck__open
  callq defeq
  testl %eax, %eax
  jne defeq_stuck__dl_next
  movq %rbp, %rcx
  subq %rbx, %rcx
  leaq 15(,%rcx,2), %rcx
  andq $-16, %rcx
  addq %rcx, %rsp
  movl (%rsp), %ebx
  movl 4(%rsp), %ebp
  jmp defeq_stuck__irrel⸩

/-- `defeq_stuck__lam_a:` (8 instructions). -/
def b8 : Program := ⸨prog|
defeq_stuck__lam_a:
  movl 4(%r15,%rbx,4), %edi
  movl 8(%r15,%rbx,4), %esi
  movl %ebp, %edx
  movq %r12, %rcx
  callq eta_cert
  testl %eax, %eax
  jne defeq_stuck__true
  jmp defeq_stuck__irrel⸩

/-- `defeq_stuck__lam_b:` (7 instructions). -/
def b9 : Program := ⸨prog|
defeq_stuck__lam_b:
  movl 4(%r15,%rbp,4), %edi
  movl 8(%r15,%rbp,4), %esi
  movl %ebx, %edx
  movq %r12, %rcx
  callq eta_cert
  testl %eax, %eax
  jne defeq_stuck__true⸩

/-- `defeq_stuck__irrel:` (10 instructions). -/
def b10 : Program := ⸨prog|
defeq_stuck__irrel:
  movl %ebx, %edi
  movl %ebp, %esi
  movq %r12, %rdx
  callq stuck_irrel
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def b10o : Program := ⸨prog|
defeq_stuck__open:
  movq %rbp, %rcx
  subq %rbx, %rcx
  leaq 15(,%rcx,2), %rcx
  andq $-16, %rcx
  addq %rcx, %rsp
  movq (%rsp), %r8
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  jmp dq_last⸩

/-- `defeq_stuck__true:` (1 instruction). -/
def b11 : Program := ⸨prog|
defeq_stuck__true:
  movl $1, %eax⸩

def b12 : Program := ⸨prog|
defeq_stuck__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq
  movabsq $0, %rax
  retq
  retq
  retq
  retq
  retq⸩

def code : Program := b0 ++ b1 ++ b4 ++ b4a ++ b5 ++ (b6o ++ b6p ++ b6 ++ b6a ++ b6k ++ b6b ++ b6m) ++ (b7 ++ b7f ++ b7g ++ b7h ++ b7i ++ b7j) ++ b8 ++ b9 ++ (b10 ++ b10o) ++ b11 ++ b12

end ConLecheX86.F2.Prove.F7.DefeqStuck

namespace ConLecheX86.F2.Prove.F7.DefeqE
open_if_ns ConLecheX86.Prove.F7.DefeqE ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `defeq_e:` (11 instructions). -/
def b0 : Program := ⸨prog|
defeq_e:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  subq $1, 64(%r14)
  jbe cl_exhausted
  pushq %rbx
  movzbl 1240(%r14), %ebx
  movb $1, 1240(%r14)
  callq defeq
  movb %bl, 1240(%r14)
  popq %rbx
  retq⸩

def code : Program := b0

end ConLecheX86.F2.Prove.F7.DefeqE

namespace ConLecheX86.F2.Prove.F7.DefeqCtorAgainst
open_if_ns ConLecheX86.Prove.F7.DefeqCtorAgainst ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `defeq_ctor_against:` (17 instructions). -/
def b0 : Program := ⸨prog|
defeq_ctor_against:
  pushq %rbx
  movl %edi, %ebx
  movl %esi, %edi
  callq spine_len
  cmpb $4, 0(%r15,%rdx,4)
  jne defeq_ctor_against__none
  movl 8(%r15,%rdx,4), %edi
  cmpl %ebx, %edi
  je defeq_ctor_against__true
  callq env_find
  testq %rax, %rax
  je defeq_ctor_against__none
  cmpb $5, 0(%rax)
  jne defeq_ctor_against__none
  xorl %eax, %eax
  popq %rbx
  retq⸩

/-- `defeq_ctor_against__true:` (3 instructions). -/
def b1 : Program := ⸨prog|
defeq_ctor_against__true:
  movl $1, %eax
  popq %rbx
  retq⸩

/-- `defeq_ctor_against__none:` (3 instructions). -/
def b2 : Program := ⸨prog|
defeq_ctor_against__none:
  movl $2, %eax
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

end ConLecheX86.F2.Prove.F7.DefeqCtorAgainst
