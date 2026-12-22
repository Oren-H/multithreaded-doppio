import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Gen.OpenIf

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

namespace ConLecheX86.F2.Prove.F7.StuckIrrel
open_if_ns ConLecheX86.Prove.F7.StuckIrrel ConLecheX86.Prove.F7 ConLecheX86.Prove

end ConLecheX86.F2.Prove.F7.StuckIrrel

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
  cmpl $6, %eax
  je defeq_stuck__lam_a
  cmpl $6, %ecx
  je defeq_stuck__lam_b
  cmpl $5, %eax
  je defeq_stuck__app_a
  cmpl $2, %eax
  je defeq_stuck__fvar
  cmpl $4, %eax
  je defeq_stuck__const
  jmp defeq_stuck__irrel⸩

/-- `defeq_stuck__app_a:` (3 instructions). -/
def b1 : Program := ⸨prog|
defeq_stuck__app_a:
  cmpl $5, %ecx
  je defeq_stuck__app_app
  jmp defeq_stuck__irrel⸩

/-- `defeq_stuck__fvar:` (6 instructions). -/
def b4 : Program := ⸨prog|
defeq_stuck__fvar:
  cmpl $2, %ecx
  jne defeq_stuck__irrel
  movl 8(%r15,%rbx,4), %eax
  cmpl 8(%r15,%rbp,4), %eax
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

/-- `defeq_stuck__app_app:` (2 instructions). -/
def b6 : Program := ⸨prog|
defeq_stuck__app_app:
  movl %ebx, %edx
  xorl %r13d, %r13d⸩

/-- `defeq_stuck__aa_sl:` (7 instructions). -/
def b6a : Program := ⸨prog|
defeq_stuck__aa_sl:
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, 0(%r15,%rdx,4)
  jne defeq_stuck__aa_sl_one
  movl 4(%r15,%rdx,4), %edx
  addq $2, %r13
  cmpb $5, 0(%r15,%rdx,4)
  je defeq_stuck__aa_sl⸩

/-- `defeq_stuck__aa_k:` (3 instructions). -/
def b6k : Program := ⸨prog|
defeq_stuck__aa_k:
  movl %edx, (%rsp)
  movl %ebp, %edx
  xorl %eax, %eax⸩

/-- `defeq_stuck__ab_sl:` (7 instructions). -/
def b6b : Program := ⸨prog|
defeq_stuck__ab_sl:
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, 0(%r15,%rdx,4)
  jne defeq_stuck__ab_sl_one
  movl 4(%r15,%rdx,4), %edx
  addq $2, %rax
  cmpb $5, 0(%r15,%rdx,4)
  je defeq_stuck__ab_sl⸩

/-- `defeq_stuck__ab_k:` (12 instructions). -/
def b6m : Program := ⸨prog|
defeq_stuck__ab_k:
  cmpq %rax, %r13
  jne defeq_stuck__irrel
  movl (%rsp), %edi
  movl %edx, %esi
  movq %r12, %rdx
  callq defeq
  testl %eax, %eax
  je defeq_stuck__irrel
  movl %ebx, (%rsp)
  movl %ebp, 4(%rsp)
  leaq 15(,%r13,8), %rcx
  andq $-16, %rcx⸩

/-- `defeq_stuck__room:` (9 instructions). -/
def b7 : Program := ⸨prog|
defeq_stuck__room:
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted
  cmpq %rcx, %rax
  jb cl_exhausted
  subq %rcx, %rsp
  movl %ebx, %edi
  movq %rsp, %rsi
  movq %r13, %rdx⸩

/-- `defeq_stuck__wm2f0l:` (8 instructions). -/
def b7f : Program := ⸨prog|
defeq_stuck__wm2f0l:
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, -4(%rsi,%rdx,4)
  subq $1, %rdx
  jne defeq_stuck__wm2f0l
  movl %ebp, %edi
  leaq (%rsp,%r13,4), %rsi
  movq %r13, %rdx⸩

/-- `defeq_stuck__wm2f1l:` (8 instructions). -/
def b7g : Program := ⸨prog|
defeq_stuck__wm2f1l:
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, -4(%rsi,%rdx,4)
  subq $1, %rdx
  jne defeq_stuck__wm2f1l
  movq %rsi, %rbx
  leaq (%rsi,%r13,4), %rbp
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

/-- `defeq_stuck__dl_call:` (13 instructions). -/
def b7j : Program := ⸨prog|
defeq_stuck__dl_call:
  movl (%rbp,%r13,4), %esi
  movq %r12, %rdx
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

/-- `defeq_stuck__irrel:` (5 instructions). -/
def b10 : Program := ⸨prog|
defeq_stuck__irrel:
  movl %ebx, %edi
  movl %ebp, %esi
  movq %r12, %rdx
  callq stuck_irrel
  jmp defeq_stuck__ret⸩

/-- `defeq_stuck__true:` (1 instructions). -/
def b11 : Program := ⸨prog|
defeq_stuck__true:
  movl $1, %eax⸩

/-- `defeq_stuck__ret:` (6 instructions). -/
def b12 : Program := ⸨prog|
defeq_stuck__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b4 ++ b5 ++ (b6o ++ b6p ++ b6 ++ b6a ++ b6k ++ b6b ++ b6m) ++ (b7 ++ b7f ++ b7g ++ b7h ++ b7i ++ b7j) ++ b8 ++ b9 ++ b10 ++ b11 ++ b12

end ConLecheX86.F2.Prove.F7.DefeqStuck

namespace ConLecheX86.F2.Prove.F7.Defeq
open_if_ns ConLecheX86.Prove.F7.Defeq ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `defeq:` (24 instructions). -/
def b0 : Program := ⸨prog|
defeq:
  subq $1, 64(%r14)
  jb cl_exhausted
  cmpl %esi, %edi
  je defeq__refl
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movq %rsi, %r8
  shlq $32, %r8
  orq %rdi, %r8
  movabsq $11400714819323198485, %rax
  imulq %r8, %rax
  movzbl 600(%r14), %ecx
  shrq %cl, %rax
  andq $-32, %rax
  addq 896(%r14), %rax
  movzbl 1240(%r14), %ecx
  cmpq %r8, 0(%rax)
  jne defeq__way1
  cmpb %cl, 9(%rax)
  jne defeq__way1
  movzbl 8(%rax), %eax
  subl $1, %eax
  jb defeq__miss_v
  retq⸩

/-- `defeq__way1:` (8 instructions). -/
def b1 : Program := ⸨prog|
defeq__way1:
  cmpq %r8, 16(%rax)
  jne defeq__miss
  cmpb %cl, 25(%rax)
  jne defeq__miss
  movzbl 24(%rax), %eax
  subl $1, %eax
  jb defeq__miss_v
  retq⸩

/-- `defeq__miss:` (7 instructions). -/
def b2 : Program := ⸨prog|
defeq__miss:
  subq $40, %rsp
  movq %r8, 0(%rsp)
  movq %rax, 8(%rsp)
  testl $1024, 0(%r15,%rdi,4)
  jne defeq__ask
  testl $1024, 0(%r15,%rsi,4)
  jne defeq__ask⸩

/-- `defeq__body:` (18 instructions). -/
def b2b : Program := ⸨prog|
defeq__body:
  callq defeq_body
  movl 0(%rsp), %edi
  movl 4(%rsp), %esi
  testl $1024, 0(%r15,%rdi,4)
  jne defeq__put
  testl $1024, 0(%r15,%rsi,4)
  jne defeq__put
  movq 8(%rsp), %r10
  movq 0(%rsp), %r8
  movzbl 1240(%r14), %ecx
  shll $8, %ecx
  leal 1(%rax,%rcx), %edx
  movq 0(%r10), %r9
  movq 8(%r10), %r11
  movq %r9, 16(%r10)
  movq %r11, 24(%r10)
  movq %r8, 0(%r10)
  movq %rdx, 8(%r10)⸩

/-- `defeq__ret:` (2 instructions). -/
def b3 : Program := ⸨prog|
defeq__ret:
  addq $40, %rsp
  retq⸩

/-- `defeq__put:` (5 instructions). -/
def b4 : Program := ⸨prog|
defeq__put:
  movl %eax, 24(%rsp)
  movl %eax, %edx
  callq pm_put
  movl 24(%rsp), %eax
  jmp defeq__ret⸩

/-- `defeq__ask:` (8 instructions). -/
def b4a : Program := ⸨prog|
defeq__ask:
  movq %rdx, 16(%rsp)
  callq pm_get_l
  testl %eax, %eax
  jne defeq__hit_l
  movl 0(%rsp), %edi
  movl 4(%rsp), %esi
  movq 16(%rsp), %rdx
  jmp defeq__body⸩

/-- `defeq__hit_l:` (2 instructions). -/
def b4h : Program := ⸨prog|
defeq__hit_l:
  subl $1, %eax
  jmp defeq__ret⸩

/-- `defeq__miss_v:` (7 instructions). -/
def b5 : Program := ⸨prog|
defeq__miss_v:
  movabsq $11400714819323198485, %rax
  imulq %r8, %rax
  movzbl 600(%r14), %ecx
  shrq %cl, %rax
  andq $-32, %rax
  addq 896(%r14), %rax
  jmp defeq__miss⸩

/-- `defeq__refl:` (2 instructions). -/
def b6 : Program := ⸨prog|
defeq__refl:
  movl $1, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b2b ++ b3 ++ b4 ++ b4a ++ b4h ++ b5 ++ b6

end ConLecheX86.F2.Prove.F7.Defeq

namespace ConLecheX86.F2.Prove.F7.DefeqE
open_if_ns ConLecheX86.Prove.F7.DefeqE ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `defeq_e:` (11 instructions). -/
def b0 : Program := ⸨prog|
defeq_e:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  subq $1, 64(%r14)
  jb cl_exhausted
  pushq %rbx
  movzbl 1240(%r14), %ebx
  movb $1, 1240(%r14)
  callq defeq
  movb %bl, 1240(%r14)
  popq %rbx
  retq⸩

def code : Program := b0

end ConLecheX86.F2.Prove.F7.DefeqE

namespace ConLecheX86.F2.Prove.F7.DefeqBody
open_if_ns ConLecheX86.Prove.F7.DefeqBody ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `defeq_body:` (8 instructions). -/
def b0 : Program := ⸨prog|
defeq_body:
  cmpl %esi, %edi
  je defeq_body__refl
  cmpb $0, 1240(%r14)
  jne defeq_body__full
  testl $256, 0(%r15,%rdi,4)
  je defeq_body__full
  testl $256, 0(%r15,%rsi,4)
  jne defeq_lazy⸩

/-- `defeq_body__full:` (14 instructions). -/
def b1 : Program := ⸨prog|
defeq_body__full:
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
  cmpb $0, 1240(%r14)
  jne defeq_body__t1
  testl $256, 0(%r15,%rbx,4)
  jne defeq_body__second⸩

/-- `defeq_body__t1:` (18 instructions). -/
def b2 : Program := ⸨prog|
defeq_body__t1:
  movl %ebp, %edi
  callq defeq_ctor_target
  testl %eax, %eax
  je defeq_body__second
  movl %eax, %r13d
  movl %ebx, %edi
  movq %r12, %rsi
  callq whnf
  movl %r13d, %edi
  movl %eax, %esi
  movl %eax, %r13d
  callq defeq_ctor_against
  cmpl $2, %eax
  je defeq_body__lazy
  testl %eax, %eax
  je defeq_body__ret
  movl %r13d, %ebx
  jmp defeq_body__lazy⸩

/-- `defeq_body__second:` (4 instructions). -/
def b3 : Program := ⸨prog|
defeq_body__second:
  cmpb $0, 1240(%r14)
  jne defeq_body__t2
  testl $256, 0(%r15,%rbp,4)
  jne defeq_body__lazy⸩

/-- `defeq_body__t2:` (17 instructions). -/
def b4 : Program := ⸨prog|
defeq_body__t2:
  movl %ebx, %edi
  callq defeq_ctor_target
  testl %eax, %eax
  je defeq_body__lazy
  movl %eax, %r13d
  movl %ebp, %edi
  movq %r12, %rsi
  callq whnf
  movl %r13d, %edi
  movl %eax, %esi
  movl %eax, %r13d
  callq defeq_ctor_against
  cmpl $2, %eax
  je defeq_body__lazy
  testl %eax, %eax
  je defeq_body__ret
  movl %r13d, %ebp⸩

/-- `defeq_body__lazy:` (4 instructions). -/
def b5 : Program := ⸨prog|
defeq_body__lazy:
  movl %ebx, %edi
  movl %ebp, %esi
  movq %r12, %rdx
  callq defeq_lazy⸩

/-- `defeq_body__ret:` (6 instructions). -/
def b6 : Program := ⸨prog|
defeq_body__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `defeq_body__refl:` (2 instructions). -/
def b7 : Program := ⸨prog|
defeq_body__refl:
  movl $1, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

end ConLecheX86.F2.Prove.F7.DefeqBody

namespace ConLecheX86.F2.Prove.F7.DefeqLazy
open_if_ns ConLecheX86.Prove.F7.DefeqLazy ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `defeq_lazy:` (16 instructions). -/
def b0 : Program := ⸨prog|
defeq_lazy:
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
  cmpb $5, 0(%r15,%rbx,4)
  jne defeq_lazy__q1
  cmpb $5, 0(%r15,%rbp,4)
  jne defeq_lazy__q1
  cmpl %ebp, %ebx
  jne defeq_lazy__q1n⸩

/-- `defeq_lazy__q1:` (3 instructions). -/
def b1 : Program := ⸨prog|
defeq_lazy__q1:
  callq quick_defeq
  cmpl $2, %eax
  jne defeq_lazy__ret⸩

/-- `defeq_lazy__q1n:` (13 instructions). -/
def b2 : Program := ⸨prog|
defeq_lazy__q1n:
  movl %ebx, %edi
  callq prop_pw
  cmpl $1, %eax
  je defeq_lazy__pi0
  movl %eax, %r13d
  movl %ebp, %edi
  callq prop_pw
  cmpl $1, %eax
  je defeq_lazy__pi0
  cmpl $2, %r13d
  jne defeq_lazy__pis
  cmpl $2, %eax
  je defeq_lazy__true⸩

/-- `defeq_lazy__pis:` (6 instructions). -/
def b3 : Program := ⸨prog|
defeq_lazy__pis:
  movl %ebx, %edi
  movl %ebp, %esi
  movq %r12, %rdx
  callq proof_irrel
  testl %eax, %eax
  jne defeq_lazy__true⸩

/-- `defeq_lazy__pi0:` (3 instructions). -/
def b4 : Program := ⸨prog|
defeq_lazy__pi0:
  movl %ebx, %edx
  cmpb $5, 0(%r15,%rdx,4)
  jne defeq_lazy__pz1_c⸩

/-- `defeq_lazy__pz1_l:` (3 instructions). -/
def b4l : Program := ⸨prog|
defeq_lazy__pz1_l:
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, 0(%r15,%rdx,4)
  je defeq_lazy__pz1_l⸩

/-- The head tests after `defeq_lazy__pz1_l`, then the head into `ecx` (12 instructions). -/
def b4h : Program := ⸨prog|
  cmpb $4, 0(%r15,%rdx,4)
  jne defeq_lazy__pz1_c
  movl 8(%r15,%rdx,4), %r8d
  movl 16(%r15,%r8,4), %r10d
  testl %r10d, %r10d
  je defeq_lazy__pz1_c
  movq 1248(%r14), %r11
  cmpb $6, 0(%r11,%r10,8)
  je defeq_lazy__pz1_c
  subq $2, 64(%r14)
  jb cl_exhausted
  movl %edx, %ecx⸩

/-- `defeq_lazy__pz2:` (3 instructions). -/
def b4z : Program := ⸨prog|
defeq_lazy__pz2:
  movl %ebp, %edx
  cmpb $5, 0(%r15,%rdx,4)
  jne defeq_lazy__pz2_c⸩

/-- `defeq_lazy__pz2_l:` (3 instructions). -/
def b4zl : Program := ⸨prog|
defeq_lazy__pz2_l:
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, 0(%r15,%rdx,4)
  je defeq_lazy__pz2_l⸩

/-- The head tests after `defeq_lazy__pz2_l`, then the pair's tests (16 instructions). -/
def b4zh : Program := ⸨prog|
  cmpb $4, 0(%r15,%rdx,4)
  jne defeq_lazy__pz2_c
  movl 8(%r15,%rdx,4), %r8d
  movl 16(%r15,%r8,4), %r10d
  testl %r10d, %r10d
  je defeq_lazy__pz2_c
  movq 1248(%r14), %r11
  cmpb $6, 0(%r11,%r10,8)
  je defeq_lazy__pz2_c
  subq $2, 64(%r14)
  jb cl_exhausted
  cmpb $5, 0(%r15,%rbx,4)
  jne defeq_lazy__q2
  cmpl %ebp, %ebx
  jne defeq_lazy__q2h
  jmp defeq_lazy__q2⸩

/-- `defeq_lazy__pz2_c:` (11 instructions). -/
def b4c : Program := ⸨prog|
defeq_lazy__pz2_c:
  movl %ebp, %edi
  movl $1, %esi
  movq %r12, %rdx
  callq whnf_core
  movl %eax, %ebp
  cmpb $5, 0(%r15,%rbx,4)
  jne defeq_lazy__q2
  cmpb $5, 0(%r15,%rbp,4)
  jne defeq_lazy__q2
  cmpl %ebp, %ebx
  jne defeq_lazy__q2n⸩

/-- `defeq_lazy__q2:` (6 instructions). -/
def b5 : Program := ⸨prog|
defeq_lazy__q2:
  movl %ebx, %edi
  movl %ebp, %esi
  movq %r12, %rdx
  callq quick_defeq
  cmpl $2, %eax
  jne defeq_lazy__ret⸩

/-- `defeq_lazy__q2n:` (3 instructions). -/
def b6 : Program := ⸨prog|
defeq_lazy__q2n:
  xorl %ecx, %ecx
  xorl %r8d, %r8d
  jmp defeq_lazy__q2c⸩

/-- `defeq_lazy__q2h:` (1 instructions). -/
def b6h : Program := ⸨prog|
defeq_lazy__q2h:
  movl %edx, %r8d⸩

/-- `defeq_lazy__q2c:` (18 instructions). -/
def b6c : Program := ⸨prog|
defeq_lazy__q2c:
  movl %ebx, %edi
  movl %ebp, %esi
  movq %r12, %rdx
  callq lazy_delta
  cmpl $2, %eax
  jne defeq_lazy__ret
  movl %edx, %ebx
  shrq $32, %rdx
  movl %edx, %ebp
  cmpb $11, 0(%r15,%rbx,4)
  jne defeq_lazy__np
  movl %ebx, %edi
  movl %ebp, %esi
  movq %r12, %rdx
  callq defeq_proj_pair
  testl %eax, %eax
  jne defeq_lazy__true
  jmp defeq_lazy__full⸩

/-- `defeq_lazy__np:` (4 instructions). -/
def b7 : Program := ⸨prog|
defeq_lazy__np:
  cmpb $11, 0(%r15,%r8,4)
  je defeq_lazy__full
  cmpb $11, 0(%r15,%r9,4)
  jne defeq_lazy__stuck⸩

/-- `defeq_lazy__full:` (13 instructions). -/
def b9 : Program := ⸨prog|
defeq_lazy__full:
  movl %ebx, %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq whnf_core
  movl %eax, %r13d
  movl %ebp, %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq whnf_core
  cmpl %ebx, %r13d
  jne defeq_lazy__restart
  cmpl %ebp, %eax
  je defeq_lazy__stuck⸩

/-- `defeq_lazy__restart:` (9 instructions). -/
def b10 : Program := ⸨prog|
defeq_lazy__restart:
  movl %r13d, %edi
  movl %eax, %esi
  movq %r12, %rdx
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  jmp defeq⸩

/-- `defeq_lazy__stuck:` (9 instructions). -/
def b11 : Program := ⸨prog|
defeq_lazy__stuck:
  movl %ebx, %edi
  movl %ebp, %esi
  movq %r12, %rdx
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  jmp defeq_stuck⸩

/-- `defeq_lazy__true:` (1 instructions). -/
def b12 : Program := ⸨prog|
defeq_lazy__true:
  movl $1, %eax⸩

/-- `defeq_lazy__ret:` (6 instructions). -/
def b13 : Program := ⸨prog|
defeq_lazy__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `defeq_lazy__pz1_c:` (7 instructions). -/
def b14 : Program := ⸨prog|
defeq_lazy__pz1_c:
  movl %ebx, %edi
  movl $1, %esi
  movq %r12, %rdx
  callq whnf_core
  movl %eax, %ebx
  xorl %ecx, %ecx
  jmp defeq_lazy__pz2⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b4l ++ b4h ++ b4z ++ b4zl ++ b4zh ++ b4c ++ b5 ++ b6 ++ b6h ++ b6c ++ b7 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14

end ConLecheX86.F2.Prove.F7.DefeqLazy

namespace ConLecheX86.F2.Prove.F7.DefeqCtorTarget
open_if_ns ConLecheX86.Prove.F7.DefeqCtorTarget ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `defeq_ctor_target:` (36 instructions). -/
def b0 : Program := ⸨prog|
defeq_ctor_target:
  testl $256, 0(%r15,%rdi,4)
  jne defeq_ctor_target__none0
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  callq spine_len
  cmpb $4, 0(%r15,%rdx,4)
  jne defeq_ctor_target__none
  movq %rax, %rbx
  movl 8(%r15,%rdx,4), %ebp
  movl %ebp, %edi
  callq env_find
  testq %rax, %rax
  je defeq_ctor_target__none
  cmpb $5, 0(%rax)
  jne defeq_ctor_target__none
  movl 20(%rax), %edi
  cmpl 8204(%r14), %edi
  je defeq_ctor_target__none
  movl 24(%rax), %ecx
  movl 28(%rax), %edx
  addq %rdx, %rcx
  cmpq %rcx, %rbx
  jne defeq_ctor_target__none
  callq env_find
  testq %rax, %rax
  je defeq_ctor_target__none
  cmpb $4, 0(%rax)
  jne defeq_ctor_target__none
  movl 0(%rax), %ecx
  testl $131072, %ecx
  je defeq_ctor_target__none
  testl $65536, %ecx
  jne defeq_ctor_target__none
  movl %ebp, %eax
  jmp defeq_ctor_target__ret⸩

/-- `defeq_ctor_target__none:` (1 instructions). -/
def b1 : Program := ⸨prog|
defeq_ctor_target__none:
  xorl %eax, %eax⸩

/-- `defeq_ctor_target__ret:` (4 instructions). -/
def b2 : Program := ⸨prog|
defeq_ctor_target__ret:
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

/-- `defeq_ctor_target__none0:` (2 instructions). -/
def b3 : Program := ⸨prog|
defeq_ctor_target__none0:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

end ConLecheX86.F2.Prove.F7.DefeqCtorTarget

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
