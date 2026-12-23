import ConLecheX86.Prove.F11.G4T.ClassesCtorsLemmas
import ConLecheX86.Prove.F11.G4T.NSpec
import ConLecheX86.Prove.F11.TierLend
import X86WP.Loop.Tactic
import X86WP.Heap.Words
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.ClassesCtors

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.Code.IbClassesCtors (code b0 b1 b2 b3 b4 b5 b6 b7)

/-! ## The code pieces -/

def b5a : Program := ⸨prog|
ib_classes_ctors__filtd:
  testq %r8, %r8
  je cl_exhausted
  movq %r8, 64(%rsp)
  movq 0(%rax), %rax
  movl 32(%rax), %eax
  movq %rax, 104(%rsp)
  movq 16(%rsp), %rdi
  movq %rbx, %rsi
  movq 48(%rsp), %rax
  movl 0(%rax), %edx
  callq ib_class_minor_slot
  movq %rax, 72(%rsp)
  movq %rdx, 80(%rsp)
  movq 48(%rsp), %rax
  movl 8(%rax), %edi
  movq 104(%rsp), %rsi
  movq 0(%rsp), %rax
  movl 12(%rax), %edx
  movl 0(%rax), %ecx
  addq %rcx, %rdx
  callq ib_open_pis
  testq %rax, %rax
  je cl_exhausted⸩

/-- Items 82-114: the JOIN to the call of `ib_class_fields_agree` (33 instructions). -/
def jA : Program := ⸨prog|
  movq %rdx, 88(%rsp)
  movq 0(%rsp), %rdi
  movq 72(%rsp), %rsi
  movq 80(%rsp), %rdx
  movq 88(%rsp), %rcx
  movq 48(%rsp), %rax
  movl 8(%rax), %r8d
  callq ib_class_fields_of
  movq %rax, 96(%rsp)
  movl $64, %edi
  callq ib_alloc
  movq %rax, 112(%rsp)
  movq 0(%rsp), %rcx
  movq %rcx, 0(%rax)
  movq 8(%rsp), %rcx
  movq %rcx, 8(%rax)
  movq 32(%rsp), %rcx
  movl %ecx, 16(%rax)
  movq 48(%rsp), %rcx
  movl 8(%rcx), %ecx
  movl %ecx, 20(%rax)
  movq 24(%rsp), %rcx
  movq %rcx, 24(%rax)
  movq 88(%rsp), %rcx
  movq %rcx, 32(%rax)
  movq 56(%rsp), %rcx
  movq %rcx, 40(%rax)
  movq 64(%rsp), %rcx
  movq %rcx, 48(%rax)
  movq 96(%rsp), %rcx
  movq %rcx, 56(%rax)
  movq %rax, %rdi
  callq ib_class_fields_agree⸩

def b5c : Program := ⸨prog|
  movq %r12, %rdi
  movq 48(%rsp), %rsi
  callq ib_target_ctor_at
  movq 24(%r12), %rdi
  movl 8(%r12), %esi
  movl %eax, %edx
  callq ib_inst_pis_with
  testq %rax, %rax
  je cl_exhausted
  movq 48(%rsp), %rcx
  movl 0(%rcx), %edx
  movl %edx, 0(%r13)
  movl 8(%rcx), %edx
  movl %edx, 4(%r13)
  movl %eax, 8(%r13)
  movq 104(%rsp), %rax
  movl %eax, 12(%r13)
  movq 96(%rsp), %rax
  movq %rax, 16(%r13)
  addq $24, %r13
  addq $1, %rbp
  jmp ib_classes_ctors__ctor⸩

/-- `b5` is its first part, the JOIN's first 33 instructions, the rest (the reader's reading, by `rfl`). -/
theorem b5_split : b5 = b5a ++ jA ++ b5c := rfl

variable [XHost]

theorem jA_at {k : Nat} (hk : XInfixAt code k) : XInfixAt jA (k + 82) := by
  have e : code = (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5a) ++ jA ++ (b5c ++ b6 ++ b7) := by
    simp only [code, b5_split, List.append_assoc]
  rw [e] at hk
  have h1 := infix_append_left hk
  have h2 := infix_append_right h1
  exact h2

end ConLecheX86.Prove.F11.G4T.ClassesCtors
