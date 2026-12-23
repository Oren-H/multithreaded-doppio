import ConLecheX86.Prove.F11.G4.P6Spec
import ConLecheX86.Prove.F11.GenView
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86Text.F2
import ConLecheX86.M4b.GenRec
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P6.MinorTy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6

def b0 : Program := ⸨prog|
ib_class_minor_ty:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $104, %rsp
  movq %rdi, %rbx
  movq %rsi, 0(%rsp)
  movq %rdx, %r12
  movq %rcx, 8(%rsp)
  movq 16(%rbx), %rdi
  movl 4(%rbx), %esi
  movq 0(%rsp), %rdx
  callq ib_tmaj_at
  movq %rax, 16(%rsp)
  movl 4(%r12), %edi
  movl 8(%r12), %esi
  movq 8(%rsp), %rdx
  callq ib_open_pis
  testl %eax, %eax
  je ib_class_minor_ty__none
  movq %rax, 32(%rsp)
  movq %rdx, 24(%rsp)
  movq %rdx, %rdi
  movl 4(%r12), %esi
  movl 12(%r12), %edx
  callq ib_target_pi_doms_with
  testl %eax, %eax
  je ib_class_minor_ty__none
  movq %rdx, 40(%rsp)
  movl 4(%r12), %edi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 48(%rsp)
  xorl %r13d, %r13d
  xorl %ebp, %ebp⸩

def b1 : Program := ⸨prog|
ib_class_minor_ty__loop:
  movl 4(%r12), %eax
  cmpq %rax, %r13
  je ib_class_minor_ty__concl
  imulq $8, %r13, %rax
  addq 16(%r12), %rax
  movl 0(%rax), %esi
  testl %esi, %esi
  je ib_class_minor_ty__next
  subl $1, %esi
  movq %rsi, 88(%rsp)
  movl 4(%rax), %edx
  movq %rdx, 96(%rsp)
  movq 8(%rsp), %r8
  movl 4(%r12), %eax
  addq %rax, %r8
  addq %rbp, %r8
  movq %r8, 64(%rsp)
  movq 40(%rsp), %rcx
  movl 0(%rcx,%r13,4), %ecx
  movq %rbx, %rdi
  callq ib_gen_ih_parts
  testq %rax, %rax
  je ib_class_minor_ty__none
  movq %rax, 56(%rsp)
  movq 24(%rsp), %rcx
  movl 0(%rcx,%r13,4), %edi
  movq 0(%rax), %rsi
  xorl %edx, %edx
  movq 96(%rsp), %rcx
  callq mk_app_n
  movl %eax, 72(%rsp)
  movq %rbx, %rdi
  movq 88(%rsp), %rsi
  callq ib_gen_mot_var
  movl %eax, %edi
  movq 56(%rsp), %rax
  movq 8(%rax), %rsi
  xorl %edx, %edx
  movq 16(%rax), %rcx
  callq mk_app_n
  movl %eax, %edi
  movl 72(%rsp), %esi
  callq st_mk_app
  movl %eax, 80(%rsp)
  movq 56(%rsp), %rax
  movq 0(%rax), %rdi
  movq 96(%rsp), %rsi
  callq ib_gen_binders
  movq %rax, %rdi
  movq 96(%rsp), %rsi
  movq 64(%rsp), %rdx
  movl 80(%rsp), %ecx
  callq ib_close_tele
  movq 48(%rsp), %rcx
  movl %eax, 0(%rcx,%rbp,4)
  addq $1, %rbp⸩

def b2 : Program := ⸨prog|
ib_class_minor_ty__next:
  addq $1, %r13
  jmp ib_class_minor_ty__loop⸩

def b3 : Program := ⸨prog|
ib_class_minor_ty__concl:
  movl 32(%rsp), %edi
  callq spine_len
  movq %rax, 88(%rsp)
  leaq 0(,%rax,4), %rdi
  callq ib_alloc
  movq %rax, 96(%rsp)
  movl 32(%rsp), %edi
  movq %rax, %rsi
  movq 88(%rsp), %rdx
  callq spine_fill
  movq 16(%rsp), %rax
  movl 0(%r12), %edi
  movl 4(%rax), %esi
  callq st_mk_const
  movl %eax, %edi
  movq 16(%rsp), %rax
  movq 24(%rax), %rsi
  xorl %edx, %edx
  movl 8(%rax), %ecx
  callq mk_app_n
  movl %eax, %edi
  movq 24(%rsp), %rsi
  xorl %edx, %edx
  movl 4(%r12), %ecx
  callq mk_app_n
  movl %eax, 72(%rsp)
  movq %rbx, %rdi
  movq 0(%rsp), %rsi
  callq ib_gen_mot_var
  movl %eax, %edi
  movq 96(%rsp), %rsi
  movq 16(%rsp), %rax
  movl 8(%rax), %edx
  movq 88(%rsp), %rcx
  callq mk_app_n
  movl %eax, %edi
  movl 72(%rsp), %esi
  callq st_mk_app
  movl %eax, 80(%rsp)
  movl 4(%r12), %edi
  addq %rbp, %rdi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 56(%rsp)
  xorl %ecx, %ecx⸩

def b4 : Program := ⸨prog|
ib_class_minor_ty__cp1:
  movl 4(%r12), %edx
  cmpq %rdx, %rcx
  je ib_class_minor_ty__cp1d
  movq 24(%rsp), %rdx
  movl 0(%rdx,%rcx,4), %edx
  movzbl 0(%r15,%rdx,4), %esi
  cmpl $2, %esi
  jne ib_class_minor_ty__cp1k
  movl 12(%r15,%rdx,4), %edx⸩

def b5 : Program := ⸨prog|
ib_class_minor_ty__cp1k:
  movl %edx, 0(%rax,%rcx,4)
  addq $1, %rcx
  jmp ib_class_minor_ty__cp1⸩

def b6 : Program := ⸨prog|
ib_class_minor_ty__cp1d:
  leaq 0(%rax,%rcx,4), %r8
  xorl %ecx, %ecx⸩

def b7 : Program := ⸨prog|
ib_class_minor_ty__cp2:
  cmpq %rbp, %rcx
  je ib_class_minor_ty__cp2d
  movq 48(%rsp), %rdx
  movl 0(%rdx,%rcx,4), %edx
  movl %edx, 0(%r8,%rcx,4)
  addq $1, %rcx
  jmp ib_class_minor_ty__cp2⸩

def b8 : Program := ⸨prog|
ib_class_minor_ty__cp2d:
  movq %rax, %rdi
  movl 4(%r12), %esi
  addq %rbp, %rsi
  movq 8(%rsp), %rdx
  movl 80(%rsp), %ecx
  callq ib_close_tele
  movl %eax, %eax
  jmp ib_class_minor_ty__ret⸩

def b9 : Program := ⸨prog|
ib_class_minor_ty__none:
  xorl %eax, %eax⸩

def b10 : Program := ⸨prog|
ib_class_minor_ty__ret:
  addq $104, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_class_minor_ty := by rfl

end ConLecheX86.F2.Prove.F11.G4.P6.MinorTy

namespace ConLecheX86.F2.Prove.F11.G4.P6.PrefixBinders
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6

def b0 : Program := ⸨prog|
ib_class_prefix_binders:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movl 0(%rbx), %edi
  movq 32(%rbx), %rax
  movl 0(%rax), %eax
  addq %rax, %rdi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, %r12
  movq 8(%rbx), %r8
  xorl %ecx, %ecx⸩

def b1 : Program := ⸨prog|
ib_class_prefix_binders__par:
  movl 0(%rbx), %eax
  cmpq %rax, %rcx
  je ib_class_prefix_binders__pard
  movl 0(%r8,%rcx,4), %edx
  movzbl 0(%r15,%rdx,4), %esi
  cmpl $2, %esi
  jne ib_class_prefix_binders__park
  movl 12(%r15,%rdx,4), %edx⸩

def b2 : Program := ⸨prog|
ib_class_prefix_binders__park:
  movl %edx, 0(%r12,%rcx,4)
  addq $1, %rcx
  jmp ib_class_prefix_binders__par⸩

def b3 : Program := ⸨prog|
ib_class_prefix_binders__pard:
  xorl %ebp, %ebp
  xorl %r13d, %r13d⸩

def b4 : Program := ⸨prog|
ib_class_prefix_binders__loop:
  movq 32(%rbx), %rax
  movl 0(%rax), %ecx
  cmpq %rcx, %rbp
  je ib_class_prefix_binders__some
  imulq $24, %rbp, %r9
  addq 8(%rax), %r9
  movl 0(%rbx), %edx
  addq %rbp, %rdx
  cmpl $0, 0(%r9)
  jne ib_class_prefix_binders__minor
  movq %rbx, %rdi
  movq %r13, %rsi
  callq ib_gen_motive_ty
  addq $1, %r13
  jmp ib_class_prefix_binders__ty⸩

def b5 : Program := ⸨prog|
ib_class_prefix_binders__minor:
  movl 12(%r9), %esi
  movl 4(%rbx), %eax
  cmpq %rax, %rsi
  jae ib_class_prefix_binders__none
  movq 40(%rbx), %rax
  movq 0(%rax,%rsi,8), %rax
  movq 0(%rax), %r10
  leaq 8(%rax), %r8
  movl 8(%r9), %r11d
  xorl %ecx, %ecx⸩

def b6 : Program := ⸨prog|
ib_class_prefix_binders__find:
  cmpq %r10, %rcx
  je ib_class_prefix_binders__none
  cmpl %r11d, 0(%r8)
  je ib_class_prefix_binders__found
  addq $24, %r8
  addq $1, %rcx
  jmp ib_class_prefix_binders__find⸩

def b7 : Program := ⸨prog|
ib_class_prefix_binders__found:
  movq %rdx, %rcx
  movq %r8, %rdx
  movq %rbx, %rdi
  callq ib_class_minor_ty⸩

def b8 : Program := ⸨prog|
ib_class_prefix_binders__ty:
  testl %eax, %eax
  je ib_class_prefix_binders__none
  movl 0(%rbx), %ecx
  addq %rbp, %rcx
  movl %eax, 0(%r12,%rcx,4)
  addq $1, %rbp
  jmp ib_class_prefix_binders__loop⸩

def b9 : Program := ⸨prog|
ib_class_prefix_binders__some:
  movl $1, %eax
  movq %r12, %rdx
  jmp ib_class_prefix_binders__ret⸩

def b10 : Program := ⸨prog|
ib_class_prefix_binders__none:
  xorl %eax, %eax
  xorl %edx, %edx⸩

def b11 : Program := ⸨prog|
ib_class_prefix_binders__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_class_prefix_binders := by rfl

end ConLecheX86.F2.Prove.F11.G4.P6.PrefixBinders

namespace ConLecheX86.F2.Prove.F11.G4.P6
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## `ib_class_minor_ty` -/

variable [XHost]

variable (T : TierI)

/-- **The contract of `ib_class_minor_ty`**: M4b's `ClassGen.minorTy g c x d` at the tier's context. -/
def mtC (nd : Nat) : Contract (IArgs T MtA) :=
  ibC T (mtSig nd) (fun a _ => @ClassGen.minorTyF2 RState T.I a.g a.c a.x a.d)

/-! ## `ib_class_prefix_binders` -/

/-- **The contract of `ib_class_prefix_binders`**: M4b's `ClassGen.prefixBinders g` at the tier's context. -/
def pbC (nd : Nat) : Contract (IArgs T PbA) :=
  ibC T (pbSig nd) (fun a _ => @ClassGen.prefixBindersF2 RState T.I a.g)

end ConLecheX86.F2.Prove.F11.G4.P6
