import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.PinsB.Iface
import ConLecheX86.Prove.F9.PinListLink
import ConLecheX86.Prove.F0.GiveUp

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link
open ConLecheX86.Prove.Store (StoreCells StoreImg StoreImgOK)
open ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinsB
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells RecAt)

namespace ConLecheX86.Prove.F9.BasisNames

/-! ## The code -/

def b0 : Program := ⸨prog|
basis_names_ok:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq 1080(%r14), %rax
  shlq $5, %rdi
  addq %rax, %rdi
  movzbl (%rdi), %eax
  movl 8(%rdi), %ebx
  cmpl $6, %eax
  je basis_names_ok__ind
  cmpl $5, %eax
  je basis_names_ok__yes
  cmpl $1, %eax
  je basis_names_ok__ax
  cmpl $2, %eax
  je basis_names_ok__plain
  cmpl $3, %eax
  je basis_names_ok__plain
  cmpl $4, %eax
  je basis_names_ok__plain
  jmp cl_exhausted⸩

def b1 : Program := ⸨prog|
basis_names_ok__ax:
  cmpl 8252(%r14), %ebx
  je basis_names_ok__yes⸩

def b2 : Program := ⸨prog|
basis_names_ok__plain:
  movl %ebx, %edi
  callq basis_reserved
  xorl $1, %eax
  jmp basis_names_ok__out⸩

def b3 : Program := ⸨prog|
basis_names_ok__ind:
  movq 24(%rdi), %rcx
  movq 1112(%r14), %rbx
  leaq (%rbx,%rcx,8), %rbx
  movq %rbx, %rdi
  leaq 8704(%r14), %rsi
  movl $3, %edx
  callq basis_hit_at
  testl %eax, %eax
  jne basis_names_ok__eq
  movq %rbx, %rdi
  leaq 9088(%r14), %rsi
  movl $4, %edx
  callq basis_hit_at
  testl %eax, %eax
  jne basis_names_ok__nat
  movq %rbx, %rdi
  leaq 9600(%r14), %rsi
  movl $2, %edx
  callq basis_hit_at
  testl %eax, %eax
  jne basis_names_ok__empty
  movq %rbx, %rdi
  leaq 9856(%r14), %rsi
  movl $2, %edx
  callq basis_hit_at
  testl %eax, %eax
  jne basis_names_ok__false
  movq (%rbx), %rax
  movzwl %ax, %ebp
  movq %rax, %rcx
  shrq $16, %rcx
  movzwl %cx, %ecx
  addq %rcx, %rbp
  shrq $32, %rax
  movzwl %ax, %eax
  addq %rbp, %rax
  movq %rax, (%rsp)
  leaq 8(%rbx), %r12
  xorl %r13d, %r13d⸩

def b4 : Program := ⸨prog|
basis_names_ok__n:
  cmpq (%rsp), %r13
  je basis_names_ok__yes
  movl 8(%r12), %edi
  callq basis_reserved
  testl %eax, %eax
  jne basis_names_ok__no
  cmpq %rbp, %r13
  jb basis_names_ok__n32
  movl 20(%r12), %eax
  shlq $4, %rax
  addq %rax, %r12⸩

def b5 : Program := ⸨prog|
basis_names_ok__n32:
  addq $32, %r12
  addq $1, %r13
  jmp basis_names_ok__n⸩

def b6 : Program := ⸨prog|
basis_names_ok__eq:
  leaq 8704(%r14), %rsi
  movl $3, %edx
  jmp basis_names_ok__pin⸩

def b7 : Program := ⸨prog|
basis_names_ok__nat:
  leaq 9088(%r14), %rsi
  movl $4, %edx
  jmp basis_names_ok__pin⸩

def b8 : Program := ⸨prog|
basis_names_ok__empty:
  leaq 9600(%r14), %rsi
  movl $2, %edx
  jmp basis_names_ok__pin⸩

def b9 : Program := ⸨prog|
basis_names_ok__false:
  leaq 9856(%r14), %rsi
  movl $2, %edx⸩

def b10 : Program := ⸨prog|
basis_names_ok__pin:
  movq %rbx, %rdi
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  jmp pin_list_ok⸩

def b11 : Program := ⸨prog|
basis_names_ok__yes:
  movl $1, %eax
  jmp basis_names_ok__out⸩

def b12 : Program := ⸨prog|
basis_names_ok__no:
  xorl %eax, %eax⸩

def b13 : Program := ⸨prog|
basis_names_ok__out:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13

variable [XHost]

/-! ## The contract -/

structure BArgs where
  S : BitVec 64
  B : BitVec 64
  st : Store
  img : StoreImg
  hs : List (BitVec 32)
  d : DeclImg
  k : Nat
  r : DeclH
  D : Declaration
  lo : BitVec 64
  lim : BitVec 64

variable [XHost]

/-! The definitions above, as `rfl` lemmas for the modules that import this one. -/

end ConLecheX86.Prove.F9.BasisNames
