import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86Text.F9A2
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

/-- The memory of a call (the same as `PinList.LCells`): the store, the declaration area, the limit word, the H
area, and the stack area from `lo` up to the entry's `rsp`. -/
def BCells (x : BArgs) (rsp : BitVec 64) : SepProp :=
  StoreCells x.B x.S x.img ∗ DeclCells x.S x.d ∗ LimitCell x.S x.lim ∗ HCells x.S x.hs ∗
    memRegion x.lo (rsp.toNat - x.lo.toNat)

structure Facts (x : BArgs) : Prop where
  kn : x.k < x.d.n
  recAt : RecAt x.d.dw x.d.bw x.d.top x.k x.r
  dec : x.st.decD x.r = some x.D
  img : StoreImgOK x.st x.img
  pins : PinsOK x.st x.hs
  dlen : x.d.dw.length = 4 * x.d.cap
  nle : x.d.n ≤ x.d.cap
  cap58 : x.d.cap < 2 ^ 58
  tle : x.d.top ≤ x.d.bw.length
  blen : x.d.bw.length < 2 ^ 58
  slack : x.lo.toNat + 48 ≤ x.lim.toNat

variable [XHost]

def basisNamesC : Contract BArgs where
  pre x t := BCells x t.regs.rsp.toBitVec
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rdi.toBitVec = BitVec.ofNat 64 x.k ∧
    Facts x ∧ x.lo.toNat + 128 ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := BCells x t.regs.rsp.toBitVec
  res x _ s := ∃ b, basisNamesOkH x.st x.r = some b ∧ s.regs.rax.toBitVec = if b then 1#64 else 0#64
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := X86WP.RdOK x.B (8 * x.img.ws.length) ∧ X86WP.RdOK (x.S + 1080#64) 8 ∧
    X86WP.RdOK (x.S + 1112#64) 8 ∧ X86WP.RdOK x.d.db (8 * x.d.dw.length) ∧ X86WP.RdOK x.d.bb (8 * x.d.bw.length) ∧
    X86WP.RdOK (x.S + 8192#64) (4 * x.hs.length) ∧ X86WP.RdOK (x.S + 56#64) 8 ∧ StackArea x.lo t.regs.rsp.toBitVec

/-! The definitions above, as `rfl` lemmas for the modules that import this one. -/

end ConLecheX86.Prove.F9.BasisNames
