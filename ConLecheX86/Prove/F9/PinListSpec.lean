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
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Model.Parse ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F1.Decl

namespace ConLecheX86.Prove.F9.PinList

/-! ## The code -/

def b0 : Program := ⸨prog|
pin_list_ok:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $88, %rsp
  movq %rdi, 24(%rsp)
  movq %rsi, 32(%rsp)
  movq %rdx, 40(%rsp)
  movq (%rdi), %rax
  movzwl %ax, %ecx
  movq %rcx, 48(%rsp)
  movq %rax, %r8
  shrq $16, %r8
  movzwl %r8w, %r8d
  addq %rcx, %r8
  movq %r8, 56(%rsp)
  shrq $32, %rax
  movzwl %ax, %eax
  addq %r8, %rax
  cmpq %rdx, %rax
  jne pin_list_ok__no
  leaq 8(%rdi), %rbx
  movq %rsi, %r12
  xorl %ebp, %ebp⸩

def b1 : Program := ⸨prog|
pin_list_ok__m:
  cmpq 40(%rsp), %rbp
  je pin_list_ok__links
  movl $1, %eax
  cmpq 48(%rsp), %rbp
  jb pin_list_ok__cls
  movl $2, %eax
  cmpq 56(%rsp), %rbp
  jb pin_list_ok__cls
  movl $3, %eax⸩

def b2 : Program := ⸨prog|
pin_list_ok__cls:
  cmpl 0(%r12), %eax
  jne pin_list_ok__no
  movl 8(%rbx), %ecx
  cmpl 4(%r12), %ecx
  jne pin_list_ok__no
  movl 12(%rbx), %ecx
  movq 1112(%r14), %r13
  leaq (%r13,%rcx,8), %r13
  movl (%r13), %ecx
  cmpl 12(%r12), %ecx
  jne pin_list_ok__no
  leaq 4(%r13), %rdi
  movq %rcx, %rsi
  callq lps_nodup
  testl %eax, %eax
  je pin_list_ok__no
  movl (%r13), %eax
  movq %rax, (%rsp)
  leaq 16(%r12), %rax
  movq %rax, 8(%rsp)
  leaq 4(%r13), %rax
  movq %rax, 16(%rsp)
  movl 16(%rbx), %edi
  movl 8(%r12), %esi
  movq %rsp, %rdx
  callq pin_eqe
  testl %eax, %eax
  je pin_list_ok__no
  movl 0(%r12), %eax
  cmpl $2, %eax
  je pin_list_ok__ctor
  cmpl $3, %eax
  je pin_list_ok__rec
  jmp pin_list_ok__next⸩

def b3 : Program := ⸨prog|
pin_list_ok__ctor:
  movl 24(%rbx), %eax
  cmpl 24(%r12), %eax
  jne pin_list_ok__no
  movl 28(%rbx), %eax
  cmpl 28(%r12), %eax
  jne pin_list_ok__no
  movl 20(%rbx), %eax
  cmpl 32(%r12), %eax
  jne pin_list_ok__no
  jmp pin_list_ok__next⸩

def b4 : Program := ⸨prog|
pin_list_ok__rec:
  movl 24(%rbx), %eax
  cmpl 24(%r12), %eax
  jne pin_list_ok__no
  movl 28(%rbx), %eax
  cmpl 28(%r12), %eax
  jne pin_list_ok__no
  xorl %eax, %eax
  testl $256, (%rbx)
  setne %al
  cmpl 32(%r12), %eax
  jne pin_list_ok__no
  movl 20(%rbx), %eax
  cmpl 36(%r12), %eax
  jne pin_list_ok__no
  movq $0, 64(%rsp)⸩

def b5 : Program := ⸨prog|
pin_list_ok__rl:
  movq 64(%rsp), %rax
  movl 20(%rbx), %ecx
  cmpq %rcx, %rax
  je pin_list_ok__rlend
  movq %rax, %rcx
  shlq $4, %rcx
  leaq 32(%rbx,%rcx), %rcx
  imulq $32, %rax, %rdx
  leaq 40(%r12,%rdx), %rdx
  movl (%rcx), %eax
  cmpl 0(%rdx), %eax
  jne pin_list_ok__no
  movl 4(%rcx), %eax
  cmpl 4(%rdx), %eax
  jne pin_list_ok__no
  cmpl $0, 8(%rdx)
  jne pin_list_ok__no
  movl 8(%rcx), %edi
  movl 20(%rdx), %esi
  movq %rsp, %rdx
  callq pin_eqe
  testl %eax, %eax
  je pin_list_ok__no
  addq $1, 64(%rsp)
  jmp pin_list_ok__rl⸩

def b6 : Program := ⸨prog|
pin_list_ok__rlend:
  movl 20(%rbx), %eax
  shlq $4, %rax
  addq %rax, %rbx⸩

def b7 : Program := ⸨prog|
pin_list_ok__next:
  addq $32, %rbx
  addq $128, %r12
  addq $1, %rbp
  jmp pin_list_ok__m⸩

def b8 : Program := ⸨prog|
pin_list_ok__links:
  cmpq $0, 40(%rsp)
  je pin_list_ok__yes
  movq 24(%rsp), %rdi
  leaq 8(%rdi), %rbx
  movl 12(%rbx), %ecx
  movq 1112(%r14), %rax
  leaq (%rax,%rcx,8), %rax
  movq %rax, 72(%rsp)
  movq 32(%rsp), %r12
  xorl %ebp, %ebp⸩

def b9 : Program := ⸨prog|
pin_list_ok__l:
  cmpq 40(%rsp), %rbp
  je pin_list_ok__yes
  cmpq 48(%rsp), %rbp
  jb pin_list_ok__lnext
  cmpq 56(%rsp), %rbp
  jb pin_list_ok__lctor
  movq $0, 64(%rsp)⸩

def b10 : Program := ⸨prog|
pin_list_ok__lr:
  movq 64(%rsp), %rax
  cmpl 36(%r12), %eax
  je pin_list_ok__lrend
  imulq $32, %rax, %rdx
  leaq 40(%r12,%rdx), %rdx
  movl 0(%rdx), %edi
  movq 32(%rsp), %rsi
  xorl %ecx, %ecx⸩

def b11 : Program := ⸨prog|
pin_list_ok__lt:
  cmpq 40(%rsp), %rcx
  je pin_list_ok__no
  imulq $128, %rcx, %rax
  cmpl 4(%rsi,%rax), %edi
  je pin_list_ok__ltfound
  addq $1, %rcx
  jmp pin_list_ok__lt⸩

def b12 : Program := ⸨prog|
pin_list_ok__ltfound:
  movq %rcx, 80(%rsp)
  movq 24(%rsp), %rdi
  movq %rcx, %rsi
  callq blk_member
  movl 12(%rax), %ecx
  movq 1112(%r14), %rdx
  leaq (%rdx,%rcx,8), %rdi
  movl 12(%rbx), %ecx
  leaq (%rdx,%rcx,8), %rsi
  movq 80(%rsp), %rcx
  imulq $128, %rcx, %rcx
  addq 32(%rsp), %rcx
  movq %r12, %rdx
  callq pin_link_ok
  testl %eax, %eax
  je pin_list_ok__no
  addq $1, 64(%rsp)
  jmp pin_list_ok__lr⸩

def b13 : Program := ⸨prog|
pin_list_ok__lrend:
  movl 20(%rbx), %eax
  shlq $4, %rax
  addq %rax, %rbx
  jmp pin_list_ok__lnext⸩

def b14 : Program := ⸨prog|
pin_list_ok__lctor:
  movl 12(%rbx), %ecx
  movq 1112(%r14), %rdx
  leaq (%rdx,%rcx,8), %rax
  movl (%rax), %esi
  leaq 4(%rax), %rdi
  movq 72(%rsp), %r8
  movl (%r8), %ecx
  leaq 4(%r8), %rdx
  callq lps_eq
  testl %eax, %eax
  je pin_list_ok__no⸩

def b15 : Program := ⸨prog|
pin_list_ok__lnext:
  addq $32, %rbx
  addq $128, %r12
  addq $1, %rbp
  jmp pin_list_ok__l⸩

def b16 : Program := ⸨prog|
pin_list_ok__yes:
  movl $1, %eax
  jmp pin_list_ok__out⸩

def b17 : Program := ⸨prog|
pin_list_ok__no:
  xorl %eax, %eax⸩

def b18 : Program := ⸨prog|
pin_list_ok__out:
  addq $88, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program :=
  b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++
    b17 ++ b18

/-- The directives of the file after `pin_list_ok` (the functions `pin_link_ok` and `blk_member`). -/
def textRest : Program := ConLecheX86.Text.F9A2.fn.pin_list_ok.drop 221

set_option maxRecDepth 8192 in
/-- **The hand-written blocks are the reader's reading of the pinned text**: the function `pin_list_ok` is its first 221 directives. -/
theorem code_in_text : ConLecheX86.Text.F9A2.fn.pin_list_ok = code ++ textRest := by rfl

/-! ## The contract -/

/-- The ghost values of a call: the state block `S` (`r14`), the arena base `B` (`r15`), the store and its image,
the H area's cells, the declaration area's image `d` (BLOCK: `d.bb`, `d.bw`, `d.top`), the header's word `o` in
BLOCK, the first pin record `r0` and the count `n`, the block's members as parsed (`block`) and decoded (`blk`),
the pinned constants (`pins`), the stack area's lowest byte and the limit word. -/
structure LArgs where
  S : BitVec 64
  B : BitVec 64
  st : Store
  img : StoreImg
  hs : List (BitVec 32)
  d : DeclImg
  o : Nat
  r0 : Nat
  n : Nat
  block : List CInfoH
  blk : List ConstantInfo
  pins : List ConstantInfo
  lo : BitVec 64
  lim : BitVec 64

/-- The memory of a call: the store, the declaration area (BLOCK among it), the limit word, the H area, and the
stack area from `lo` up to the entry's `rsp`. -/
def LCells (x : LArgs) (rsp : BitVec 64) : SepProp :=
  StoreCells x.B x.S x.img ∗ DeclCells x.S x.d ∗ LimitCell x.S x.lim ∗ HCells x.S x.hs ∗
    memRegion x.lo (rsp.toNat - x.lo.toNat)

variable [XHost]

/-! The definitions above, as `rfl` lemmas for the modules that import this one. -/

omit [XHost] in
theorem lcells_def (x : LArgs) (rsp : BitVec 64) : LCells x rsp =
    (StoreCells x.B x.S x.img ∗ DeclCells x.S x.d ∗ LimitCell x.S x.lim ∗ HCells x.S x.hs ∗
      memRegion x.lo (rsp.toNat - x.lo.toNat)) := rfl

end ConLecheX86.Prove.F9.PinList
