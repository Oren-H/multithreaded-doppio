import ConLecheX86.Prove.F7.LeafModel
import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.Walk.Wrap
import X86WP.Mech.Contract
import Kraken.X64.Parser
import ConLecheX86Text.G7b1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F7.IotaB.Leaf

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

def g0 : Program := ⸨prog|
leaf_guard:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    testl $256, 0(%r15,%rdi,8)
    jne leaf_guard__walk
    movl $1, %eax
    retq⸩

def g1 : Program := ⸨prog|
leaf_guard__walk:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted⸩

def g2 : Program := ⸨prog|
leaf_guard__room:
    cmpq $4128, %rax
    jb cl_exhausted
    subq $4128, %rsp
    movl %edi, %ebp
    movl %esi, %ebx
    movq $0, 4096(%rsp)
    movq $0, 4104(%rsp)
    movq $0, 4112(%rsp)
    addl $1, 532(%r14)
    jb leaf_guard__wrap1⸩

def g3 : Program := ⸨prog|
leaf_guard__run1:
    movl %ebp, %edi
    movq %rsp, %rsi
    callq leaf_go
    movq $1, 4104(%rsp)
    addl $1, 532(%r14)
    jb leaf_guard__wrap2⸩

def g4 : Program := ⸨prog|
leaf_guard__run2:
    movl %ebx, %edi
    movq %rsp, %rsi
    callq leaf_go
    xorl %eax, %eax
    movq 4112(%rsp), %rcx
    cmpq 4096(%rsp), %rcx
    sete %al
    addq $4128, %rsp
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def g5 : Program := ⸨prog|
leaf_guard__wrap1:
    callq walk_wrap
    jmp leaf_guard__run1⸩

def g6 : Program := ⸨prog|
leaf_guard__wrap2:
    callq walk_wrap
    jmp leaf_guard__run2⸩

def l0 : Program := ⸨prog|
leaf_go:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl %edi, %edi
    movq 0(%r15,%rdi,8), %rax
    testl $256, %eax
    je leaf_go__ret
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    addq $12582912, %rcx
    movl 532(%r14), %edx
    cmpq %rdi, 0(%rcx)
    jne leaf_go__enter
    cmpl %edx, 8(%rcx)
    je leaf_go__ret⸩

def l1 : Program := ⸨prog|
leaf_go__enter:
    movq %rdi, 0(%rcx)
    movl %edx, 8(%rcx)
    movl $1, 12(%rcx)
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    cmpb $5, %al
    je leaf_go__two
    cmpb $6, %al
    je leaf_go__two
    cmpb $7, %al
    je leaf_go__two
    cmpb $2, %al
    je leaf_go__fvar
    cmpb $8, %al
    je leaf_go__let
    cmpb $11, %al
    je leaf_go__proj
    jmp leaf_go__out⸩

def l2 : Program := ⸨prog|
leaf_go__two:
    movl 8(%r15,%rbx,8), %edi
    movq %rbp, %rsi
    callq leaf_go
    movl 12(%r15,%rbx,8), %edi
    movq %rbp, %rsi
    callq leaf_go
    jmp leaf_go__out⸩

def l3 : Program := ⸨prog|
leaf_go__let:
    movl 8(%r15,%rbx,8), %edi
    movq %rbp, %rsi
    callq leaf_go
    movl 12(%r15,%rbx,8), %edi
    movq %rbp, %rsi
    callq leaf_go
    movl 24(%r15,%rbx,8), %edi
    movq %rbp, %rsi
    callq leaf_go
    jmp leaf_go__out⸩

def l4 : Program := ⸨prog|
leaf_go__proj:
    movl 12(%r15,%rbx,8), %edi
    movq %rbp, %rsi
    callq leaf_go
    jmp leaf_go__out⸩

def l5 : Program := ⸨prog|
leaf_go__fvar:
    movq 4096(%rbp), %r8
    cmpq $0, 4104(%rbp)
    jne leaf_go__mark
    xorl %ecx, %ecx⸩

def l6 : Program := ⸨prog|
leaf_go__scan0:
    cmpq %r8, %rcx
    je leaf_go__append
    cmpl %ebx, (%rbp,%rcx,4)
    je leaf_go__type
    addq $1, %rcx
    jmp leaf_go__scan0⸩

def l7 : Program := ⸨prog|
leaf_go__append:
    cmpq $1024, %r8
    je cl_exhausted
    movl %ebx, (%rbp,%r8,4)
    addq $1, %r8
    movq %r8, 4096(%rbp)
    jmp leaf_go__type⸩

def l8 : Program := ⸨prog|
leaf_go__mark:
    movq 4112(%rbp), %rcx
    movq %rcx, %r9⸩

def l9 : Program := ⸨prog|
leaf_go__scan1:
    cmpq %r8, %rcx
    je leaf_go__type
    cmpl %ebx, (%rbp,%rcx,4)
    je leaf_go__hit
    addq $1, %rcx
    jmp leaf_go__scan1⸩

def l10 : Program := ⸨prog|
leaf_go__hit:
    movl (%rbp,%r9,4), %edx
    movl %edx, (%rbp,%rcx,4)
    movl %ebx, (%rbp,%r9,4)
    addq $1, %r9
    movq %r9, 4112(%rbp)⸩

def l11 : Program := ⸨prog|
leaf_go__type:
    movl 12(%r15,%rbx,8), %edi
    movq %rbp, %rsi
    callq leaf_go⸩

def l12 : Program := ⸨prog|
leaf_go__out:
    popq %r12
    popq %rbp
    popq %rbx⸩

def l13 : Program := ⸨prog|
leaf_go__ret:
    retq⸩

def code : Program :=
  g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++
    l11 ++ l12 ++ l13

/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.G7b1.fn.leaf_guard := by rfl

/-! ## The cells -/

def WalkCells (S lim : BitVec 64) (gen : BitVec 32) (wbase : BitVec 64) (ws : List (BitVec 64)) : SepProp :=
  ((S + 56#64) ↦₆₄ lim) ∗ ((S + 532#64) ↦₃₂ gen) ∗ ((S + 928#64) ↦₆₄ wbase) ∗ (wbase ↦₆₄* ws)

/-- **The state block at `sb`** in the mode `m`: the cells `F` (`+0`), `c` (`+4096`), the mode word (`+4104`),
`found` (`+4112`). -/
def BlkCells (sb : BitVec 64) (m : Bool) (b : Blk) : SepProp :=
  ConLecheX86.Prove.Store.pointsToWords32 sb b.F ∗ ((sb + 4096#64) ↦₆₄ BitVec.ofNat 64 b.c) ∗ ((sb + 4104#64) ↦₆₄ BitVec.ofNat 64 m.toNat) ∗
    ((sb + 4112#64) ↦₆₄ BitVec.ofNat 64 b.found)

/-! ## `leaf_go` -/

/-- The ghost values of a call of `leaf_go`. -/
structure GoArgs where
  st : Store
  img : StoreImg
  lim : BitVec 64
  gen : BitVec 32
  wbase : BitVec 64
  mws : List (BitVec 64)
  lo : BitVec 64
  m : Bool
  b : Blk
  e : Handle

/-- The memory of a call of `leaf_go` (`B = r15`, `S = r14`, `sb = rsi`, `r` the entry's `rsp`), with the area
words `ws` and the block `b`. -/
def GoMem (x : GoArgs) (B S sb r : BitVec 64) (ws : List (BitVec 64)) (b : Blk) : SepProp :=
  (B ↦₆₄* x.img.ws) ∗ WalkCells S x.lim x.gen x.wbase ws ∗ BlkCells sb x.m b ∗ memRegion x.lo (r.toNat - x.lo.toNat)

/-- What `leaf_go(e)` leaves: the block `b'` and the area `ws'`. -/
def GoPost (x : GoArgs) (b' : Blk) (ws' : List (BitVec 64)) : Prop :=
  BlkOK x.m b' ∧ Grows x.m x.b b' (Lf x.st x.e) ∧ Done x.m b' (Lf x.st x.e) ∧ ws'.length = aWords ∧
    StampsLe x.gen ws' ∧ DeadExcept leafKind x.gen ws' ∧ MemoLE x.st x.m b' x.gen ws' x.e ∧
    KeepAbove x.gen x.mws ws' x.e

variable [XHost]

/-- **The contract of `leaf_go`** for entries with `e < N` (the proof's induction on the handle). -/
def leafGoC (N : Nat) : Contract GoArgs where
  pre x t := GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec t.regs.rsp.toBitVec x.mws x.b
  args x t := t.regs.rdi.toBitVec.toNat = x.e ∧ x.e < N ∧ StoreImgOK x.st x.img ∧ (x.st.decodeE x.e).isSome ∧
    BlkOK x.m x.b ∧ x.mws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.mws ∧
    DeadExcept leafKind x.gen x.mws ∧ MemoLE x.st x.m x.b x.gen x.mws x.e ∧ x.lo.toNat + 32 ≤ x.lim.toNat
  post x t s := ∃∗ r : Blk × List (BitVec 64), ⌜GoPost x r.1 r.2⌝ ∗
    GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec t.regs.rsp.toBitVec r.2 r.1
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK t.regs.r15.toBitVec (8 * x.img.ws.length) ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
    RdOK (t.regs.r14.toBitVec + 532#64) 4 ∧ RdOK (t.regs.r14.toBitVec + 928#64) 8 ∧ WrOK x.wbase (8 * aWords) ∧
    WrOK t.regs.rsi.toBitVec 4120 ∧ StackArea x.lo t.regs.rsp.toBitVec

/-! ## `leaf_guard` -/

/-- The ghost values of a call of `leaf_guard`. -/
structure GuardArgs where
  st : Store
  img : StoreImg
  lim : BitVec 64
  gen : BitVec 32
  wbase : BitVec 64
  mws : List (BitVec 64)
  lo : BitVec 64

/-- The memory of a call of `leaf_guard`. -/
def GuardMem (x : GuardArgs) (B S r : BitVec 64) (gen : BitVec 32) (ws : List (BitVec 64)) : SepProp :=
  (B ↦₆₄* x.img.ws) ∗ WalkCells S x.lim gen x.wbase ws ∗ memRegion x.lo (r.toNat - x.lo.toNat)

/-- What `leaf_guard(fab, base)` leaves: the answer `v`, the generation `gen'` and the area `ws'`. -/
def GuardPost (x : GuardArgs) (fab base : Handle) (rax : BitVec 64) (v : Bool) (gen' : BitVec 32)
    (ws' : List (BitVec 64)) : Prop :=
  leafGuardS x.st fab base = some v ∧ rax.toNat = v.toNat ∧ ws'.length = aWords ∧ StampsLe gen' ws' ∧
    (∀ k, k < 16 → k ≠ leafKind → LiveFrom k x.gen x.mws gen' ws') ∧
    ((gen' = x.gen ∧ ws' = x.mws) ∨ DeadExcept leafKind gen' ws')

/-- **The native contract of `leaf_guard`** (reservation 0; both functions start with the stack guard). -/
def leafGuardNC : Contract GuardArgs where
  pre x t := GuardMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.gen x.mws
  args x t := StoreImgOK x.st x.img ∧ (x.st.viewE? t.regs.rdi.toBitVec.toNat).isSome ∧
    (x.st.viewE? t.regs.rsi.toBitVec.toNat).isSome ∧ x.mws.length = aWords ∧ StampsLe x.gen x.mws ∧
    x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ x.lo.toNat + 32 ≤ x.lim.toNat
  post x t s := ∃∗ r : Bool × BitVec 32 × List (BitVec 64),
    ⌜GuardPost x t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat s.regs.rax.toBitVec r.1 r.2.1 r.2.2⌝ ∗
    GuardMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec r.2.1 r.2.2
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK t.regs.r15.toBitVec (8 * x.img.ws.length) ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
    WrOK (t.regs.r14.toBitVec + 532#64) 4 ∧ RdOK (t.regs.r14.toBitVec + 928#64) 8 ∧ WrOK x.wbase (8 * aWords) ∧
    StackArea x.lo t.regs.rsp.toBitVec

end ConLecheX86.Prove.F7.IotaB.Leaf
