import ConLecheX86.Prove.F7.LeafModel
import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.Walk.Wrap
import X86WP.Mech.Contract
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.LeafGuardC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.Leaf
open_if_ns ConLecheX86.Prove.F7.IotaB.Leaf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB ConLecheX86.Prove.F7.IotaB.Leaf

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

/-- `leaf_guard:` (6 instructions). -/
def g0 : Program := ⸨prog|
leaf_guard:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  testl $256, 0(%r15,%rdi,4)
  jne leaf_guard__walk
  movl $1, %eax
  retq⸩

/-- `leaf_guard__walk:` (6 instructions). -/
def g1 : Program := ⸨prog|
leaf_guard__walk:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted⸩

/-- `leaf_guard__room:` (8 instructions). -/
def g2 : Program := ⸨prog|
leaf_guard__room:
  cmpq $4128, %rax
  jb cl_exhausted
  subq $4128, %rsp
  movl %edi, %ebp
  movl %esi, %ebx
  movq $0, 4096(%rsp)
  addl $1, 532(%r14)
  jb leaf_guard__wrap1⸩

/-- `leaf_guard__run1:` (7 instructions). -/
def g3 : Program := ⸨prog|
leaf_guard__run1:
  movq 928(%r14), %r10
  movl 532(%r14), %r11d
  movabsq $11400714819323198485, %r9
  xorl %esi, %esi
  xorl %edx, %edx
  xorl %edi, %edi
  movl %ebx, %r8d⸩

/-- `leaf_guard__put:` (10 instructions). -/
def g4 : Program := ⸨prog|
leaf_guard__put:
  testl $256, 0(%r15,%r8,4)
  je leaf_guard__second
  movq %r9, %rcx
  imulq %r8, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  cmpq %r8, 12582912(%r10,%rcx)
  jne leaf_guard__new
  cmpl %r11d, 12582920(%r10,%rcx)
  je leaf_guard__second⸩

/-- `leaf_guard__new:` (6 instructions). -/
def g5 : Program := ⸨prog|
leaf_guard__new:
  movq %r8, 12582912(%r10,%rcx)
  movl %r11d, 12582920(%r10,%rcx)
  movl %r8d, (%rsp,%rdx,4)
  addq $1, %rdx
  cmpq $16, %rdx
  jae leaf_guard__walk1⸩

/-- `leaf_guard__second:` (4 instructions). -/
def g6 : Program := ⸨prog|
leaf_guard__second:
  movl %edi, %r8d
  xorl %edi, %edi
  testl %r8d, %r8d
  jne leaf_guard__put⸩

/-- `leaf_guard__look:` (12 instructions). -/
def g7 : Program := ⸨prog|
leaf_guard__look:
  cmpq %rdx, %rsi
  jae leaf_guard__walk1
  movl (%rsp,%rsi,4), %ecx
  addq $1, %rsi
  movzbl 0(%r15,%rcx,4), %eax
  cmpl $5, %eax
  jb leaf_guard__fvar
  cmpl $7, %eax
  ja leaf_guard__more
  movl 8(%r15,%rcx,4), %r8d
  movl 4(%r15,%rcx,4), %edi
  jmp leaf_guard__put⸩

/-- `leaf_guard__more:` (3 instructions). -/
def g8 : Program := ⸨prog|
leaf_guard__more:
  cmpl $8, %eax
  jne leaf_guard__fvar
  movl 24(%r15,%rcx,4), %edi⸩

/-- `leaf_guard__fvar:` (2 instructions). -/
def g9 : Program := ⸨prog|
leaf_guard__fvar:
  movl 12(%r15,%rcx,4), %r8d
  jmp leaf_guard__put⸩

/-- `leaf_guard__walk1:` (8 instructions). -/
def g10 : Program := ⸨prog|
leaf_guard__walk1:
  movl %ebp, %edi
  movq %rsp, %rbp
  callq leaf_go
  movl $1, %eax
  cmpq $0, 4096(%rsp)
  je leaf_guard__out
  addl $1, 532(%r14)
  jb leaf_guard__wrap2⸩

/-- `leaf_guard__run2:` (9 instructions). -/
def g11 : Program := ⸨prog|
leaf_guard__run2:
  movq 928(%r14), %r10
  movl 532(%r14), %r11d
  movq 4096(%rsp), %r8
  movl %ebx, %edi
  movq %rsp, %rbp
  callq leaf_mark
  xorl %eax, %eax
  testq %r8, %r8
  sete %al⸩

/-- `leaf_guard__out:` (5 instructions). -/
def g12 : Program := ⸨prog|
leaf_guard__out:
  addq $4128, %rsp
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `leaf_guard__wrap1:` (2 instructions). -/
def g13 : Program := ⸨prog|
leaf_guard__wrap1:
  callq walk_wrap
  jmp leaf_guard__run1⸩

/-- `leaf_guard__wrap2:` (2 instructions). -/
def g14 : Program := ⸨prog|
leaf_guard__wrap2:
  callq walk_wrap
  jmp leaf_guard__run2⸩

/-- `leaf_go:` (11 instructions). -/
def l0 : Program := ⸨prog|
leaf_go:
  movl 0(%r15,%rdi,4), %eax
  testl $256, %eax
  je leaf_go__ret
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  cmpq %rdi, 12582912(%r10,%rcx)
  jne leaf_go__enter
  cmpl %r11d, 12582920(%r10,%rcx)
  je leaf_go__ret⸩

/-- `leaf_go__enter:` (19 instructions). -/
def l1 : Program := ⸨prog|
leaf_go__enter:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movq %rdi, 12582912(%r10,%rcx)
  movl %r11d, 12582920(%r10,%rcx)
  pushq %rbx
  movq %rdi, %rbx
  cmpb $5, %al
  je leaf_go__two
  cmpb $2, %al
  je leaf_go__fvar
  cmpb $6, %al
  je leaf_go__two
  cmpb $7, %al
  je leaf_go__two
  cmpb $8, %al
  je leaf_go__let
  cmpb $11, %al
  je leaf_go__proj
  jmp leaf_go__out⸩

/-- `leaf_go__two:` (5 instructions). -/
def l2 : Program := ⸨prog|
leaf_go__two:
  movl 4(%r15,%rbx,4), %edi
  callq leaf_go
  movl 8(%r15,%rbx,4), %edi
  popq %rbx
  jmp leaf_go⸩

/-- `leaf_go__let:` (7 instructions). -/
def l3 : Program := ⸨prog|
leaf_go__let:
  movl 8(%r15,%rbx,4), %edi
  callq leaf_go
  movl 12(%r15,%rbx,4), %edi
  callq leaf_go
  movl 24(%r15,%rbx,4), %edi
  popq %rbx
  jmp leaf_go⸩

/-- `leaf_go__proj:` (3 instructions). -/
def l4 : Program := ⸨prog|
leaf_go__proj:
  movl 12(%r15,%rbx,4), %edi
  popq %rbx
  jmp leaf_go⸩

/-- `leaf_go__fvar:` (4 instructions). -/
def l5 : Program := ⸨prog|
leaf_go__fvar:
  movq 4096(%rbp), %r8
  xorl %ecx, %ecx
  cmpq %r8, %rcx
  je leaf_go__append⸩

/-- `leaf_go__scan0:` (5 instructions). -/
def l6 : Program := ⸨prog|
leaf_go__scan0:
  cmpl %ebx, (%rbp,%rcx,4)
  je leaf_go__type
  addq $1, %rcx
  cmpq %r8, %rcx
  jne leaf_go__scan0⸩

/-- `leaf_go__append:` (5 instructions). -/
def l7 : Program := ⸨prog|
leaf_go__append:
  cmpq $1024, %r8
  je cl_exhausted
  movl %ebx, (%rbp,%r8,4)
  addq $1, %r8
  movq %r8, 4096(%rbp)⸩

/-- `leaf_go__type:` (3 instructions). -/
def l8 : Program := ⸨prog|
leaf_go__type:
  movl 12(%r15,%rbx,4), %edi
  popq %rbx
  jmp leaf_go⸩

/-- `leaf_go__out:` (1 instructions). -/
def l9 : Program := ⸨prog|
leaf_go__out:
  popq %rbx⸩

/-- `leaf_go__ret:` (1 instructions). -/
def l10 : Program := ⸨prog|
leaf_go__ret:
  retq⸩

/-- `leaf_mark:` (11 instructions). -/
def k0 : Program := ⸨prog|
leaf_mark:
  movl 0(%r15,%rdi,4), %eax
  testl $256, %eax
  je leaf_mark__ret
  movabsq $11400714819323198485, %rcx
  imulq %rdi, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  cmpq %rdi, 12582912(%r10,%rcx)
  jne leaf_mark__enter
  cmpl %r11d, 12582920(%r10,%rcx)
  je leaf_mark__ret⸩

/-- `leaf_mark__enter:` (19 instructions). -/
def k1 : Program := ⸨prog|
leaf_mark__enter:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movq %rdi, 12582912(%r10,%rcx)
  movl %r11d, 12582920(%r10,%rcx)
  pushq %rbx
  movq %rdi, %rbx
  cmpb $5, %al
  je leaf_mark__two
  cmpb $2, %al
  je leaf_mark__fvar
  cmpb $6, %al
  je leaf_mark__two
  cmpb $7, %al
  je leaf_mark__two
  cmpb $8, %al
  je leaf_mark__let
  cmpb $11, %al
  je leaf_mark__type
  jmp leaf_mark__out⸩

/-- `leaf_mark__two:` (7 instructions). -/
def k2 : Program := ⸨prog|
leaf_mark__two:
  movl 4(%r15,%rbx,4), %edi
  callq leaf_mark
  testq %r8, %r8
  je leaf_mark__out
  movl 8(%r15,%rbx,4), %edi
  popq %rbx
  jmp leaf_mark⸩

/-- `leaf_mark__let:` (11 instructions). -/
def k3 : Program := ⸨prog|
leaf_mark__let:
  movl 8(%r15,%rbx,4), %edi
  callq leaf_mark
  testq %r8, %r8
  je leaf_mark__out
  movl 12(%r15,%rbx,4), %edi
  callq leaf_mark
  testq %r8, %r8
  je leaf_mark__out
  movl 24(%r15,%rbx,4), %edi
  popq %rbx
  jmp leaf_mark⸩

/-- `leaf_mark__fvar:` (1 instructions). -/
def k4 : Program := ⸨prog|
leaf_mark__fvar:
  xorl %ecx, %ecx⸩

/-- `leaf_mark__scan:` (6 instructions). -/
def k5 : Program := ⸨prog|
leaf_mark__scan:
  cmpl %ebx, (%rbp,%rcx,4)
  je leaf_mark__hit
  addq $1, %rcx
  cmpq %r8, %rcx
  jne leaf_mark__scan
  jmp leaf_mark__type⸩

/-- `leaf_mark__hit:` (4 instructions). -/
def k6 : Program := ⸨prog|
leaf_mark__hit:
  subq $1, %r8
  je leaf_mark__out
  movl (%rbp,%r8,4), %edx
  movl %edx, (%rbp,%rcx,4)⸩

/-- `leaf_mark__type:` (3 instructions). -/
def k7 : Program := ⸨prog|
leaf_mark__type:
  movl 12(%r15,%rbx,4), %edi
  popq %rbx
  jmp leaf_mark⸩

/-- `leaf_mark__out:` (1 instructions). -/
def k8 : Program := ⸨prog|
leaf_mark__out:
  popq %rbx⸩

/-- `leaf_mark__ret:` (1 instructions). -/
def k9 : Program := ⸨prog|
leaf_mark__ret:
  retq⸩

/-- The text's blocks, in order. -/
def code : Program :=
  g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++
  l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++
  k0 ++ k1 ++ k2 ++ k3 ++ k4 ++ k5 ++ k6 ++ k7 ++ k8 ++ k9

/-! ## The cells -/

/-! ## `leaf_go` -/

/-- The ghost values of a call of `leaf_go`. -/
structure GoArgs where
  st : Store
  img : StoreImg2
  lim : BitVec 64
  gen : BitVec 32
  wbase : BitVec 64
  mws : List (BitVec 64)
  lo : BitVec 64
  /-- leaves that are known already: in the collecting walk they need not be collected -/
  A : List Handle
  m : Bool
  b : Blk
  e : Handle

/-- The memory of a call of `leaf_go` (`B = r15`, `S = r14`, `sb = rbp`, `r` the entry's `rsp`), with the area
words `ws` and the block `b`. -/
def GoMem (x : GoArgs) (B S sb r : BitVec 64) (ws : List (BitVec 64)) (b : Blk) : SepProp :=
  (X86WP.Heap.pointsToWords32 B x.img.us) ∗ ConLecheX86.Prove.F7.IotaB.Leaf.WalkCells S x.lim x.gen x.wbase ws ∗ ConLecheX86.Prove.F7.IotaB.Leaf.BlkCells sb x.m b ∗ memRegion x.lo (r.toNat - x.lo.toNat)

/-- What `leaf_go(e)` leaves: the block `b'` and the area `ws'`. -/
def GoPost (x : GoArgs) (b' : Blk) (ws' : List (BitVec 64)) : Prop :=
  BlkOK x.m b' ∧ ConLecheX86.Prove.F7.IotaB.Leaf.Grows x.m x.b b' (Lf x.st x.e) ∧ Done x.A x.m b' (Lf x.st x.e) ∧ ws'.length = aWords ∧
    StampsLe x.gen ws' ∧ DeadExcept leafKind x.gen ws' ∧ MemoLE x.st x.A x.m b' x.gen ws' x.e ∧
    KeepAbove x.gen x.mws ws' x.e

variable [XHost]

/-- **The contract of `leaf_go`** for entries with `e < N` (the proof's induction on the handle). -/
def leafGoC (N : Nat) : Contract GoArgs where
  pre x t := GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec x.mws x.b
  args x t := t.regs.rdi.toBitVec.toNat = x.e ∧ x.e < N ∧ StoreImgOK2 x.st x.img ∧ (x.st.decodeE x.e).isSome ∧
    BlkOK x.m x.b ∧ x.mws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.mws ∧
    DeadExcept leafKind x.gen x.mws ∧ MemoLE x.st x.A x.m x.b x.gen x.mws x.e ∧ x.lo.toNat + 32 ≤ x.lim.toNat ∧
    t.regs.r10.toBitVec = x.wbase ∧ BitVec.setWidth 32 t.regs.r11.toBitVec = x.gen ∧ x.m = false
  post x t s := ∃∗ r : Blk × List (BitVec 64), ⌜GoPost x r.1 r.2⌝ ∗
    GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec r.2 r.1
  res _ t s := s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK t.regs.r15.toBitVec (4 * x.img.us.length) ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
    RdOK (t.regs.r14.toBitVec + 532#64) 4 ∧ RdOK (t.regs.r14.toBitVec + 928#64) 8 ∧ WrOK x.wbase (8 * aWords) ∧
    WrOK t.regs.rbp.toBitVec 4120 ∧ StackArea x.lo t.regs.rsp.toBitVec

/-! ## `leaf_mark` -/

/-- **The contract of `leaf_mark`**, the marking walk that ends when nothing is missing: `r8` is the number of the leaves that are missing, `F[0..r8)` are these; it is entered with at least
one. Once `r8` is 0 the post holds at every node (`Done.all`, `MemoLE.all`), so the walk may return from any depth. -/
def leafMarkC (N : Nat) : Contract GoArgs where
  pre := (leafGoC N).pre
  args x t := t.regs.rdi.toBitVec.toNat = x.e ∧ x.e < N ∧ StoreImgOK2 x.st x.img ∧ (x.st.decodeE x.e).isSome ∧
    BlkOK x.m x.b ∧ x.mws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.mws ∧
    DeadExcept leafKind x.gen x.mws ∧ MemoLE x.st x.A x.m x.b x.gen x.mws x.e ∧ x.lo.toNat + 32 ≤ x.lim.toNat ∧
    t.regs.r10.toBitVec = x.wbase ∧ BitVec.setWidth 32 t.regs.r11.toBitVec = x.gen ∧ x.m = true ∧ t.regs.r8.toBitVec.toNat = x.b.c ∧ 0 < x.b.c
  post x t s := ∃∗ r : Blk × List (BitVec 64), ⌜GoPost x r.1 r.2 ∧ s.regs.r8.toBitVec.toNat = r.1.c⌝ ∗
    GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec r.2 r.1
  res := (leafGoC N).res
  ends _ t a s := GiveUpAt t a s
  acc := (leafGoC N).acc

/-! ## `leaf_guard` -/

/-- The ghost values of a call of `leaf_guard`. -/
structure GuardArgs where
  st : Store
  img : StoreImg2
  lim : BitVec 64
  gen : BitVec 32
  wbase : BitVec 64
  mws : List (BitVec 64)
  lo : BitVec 64

/-- The memory of a call of `leaf_guard`. -/
def GuardMem (x : GuardArgs) (B S r : BitVec 64) (gen : BitVec 32) (ws : List (BitVec 64)) : SepProp :=
  (X86WP.Heap.pointsToWords32 B x.img.us) ∗ ConLecheX86.Prove.F7.IotaB.Leaf.WalkCells S x.lim gen x.wbase ws ∗ memRegion x.lo (r.toNat - x.lo.toNat)

/-- What `leaf_guard(fab, base)` leaves: the answer `v`, the generation `gen'` and the area `ws'`. -/
def GuardPost (x : GuardArgs) (fab base : Handle) (rax : BitVec 64) (v : Bool) (gen' : BitVec 32)
    (ws' : List (BitVec 64)) : Prop :=
  leafGuardS x.st fab base = some v ∧ rax.toNat = v.toNat ∧ ws'.length = aWords ∧ StampsLe gen' ws' ∧
    (∀ k, k < 16 → k ≠ leafKind → LiveFrom k x.gen x.mws gen' ws') ∧
    ((gen' = x.gen ∧ ws' = x.mws) ∨ DeadExcept leafKind gen' ws')

/-- **The native contract of `leaf_guard`** (reservation 0; `leaf_guard` starts with the stack guard, `leaf_go`
has it at `leaf_go__enter`, after the memo probe). -/
def leafGuardNC : Contract GuardArgs where
  pre x t := GuardMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.gen x.mws
  args x t := StoreImgOK2 x.st x.img ∧ (x.st.viewE? t.regs.rdi.toBitVec.toNat).isSome ∧
    (x.st.viewE? t.regs.rsi.toBitVec.toNat).isSome ∧ x.mws.length = aWords ∧ StampsLe x.gen x.mws ∧
    x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ x.lo.toNat + 32 ≤ x.lim.toNat
  post x t s := ∃∗ r : Bool × BitVec 32 × List (BitVec 64),
    ⌜GuardPost x t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat s.regs.rax.toBitVec r.1 r.2.1 r.2.2⌝ ∗
    GuardMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec r.2.1 r.2.2
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK t.regs.r15.toBitVec (4 * x.img.us.length) ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
    WrOK (t.regs.r14.toBitVec + 532#64) 4 ∧ RdOK (t.regs.r14.toBitVec + 928#64) 8 ∧ WrOK x.wbase (8 * aWords) ∧
    StackArea x.lo t.regs.rsp.toBitVec

end ConLecheX86.F2.Prove.F7.IotaB.Leaf
