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
import ConLecheX86.F2.Prove.Walk.KeyHas
import ConLecheX86.F2.Prove.F11.ViewK
import ConLecheX86.F2.Prove.F7.LeafQueue

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumAcc)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Same SeenLE KeepA)
open ConLecheX86.F2.Prove.F11 (KWalkCells KDoorAfter)

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.Leaf
open_if_ns ConLecheX86.Prove.F7.IotaB.Leaf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB ConLecheX86.Prove.F7.IotaB.Leaf

def gt : Program := ⸨prog|
leaf_guard:
  testb $1, 96(%r14)
  jne leaf_guard_b⸩

def g0 : Program := ⸨prog|
leaf_guard__door:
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

/-- `leaf_guard__room:` (11 instructions). -/
def g2 : Program := ⸨prog|
leaf_guard__room:
  cmpq $4128, %rax
  jb cl_exhausted
  subq $4128, %rsp
  movl %edi, %ebp
  movl %esi, %ebx
  movq $0, 4096(%rsp)
  movl %edi, 4108(%rsp)
  movl %esi, 4112(%rsp)
  movq %r13, 4120(%rsp)
  addl $65536, 3640(%r14)
  jb leaf_guard__wrap1⸩

/-- `leaf_guard__run1:` (10 instructions). -/
def g3 : Program := ⸨prog|
leaf_guard__run1:
  movl 3908(%r14), %eax
  movl %eax, 4104(%rsp)
  movl $0, 3908(%r14)
  movl 3640(%r14), %r11d
  shlq $32, %r11
  movq 928(%r14), %r10
  xorl %esi, %esi
  xorl %edx, %edx
  xorl %edi, %edi
  movl %ebx, %r8d⸩

/-- `leaf_guard__put:` (11 instructions). -/
def g4 : Program := ⸨prog|
leaf_guard__put:
  testl $256, 0(%r15,%r8,4)
  je leaf_guard__second
  leaq (%r11,%r8), %rax
  imulq $-1640531535, %rax, %rcx
  shrq $29, %rcx
  andl $262142, %ecx
  cmpq %rax, 278921216(%r14,%rcx,8)
  je leaf_guard__second
  ja leaf_guard__other
  movq %rax, 278921216(%r14,%rcx,8)
  movl $1, 278921224(%r14,%rcx,8)⸩

/-- `leaf_guard__new:` (6 instructions). -/
def g5 : Program := ⸨prog|
leaf_guard__new:
  movq %rdx, %rcx
  shlq $4, %rcx
  movq %r8, 12582912(%r10,%rcx)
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

/-- `leaf_guard__look:` (14 instructions). -/
def g7 : Program := ⸨prog|
leaf_guard__look:
  cmpq %rdx, %rsi
  jae leaf_guard__walk1
  movq %rsi, %rcx
  shlq $4, %rcx
  movl 12582912(%r10,%rcx), %ecx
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

/-- `leaf_guard__walk1:` (14 instructions). -/
def g10 : Program := ⸨prog|
leaf_guard__walk1:
  shlq $4, %rdx
  movq $0, 12582912(%r10,%rdx)
  movl %ebp, %edi
  movq %rsp, %rbp
  leaq -8(%rsp), %rax
  movq %rax, 3920(%r14)
  callq leaf_go
  cmpq $0, 3920(%r14)
  je leaf_guard__full
  movl $1, %eax
  cmpq $0, 4096(%rsp)
  je leaf_guard__out
  addl $65536, 3640(%r14)
  jb leaf_guard__wrap2⸩

/-- `leaf_guard__run2:` (11 instructions). -/
def g11 : Program := ⸨prog|
leaf_guard__run2:
  movq 4096(%rsp), %r8
  movl %ebx, %edi
  movq %rsp, %rbp
  leaq -8(%rsp), %rax
  movq %rax, 3920(%r14)
  callq leaf_mark
  cmpq $0, 3920(%r14)
  je leaf_guard__full
  xorl %eax, %eax
  testq %r8, %r8
  sete %al⸩

/-- `leaf_guard__out:` (7 instructions). -/
def g12 : Program := ⸨prog|
leaf_guard__out:
  movl 4104(%rsp), %ecx
  movl %ecx, 3908(%r14)
  addq $4128, %rsp
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def go : Program := ⸨prog|
leaf_guard__other:
  movq %rdx, %rcx
  shlq $4, %rcx⸩

def gi : Program := ⸨prog|
leaf_guard__in:
  subq $16, %rcx
  jb leaf_guard__new
  cmpq %r8, 12582912(%r10,%rcx)
  jne leaf_guard__in
  jmp leaf_guard__second⸩

/-- `leaf_guard__wrap1:` (2 instructions). -/
def g13 : Program := ⸨prog|
leaf_guard__wrap1:
  callq bw_clear
  jmp leaf_guard__run1⸩

/-- `leaf_guard__wrap2:` (2 instructions). -/
def g14 : Program := ⸨prog|
leaf_guard__wrap2:
  callq bw_clear
  jmp leaf_guard__run2⸩

def g14n1 : Program := ⸨prog|
leaf_guard__full:
  movl 4104(%rsp), %ecx
  movl %ecx, 3908(%r14)
  subq $1, 96(%r14)
  movl 4108(%rsp), %edi
  movl 4112(%rsp), %esi
  movq 4120(%rsp), %r13
  addq $4128, %rsp
  popq %r12
  popq %rbp
  popq %rbx
  jmp leaf_guard_b⸩

def g14n1F : Program := ⸨prog|
  retq⸩

/-- `leaf_go:` (12 instructions). -/
def l0 : Program := ⸨prog|
leaf_go:
  movl 0(%r15,%rdi,4), %eax
  testl $256, %eax
  je leaf_go__ret
  movl 3640(%r14), %edx
  shlq $32, %rdx
  addq %rdi, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $29, %rcx
  andl $262142, %ecx
  cmpq %rdx, 278921216(%r14,%rcx,8)
  je leaf_go__ret
  ja leaf_go__over⸩

/-- `leaf_go__enter:` (19 instructions). -/
def l1 : Program := ⸨prog|
leaf_go__enter:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movq %rdx, 278921216(%r14,%rcx,8)
  movl $1, 278921224(%r14,%rcx,8)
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

def l9 : Program := ⸨prog|
leaf_go__out:
  popq %rbx⸩

def l10 : Program := ⸨prog|
leaf_go__ret:
  retq⸩

def lo : Program := ⸨prog|
leaf_go__over:
  callq wk_look
  testl %eax, %eax
  jne leaf_go__ret
  movq 928(%r14), %r10⸩

def li : Program := ⸨prog|
leaf_go__in:
  movq 12582912(%r10), %r9
  cmpq %rdi, %r9
  je leaf_go__ret
  addq $16, %r10
  testq %r9, %r9
  jne leaf_go__in
  cmpl $-1, 3908(%r14)
  jae wk_own_full
  movl 0(%r15,%rdi,4), %eax
  jmp leaf_go__enter⸩

/-- `leaf_mark:` (12 instructions). -/
def k0 : Program := ⸨prog|
leaf_mark:
  movl 0(%r15,%rdi,4), %eax
  testl $256, %eax
  je leaf_mark__ret
  movl 3640(%r14), %edx
  shlq $32, %rdx
  addq %rdi, %rdx
  imulq $-1640531535, %rdx, %rcx
  shrq $29, %rcx
  andl $262142, %ecx
  cmpq %rdx, 278921216(%r14,%rcx,8)
  je leaf_mark__ret
  ja leaf_mark__over⸩

/-- `leaf_mark__enter:` (19 instructions). -/
def k1 : Program := ⸨prog|
leaf_mark__enter:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movq %rdx, 278921216(%r14,%rcx,8)
  movl $1, 278921224(%r14,%rcx,8)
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

def k8 : Program := ⸨prog|
leaf_mark__out:
  popq %rbx⸩

def k9 : Program := ⸨prog|
leaf_mark__ret:
  retq⸩

def ko : Program := ⸨prog|
leaf_mark__over:
  pushq %r8
  callq wk_look
  popq %r8
  testl %eax, %eax
  jne leaf_mark__ret
  cmpl $-1, 3908(%r14)
  jae wk_own_full
  movl 0(%r15,%rdi,4), %eax
  jmp leaf_mark__enter⸩

/-- The text's blocks, in order. -/
def code : Program :=
  gt ++ g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ go ++ gi ++ g13 ++ g14 ++ g14n1 ++ g14n1F ++
  l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++ lo ++ li ++
  k0 ++ k1 ++ k2 ++ k3 ++ k4 ++ k5 ++ k6 ++ k7 ++ k8 ++ k9 ++ ko

/-! ## `leaf_go` -/

structure GoArgs where
  st : Store
  img : StoreImg2
  lim : BitVec 64
  c : NumSt
  lo : BitVec 64
  /-- leaves that are known already: in the collecting walk they need not be collected -/
  A : List Handle
  m : Bool
  b : Blk
  e : Handle
  wb : BitVec 64 := 0#64
  ws : List (BitVec 64) := []

abbrev Known (st : Store) (A : List Handle) : Nat → Prop := fun n => ∀ l ∈ Lf st n, l ∈ A

def Queued (x : GoArgs) : Prop := x.ws.length = aWords ∧ x.wb.toNat + 8 * aWords ≤ 2 ^ 64 ∧ Queue x.ws (Known x.st x.A)

theorem Known.done {st : Store} {A : List Handle} {n : Nat} (h : Known st A n) (b : Blk) : Done A false b (Lf st n) := fun l hl => .inr (h l hl)

abbrev DoneAt (st : Store) (A : List Handle) (m : Bool) (b : Blk) : Nat → Prop := fun n => Done A m b (Lf st n)

def BlkCore (sb : BitVec 64) : Bool → Blk → SepProp
  | false, b => ConLecheX86.Prove.Store.pointsToWords32 sb b.F ∗ ((sb + 4096#64) ↦₆₄ BitVec.ofNat 64 b.c)
  | true, b => ConLecheX86.Prove.Store.pointsToWords32 sb b.F ∗ memRegion (sb + 4096#64) 8

def GoMem (x : GoArgs) (B S sb r : BitVec 64) (c : NumSt) (b : Blk) : SepProp :=
  (X86WP.Heap.pointsToWords32 B x.img.us) ∗ KWalkCells S x.lim c ∗ BlkCore sb x.m b ∗ memRegion x.lo (r.toNat - x.lo.toNat)

def GoMemQ (x : GoArgs) (B S sb r : BitVec 64) (c : NumSt) (b : Blk) : SepProp := GoMem x B S sb r c b ∗ QArea S x.wb x.ws

def GoPre (x : GoArgs) : Prop :=
  StoreImgOK2 x.st x.img ∧ (x.st.decodeE x.e).isSome ∧ BlkOK x.m x.b ∧ NumOK x.c ∧ 1 ≤ x.c.num ∧ SeenLE (DoneAt x.st x.A x.m x.b) x.c.num x.c x.e ∧
    x.lo.toNat + 48 ≤ x.lim.toNat

def GoPost (x : GoArgs) (b' : Blk) (c' : NumSt) : Prop :=
  BlkOK x.m b' ∧ ConLecheX86.Prove.F7.IotaB.Leaf.Grows x.m x.b b' (Lf x.st x.e) ∧ Done x.A x.m b' (Lf x.st x.e) ∧ NumOK c' ∧ Same x.c c' ∧
    SeenLE (DoneAt x.st x.A x.m b') x.c.num c' x.e ∧ KeepA x.c.num x.c c' x.e

variable [XHost]

/-- **The contract of `leaf_go`** for entries with `e < N` (the proof's induction on the handle). -/
def leafGoC (N : Nat) : Contract GoArgs where
  pre x t := GoMemQ x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec x.c x.b
  args x t := t.regs.rdi.toBitVec.toNat = x.e ∧ x.e < N ∧ GoPre x ∧ Queued x ∧ x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat ∧ x.m = false
  post x t s := ∃∗ r : Blk × NumSt, ⌜GoPost x r.1 r.2⌝ ∗
    GoMemQ x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec r.2 r.1
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK t.regs.r15.toBitVec (4 * x.img.us.length) ∧ WrOK t.regs.r14.toBitVec 4096 ∧ NumAcc t.regs.r14.toBitVec ∧
    WrOK t.regs.rbp.toBitVec 4120 ∧ WrOK x.wb (8 * aWords) ∧ StackArea x.lo t.regs.rsp.toBitVec

/-! ## `leaf_mark` -/

def leafMarkC (N : Nat) : Contract GoArgs where
  pre x t := GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec x.c x.b
  args x t := t.regs.rdi.toBitVec.toNat = x.e ∧ x.e < N ∧ GoPre x ∧ x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat ∧ x.m = true ∧ t.regs.r8.toBitVec.toNat = x.b.c ∧ 0 < x.b.c
  post x t s := ∃∗ r : Blk × NumSt, ⌜GoPost x r.1 r.2 ∧ s.regs.r8.toBitVec.toNat = r.1.c⌝ ∗
    GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec r.2 r.1
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK t.regs.r15.toBitVec (4 * x.img.us.length) ∧ WrOK t.regs.r14.toBitVec 4096 ∧ NumAcc t.regs.r14.toBitVec ∧
    WrOK t.regs.rbp.toBitVec 4120 ∧ StackArea x.lo t.regs.rsp.toBitVec

/-! ## `leaf_guard` -/

/-- The ghost values of a call of `leaf_guard`. -/
structure GuardArgs where
  st : Store
  img : StoreImg2
  lim : BitVec 64
  nst : NumSt
  lo : BitVec 64
  wbase : BitVec 64
  mws : List (BitVec 64)
  gen : BitVec 32

def Aside (S : BitVec 64) (gen : BitVec 32) : SepProp := ((S + 532#64) ↦₃₂ gen) ∗ memRegion (S + 3920#64) 8

/-- The memory of a call of `leaf_guard`. -/
def GuardMem (x : GuardArgs) (B S r : BitVec 64) (c : NumSt) (gen : BitVec 32) (ws : List (BitVec 64)) : SepProp :=
  (X86WP.Heap.pointsToWords32 B x.img.us) ∗ KWalkCells S x.lim c ∗ QArea S x.wbase ws ∗ Aside S gen ∗ memRegion x.lo (r.toNat - x.lo.toNat)

def GuardPost (x : GuardArgs) (fab base : Handle) (rax : BitVec 64) (v : Bool) (c' : NumSt) (gen' : BitVec 32) (ws' : List (BitVec 64)) : Prop :=
  leafGuardS x.st fab base = some v ∧ rax.toNat = v.toNat ∧ KDoorAfter x.nst c' ∧ ws'.length = aWords ∧ StampsLe gen' ws'

def leafGuardNC : Contract GuardArgs where
  pre x t := GuardMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.nst x.gen x.mws
  args x t := StoreImgOK2 x.st x.img ∧ (x.st.viewE? t.regs.rdi.toBitVec.toNat).isSome ∧ (x.st.viewE? t.regs.rsi.toBitVec.toNat).isSome ∧ NumOK x.nst ∧
    x.lo.toNat + 80 ≤ x.lim.toNat ∧ x.mws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.mws
  post x t s := ∃∗ r : Bool × NumSt × BitVec 32 × List (BitVec 64),
    ⌜GuardPost x t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat s.regs.rax.toBitVec r.1 r.2.1 r.2.2.1 r.2.2.2⌝ ∗
    GuardMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec r.2.1 r.2.2.1 r.2.2.2
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK t.regs.r15.toBitVec (4 * x.img.us.length) ∧ WrOK t.regs.r14.toBitVec 4096 ∧ NumAcc t.regs.r14.toBitVec ∧ WrOK x.wbase (8 * aWords) ∧ StackArea x.lo t.regs.rsp.toBitVec

end ConLecheX86.F2.Prove.F7.IotaB.Leaf
