import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import ConLecheX86.Pilot.Words

open Kraken.X64

open X86WP.Heap X86WP.Mech
open X86WP (XHost)

namespace ConLecheX86.Prove.Nat

/-- `NOFIT = 2^64 - 1`: the result does not fit in the caller's buffer. -/
def NOFIT : BitVec 64 := BitVec.allOnes 64

/-! ## `nat_shl`: `a * 2^s` (rdi a.ptr, rsi a.len, rdx s, rcx out.ptr, r8 out.cap) -/

/-- The ghost values of a call of `nat_shl`. -/
structure ShlArgs where
  pa : BitVec 64
  po : BitVec 64
  a : List (BitVec 64)
  o : List (BitVec 64)
  s : BitVec 64

/-- The words the result may occupy: `la + s/64 + 1`. -/
def ShlArgs.n1 (x : ShlArgs) : Nat := x.a.length + x.s.toNat / 64 + 1

/-- What the caller reads after `nat_shl`: NOFIT exactly when `a ≠ 0` (as a length) and the buffer has at most
`la + s/64` words; else `out[0, r)` reads as `Nat.shiftLeft A s`, canonical for a canonical `a`, and only
`out[0, la + s/64 + 1)` is written. -/
def ShlResult (x : ShlArgs) (r : BitVec 64) (o' : List (BitVec 64)) : Prop :=
  o'.length = x.o.length ∧
  if 0 < x.a.length ∧ x.o.length ≤ x.a.length + x.s.toNat / 64 then r = NOFIT ∧ o' = x.o
  else r.toNat ≤ x.o.length ∧ r.toNat ≤ x.n1 ∧
    natOfWords (o'.take r.toNat) = Nat.shiftLeft (natOfWords x.a) x.s.toNat ∧
    o'.drop x.n1 = x.o.drop x.n1 ∧
    (Canonical x.a → Canonical (o'.take r.toNat))

/-- The contract of `nat_shl`: `a` lent read-only, `out` owned and disjoint from `a`; no stack beyond the
return cell. -/
def natShlC [XHost] : Contract ShlArgs where
  pre x _ := (x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* x.o)
  args x t := t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
    t.regs.rdx.toBitVec = x.s ∧ t.regs.rcx.toBitVec = x.po ∧
    t.regs.r8.toBitVec = BitVec.ofNat 64 x.o.length ∧
    x.a.length < 2 ^ 53 ∧ x.o.length < 2 ^ 53 ∧ x.s.toNat < 2 ^ 32
  post x _ s := ∃∗ o' : List (BitVec 64), ⌜ShlResult x s.regs.rax.toBitVec o'⌝ ∗
    ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* o'))
  acc x _ := X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.WrOK x.po (8 * x.o.length)

theorem natShlC_eq [XHost] : natShlC =
    {
      pre := fun x _ =>
        (x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* x.o),
      args := fun x t =>
        t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
          t.regs.rdx.toBitVec = x.s ∧ t.regs.rcx.toBitVec = x.po ∧
          t.regs.r8.toBitVec = BitVec.ofNat 64 x.o.length ∧
          x.a.length < 2 ^ 53 ∧ x.o.length < 2 ^ 53 ∧ x.s.toNat < 2 ^ 32,
      post := fun x _ s =>
        ∃∗ o' : List (BitVec 64), ⌜ShlResult x s.regs.rax.toBitVec o'⌝ ∗
          ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* o')),
      acc := fun x _ =>
        X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.WrOK x.po (8 * x.o.length) } := rfl

/-! ## `nat_shr`: `a / 2^s` (rdi a.ptr, rsi a.len, rdx s, rcx out.ptr, r8 out.cap) -/

/-- The ghost values of a call of `nat_shr` (the same registers as `nat_shl`). -/
abbrev ShrArgs := ShlArgs

/-- What the caller reads after `nat_shr`: NOFIT exactly when the buffer has fewer than `la` words; else
`out[0, r)` reads as `Nat.shiftRight A s` and is canonical (for every `a`), and only `out[0, la)` is written. -/
def ShrResult (x : ShrArgs) (r : BitVec 64) (o' : List (BitVec 64)) : Prop :=
  o'.length = x.o.length ∧
  if x.o.length < x.a.length then r = NOFIT ∧ o' = x.o
  else r.toNat ≤ x.a.length ∧
    natOfWords (o'.take r.toNat) = Nat.shiftRight (natOfWords x.a) x.s.toNat ∧
    o'.drop x.a.length = x.o.drop x.a.length ∧
    Canonical (o'.take r.toNat)

/-- The contract of `nat_shr`: `a` lent read-only, `out` owned and disjoint from `a`; any shift count. -/
def natShrC [XHost] : Contract ShrArgs where
  pre x _ := (x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* x.o)
  args x t := t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
    t.regs.rdx.toBitVec = x.s ∧ t.regs.rcx.toBitVec = x.po ∧
    t.regs.r8.toBitVec = BitVec.ofNat 64 x.o.length ∧
    x.a.length < 2 ^ 53 ∧ x.o.length < 2 ^ 53
  post x _ s := ∃∗ o' : List (BitVec 64), ⌜ShrResult x s.regs.rax.toBitVec o'⌝ ∗
    ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* o'))
  acc x _ := X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.WrOK x.po (8 * x.o.length)

theorem natShrC_eq [XHost] : natShrC =
    {
      pre := fun x _ =>
        (x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* x.o),
      args := fun x t =>
        t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
          t.regs.rdx.toBitVec = x.s ∧ t.regs.rcx.toBitVec = x.po ∧
          t.regs.r8.toBitVec = BitVec.ofNat 64 x.o.length ∧
          x.a.length < 2 ^ 53 ∧ x.o.length < 2 ^ 53,
      post := fun x _ s =>
        ∃∗ o' : List (BitVec 64), ⌜ShrResult x s.regs.rax.toBitVec o'⌝ ∗
          ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* o')),
      acc := fun x _ =>
        X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.WrOK x.po (8 * x.o.length) } := rfl

/-! ## `nat_mul`: `a * b` (rdi a.ptr, rsi a.len, rdx b.ptr, rcx b.len, r8 out.ptr, r9 out.cap) -/

/-- The ghost values of a call of `nat_mul` (the pilot's `Args`). -/
structure MulArgs where
  pa : BitVec 64
  pb : BitVec 64
  po : BitVec 64
  a : List (BitVec 64)
  b : List (BitVec 64)
  o : List (BitVec 64)

/-- What the caller reads after `nat_mul`: NOFIT exactly when the buffer has fewer than `la + lb` words; else
`out[0, r)` reads as `A * B`, canonical for canonical inputs, and only `out[0, la + lb)` is written. -/
def MulResult (x : MulArgs) (r : BitVec 64) (o' : List (BitVec 64)) : Prop :=
  o'.length = x.o.length ∧
  if x.o.length < x.a.length + x.b.length then r = NOFIT ∧ o' = x.o
  else r.toNat ≤ x.a.length + x.b.length ∧
    natOfWords (o'.take r.toNat) = natOfWords x.a * natOfWords x.b ∧
    o'.drop (x.a.length + x.b.length) = x.o.drop (x.a.length + x.b.length) ∧
    (Canonical x.a → Canonical x.b → Canonical (o'.take r.toNat))

/-- The contract of `nat_mul`: `a`, `b` lent read-only (they may overlap), `out` owned and disjoint from both;
one stack word (`Meets 8`: the `pushq`). -/
def natMulC [XHost] : Contract MulArgs where
  pre x _ := (x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.po ↦₆₄* x.o)
  args x t := t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
    t.regs.rdx.toBitVec = x.pb ∧ t.regs.rcx.toBitVec = BitVec.ofNat 64 x.b.length ∧
    t.regs.r8.toBitVec = x.po ∧ t.regs.r9.toBitVec = BitVec.ofNat 64 x.o.length ∧
    x.a.length < 2 ^ 53 ∧ x.b.length < 2 ^ 53 ∧ x.o.length < 2 ^ 53
  post x _ s := ∃∗ o' : List (BitVec 64), ⌜MulResult x s.regs.rax.toBitVec o'⌝ ∗
    ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.po ↦₆₄* o'))
  acc x _ := X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.RdOK x.pb (8 * x.b.length) ∧
    X86WP.WrOK x.po (8 * x.o.length)

theorem natMulC_eq [XHost] : natMulC =
    {
      pre := fun x _ =>
        (x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.po ↦₆₄* x.o),
      args := fun x t =>
        t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
          t.regs.rdx.toBitVec = x.pb ∧ t.regs.rcx.toBitVec = BitVec.ofNat 64 x.b.length ∧
          t.regs.r8.toBitVec = x.po ∧ t.regs.r9.toBitVec = BitVec.ofNat 64 x.o.length ∧
          x.a.length < 2 ^ 53 ∧ x.b.length < 2 ^ 53 ∧ x.o.length < 2 ^ 53,
      post := fun x _ s =>
        ∃∗ o' : List (BitVec 64), ⌜MulResult x s.regs.rax.toBitVec o'⌝ ∗
          ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.po ↦₆₄* o')),
      acc := fun x _ =>
        X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.RdOK x.pb (8 * x.b.length) ∧
          X86WP.WrOK x.po (8 * x.o.length) } := rfl

/-! ## `nat_divmod`: `a / b` and `a % b` (rdi a.ptr, rsi a.len, rdx b.ptr, rcx b.len, r8 q.ptr, r9 r.ptr) -/

/-- The ghost values of a call of `nat_divmod`: the inputs and the two out buffers (sized by the caller). -/
structure DivArgs where
  pa : BitVec 64
  pb : BitVec 64
  pq : BitVec 64
  pr : BitVec 64
  a : List (BitVec 64)
  b : List (BitVec 64)
  q : List (BitVec 64)
  r : List (BitVec 64)

/-- What the caller reads after `nat_divmod`: `q[0, lq)` reads as `A / B` and `r[0, lr)` as `A % B`, both
canonical; only `q[0, la)` and `r[0, lb + 1)` are written. -/
def DivResult (x : DivArgs) (lq lr : BitVec 64) (q' r' : List (BitVec 64)) : Prop :=
  q'.length = x.q.length ∧ r'.length = x.r.length ∧
  lq.toNat ≤ x.a.length ∧ lr.toNat ≤ x.b.length ∧
  natOfWords (q'.take lq.toNat) = natOfWords x.a / natOfWords x.b ∧
  natOfWords (r'.take lr.toNat) = natOfWords x.a % natOfWords x.b ∧
  Canonical (q'.take lq.toNat) ∧ Canonical (r'.take lr.toNat) ∧
  q'.drop x.a.length = x.q.drop x.a.length ∧ r'.drop (x.b.length + 1) = x.r.drop (x.b.length + 1)

/-- The contract of `nat_divmod`: `a`, `b` lent read-only (they may overlap), canonical, `b ≠ 0` (`lb ≥ 1`);
the quotient buffer has at least `la` words, the remainder buffer at least `lb + 1`; both owned and disjoint
from each other and from the inputs. No stack beyond the return cell. -/
def natDivC [XHost] : Contract DivArgs where
  pre x _ := (x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.pq ↦₆₄* x.q) ∗ (x.pr ↦₆₄* x.r)
  args x t := t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
    t.regs.rdx.toBitVec = x.pb ∧ t.regs.rcx.toBitVec = BitVec.ofNat 64 x.b.length ∧
    t.regs.r8.toBitVec = x.pq ∧ t.regs.r9.toBitVec = x.pr ∧
    x.a.length < 2 ^ 53 ∧ x.b.length < 2 ^ 53 ∧ 1 ≤ x.b.length ∧
    x.a.length ≤ x.q.length ∧ x.b.length + 1 ≤ x.r.length ∧ x.q.length < 2 ^ 53 ∧ x.r.length < 2 ^ 53 ∧
    Canonical x.a ∧ Canonical x.b
  post x _ s := ∃∗ q' : List (BitVec 64), ∃∗ r' : List (BitVec 64),
    ⌜DivResult x s.regs.rax.toBitVec s.regs.rdx.toBitVec q' r'⌝ ∗
    ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.pq ↦₆₄* q') ∗ (x.pr ↦₆₄* r'))
  acc x _ := X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.RdOK x.pb (8 * x.b.length) ∧
    X86WP.WrOK x.pq (8 * x.q.length) ∧ X86WP.WrOK x.pr (8 * x.r.length)

theorem natDivC_eq [XHost] : natDivC =
    {
      pre := fun x _ =>
        (x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.pq ↦₆₄* x.q) ∗ (x.pr ↦₆₄* x.r),
      args := fun x t =>
        t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
          t.regs.rdx.toBitVec = x.pb ∧ t.regs.rcx.toBitVec = BitVec.ofNat 64 x.b.length ∧
          t.regs.r8.toBitVec = x.pq ∧ t.regs.r9.toBitVec = x.pr ∧
          x.a.length < 2 ^ 53 ∧ x.b.length < 2 ^ 53 ∧ 1 ≤ x.b.length ∧
          x.a.length ≤ x.q.length ∧ x.b.length + 1 ≤ x.r.length ∧ x.q.length < 2 ^ 53 ∧ x.r.length < 2 ^ 53 ∧
          Canonical x.a ∧ Canonical x.b,
      post := fun x _ s =>
        ∃∗ q' : List (BitVec 64), ∃∗ r' : List (BitVec 64),
          ⌜DivResult x s.regs.rax.toBitVec s.regs.rdx.toBitVec q' r'⌝ ∗
          ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.pq ↦₆₄* q') ∗ (x.pr ↦₆₄* r')),
      acc := fun x _ =>
        X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.RdOK x.pb (8 * x.b.length) ∧
          X86WP.WrOK x.pq (8 * x.q.length) ∧ X86WP.WrOK x.pr (8 * x.r.length) } := rfl

end ConLecheX86.Prove.Nat
