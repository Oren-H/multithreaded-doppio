import ConLecheX86.Prove.F9.UcSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store X86WP.Heap X86WP.Mech X86WP.Loop ConLecheX86.Prove.Walk
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F9.Uc (stepU UcSpec ucKind UcP)

namespace ConLecheX86.F2.Prove.F9.Uc

structure UArgs where
  S : BitVec 64
  B : BitVec 64
  st : Store
  us : List (BitVec 32)
  /-- the mode (`r13`): `0` for the string-literal walk, `sorryH` for the mention walk -/
  md : Nat
  A : BitVec 64
  aws : List (BitVec 64)
  gen : BitVec 32
  lo : BitVec 64
  lim : BitVec 64
  h : Handle

def UcCells (x : UArgs) (aws : List (BitVec 64)) (rsp : BitVec 64) : SepProp :=
  (X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 532#64) ↦₃₂ x.gen) ∗
    (x.A ↦₆₄* aws) ∗ memRegion x.lo (rsp.toNat - x.lo.toNat)

variable [XHost]

def ucGoC (ans : Handle → Option Bool) : Contract UArgs where
  pre x t := UcCells x x.aws t.regs.rsp.toBitVec
  args x t :=
    t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧
    t.regs.rbx.toBitVec = x.A + 5242880#64 ∧ t.regs.r13.toBitVec.toNat = x.md ∧
    t.regs.rdi.toBitVec.toNat = x.h ∧
    x.md < 2 ^ 32 ∧
    x.st.WF2 ∧ ArenaOK2 x.st x.us ∧ (∃ e, x.st.node? x.h = some (.e e)) ∧ UcSpec x.st x.md ans ∧
    x.aws.length = aWords ∧ MemoOK (UcP ans) ucKind x.gen x.aws ∧ StampsLe x.gen x.aws ∧
    x.lo.toNat + 16 ≤ x.lim.toNat ∧ x.A.toNat + 8 * aWords ≤ 2 ^ 64
  post x t _ := ∃∗ aws' : List (BitVec 64),
    ⌜aws'.length = aWords ∧ MemoOK (UcP ans) ucKind x.gen aws' ∧ StampsLe x.gen aws' ∧
      ∀ k, k < 16 → k ≠ ucKind → LiveFrom k x.gen x.aws x.gen aws'⌝ ∗ UcCells x aws' t.regs.rsp.toBitVec
  res x _ s := ∃ b, ans x.h = some b ∧ s.regs.rax.toBitVec = if b then 1#64 else 0#64
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted"
  acc x t := X86WP.RdOK x.B (4 * x.us.length) ∧ X86WP.RdOK (x.S + 56#64) 8 ∧ X86WP.RdOK (x.S + 532#64) 4 ∧
    X86WP.WrOK x.A (8 * aWords) ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- The contract for handles below `n` (the induction on the term: every call is on a child, a smaller handle). -/
def ucGoBelow (ans : Handle → Option Bool) (n : Nat) : Contract UArgs :=
  { ucGoC ans with args := fun x t => (ucGoC ans).args x t ∧ x.h < n }

end ConLecheX86.F2.Prove.F9.Uc
