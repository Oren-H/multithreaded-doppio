import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F7.LitIface
import ConLecheX86.F2.Prove.F9.CrBCode
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.Prove.View.RBitsDef
import ConLecheX86.M4a.Names
import ConLecheX86.M4a.ResWalk
import ConLecheX86.Prove.F9.LpSpec
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store X86WP.Heap X86WP.Mech X86WP.Loop ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7.LitOk (slotsOf slotH NamesAt LitBasis)
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.Cr.B
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.Prove.F9.Lp (andA)

/-! ## The answers -/

/-! ## The memo of kind 5 -/

abbrev crKind : Nat := 5

/-- **What a live slot of kind 5 holds**: its key's answer is `true`. -/
def CrP (ans : Handle → Option Bool) (key : BitVec 64) (_res : BitVec 32) : Prop := ans key.toNat = some true

/-! ## The ghost record and the cells -/

def CrCells (x : CArgs) (aws : List (BitVec 64)) (f : Nat) (rsp : BitVec 64) : SepProp :=
  StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ FuelCell x.S f ∗ LitCell x.S x.lr ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 532#64) ↦₃₂ x.gen) ∗ (x.A ↦₆₄* aws) ∗
    memRegion x.lo (rsp.toNat - x.lo.toNat)

def AOK (ans : Handle → Option Bool) (x : CArgs) (aws : List (BitVec 64)) : Prop :=
  aws.length = aWords ∧ MemoOK (CrP ans) crKind x.gen aws ∧ StampsLe x.gen aws ∧
    ∀ k, k < 16 → k ≠ crKind → LiveFrom k x.gen x.aws x.gen aws

variable [XHost]

/-! ## The contracts -/

def crGoC (ans : Handle → Option Bool) : Contract CArgs where
  pre x t := CrCells x x.aws x.f t.regs.rsp.toBitVec
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧
    t.regs.rbx.toBitVec = x.A + 5242880#64 ∧ t.regs.r12.toBitVec = baseW x.e ∧
    t.regs.rdi.toBitVec.toNat = x.h ∧ StoreImgOK2 x.st x.img ∧ ConLecheX86.F2.Prove.Env.EnvRep x.st x.V x.img x.e ∧
    (∃ v, x.st.node? x.h = some (.e v)) ∧ HNames x.st x.V x.lr x.hs ∧
    CrSpec x.st x.V (litN x.st x.V x.hs) (litS x.st x.V x.hs) ans ∧
    x.aws.length = aWords ∧ MemoOK (CrP ans) crKind x.gen x.aws ∧ StampsLe x.gen x.aws ∧
    x.lo.toNat + 64 ≤ x.lim.toNat ∧ x.A.toNat + 8 * aWords ≤ 2 ^ 64 ∧ x.f < 2 ^ 64
  post x t _ := ∃∗ aws' : List (BitVec 64), ∃∗ f' : Nat,
    ⌜AOK ans x aws' ∧ f' ≤ x.f⌝ ∗ CrCells x aws' f' t.regs.rsp.toBitVec
  res x _ s := ∃ b, ans x.h = some b ∧ s.regs.rax.toBitVec = if b then 1#64 else 0#64
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc2 x.B x.S x.img ∧ EnvAcc x.e ∧ RdOK (x.S + 8192#64) (4 * x.hs.length) ∧
    RdOK (x.S + 56#64) 8 ∧ WrOK (x.S + 532#64) 4 ∧ WrOK x.A (8 * aWords) ∧ StackArea x.lo t.regs.rsp.toBitVec

def crTopC : Contract CArgs where
  pre x t := TopCells x x.gen x.aws x.f t.regs.rsp.toBitVec
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rdi.toBitVec.toNat = x.h ∧
    StoreImgOK2 x.st x.img ∧ ConLecheX86.F2.Prove.Env.EnvRep x.st x.V x.img x.e ∧ (∃ v, x.st.node? x.h = some (.e v)) ∧
    HNames x.st x.V x.lr x.hs ∧ HWk x.hs x.V.wk ∧ x.aws.length = aWords ∧ StampsLe x.gen x.aws ∧
    x.lo.toNat + 64 ≤ x.lim.toNat ∧ x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat ∧
    x.A.toNat + 8 * aWords ≤ 2 ^ 64 ∧ x.f < 2 ^ 64 ∧ ConLecheX86.Prove.View.RBase x.st x.V
  post x t _ := ∃∗ gen' : BitVec 32, ∃∗ aws' : List (BitVec 64), ∃∗ f' : Nat,
    ⌜aws'.length = aWords ∧ StampsLe gen' aws' ∧ f' ≤ x.f⌝ ∗ TopCells x gen' aws' f' t.regs.rsp.toBitVec
  res x _ s := ∃ b, constsResolveH x.st x.V (natLitH x.st x.V x.V.wk) (litFlagsH x.st x.V x.V.wk) x.h = some b ∧
    s.regs.rax.toBitVec = if b then 1#64 else 0#64
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc2 x.B x.S x.img ∧ EnvAcc x.e ∧ RdOK (x.S + 8192#64) (4 * x.hs.length) ∧
    RdOK (x.S + 56#64) 8 ∧ WrOK (x.S + 532#64) 4 ∧ RdOK (x.S + 928#64) 8 ∧ WrOK x.A (8 * aWords) ∧
    StackArea x.lo t.regs.rsp.toBitVec

/-! ## The X forms: the same contracts, the give-up named (`cl_exhausted`) -/

def crGoX (ans : Handle → Option Bool) : Contract CArgs :=
  { crGoC ans with ends := fun _ t a s => ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted" }

/-- The X form for handles below `n`. -/
def crGoBelowX (ans : Handle → Option Bool) (n : Nat) : Contract CArgs :=
  { crGoX ans with args := fun x t => (crGoX ans).args x t ∧ x.h < n }

def NotBase (x : CArgs) : Prop := (x.V.ovl.isEmpty && x.st.resBit x.h) = false

def crGoSetX (ans : Handle → Option Bool) : Contract CArgs :=
  { crGoX ans with args := fun x t => (crGoX ans).args x t ∧ NotBase x }

def crGoSetBelowX (ans : Handle → Option Bool) (n : Nat) : Contract CArgs :=
  { crGoX ans with args := fun x t => (crGoSetX ans).args x t ∧ x.h < n }

def crTopX : Contract CArgs :=
  { crTopC with ends := fun _ t a s => ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted" }

end ConLecheX86.F2.Prove.F9.Cr.B
