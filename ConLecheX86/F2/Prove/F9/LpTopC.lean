import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.M4a.Walks

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F9.Lp (PsOK names lpKind)

namespace ConLecheX86.F2.Prove.F9.Lp

open_if_ns ConLecheX86.Prove.F9.Lp

structure NArgs where
  st : Store
  us : List (BitVec 32)
  pv : List (BitVec 32)
  lim : BitVec 64
  gen : BitVec 32
  A : BitVec 64
  aws : List (BitVec 64)
  lo : BitVec 64

def NCells (x : NArgs) (S B L : BitVec 64) (gen : BitVec 32) (aws : List (BitVec 64)) (rsp : BitVec 64) :
    SepProp :=
  (X86WP.Heap.pointsToWords32 B x.us) ∗ ConLecheX86.Prove.F9.pointsToWords32RO L x.pv ∗ ((S + 56#64) ↦₆₄ x.lim) ∗
    ((S + 532#64) ↦₃₂ gen) ∗ ((S + 928#64) ↦₆₄ x.A) ∗ (x.A ↦₆₄* aws) ∗ memRegion x.lo (rsp.toNat - x.lo.toNat)

variable [XHost]

def allLPN : Contract NArgs where
  pre x t := NCells x t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec x.gen x.aws t.regs.rsp.toBitVec
  args x t :=
    x.st.WF2 ∧ ArenaOK2 x.st x.us ∧ (x.st.viewE? t.regs.rsi.toBitVec.toNat).isSome ∧ PsOK x.pv ∧
    x.aws.length = aWords ∧ StampsLe x.gen x.aws ∧ x.lo.toNat + 32 ≤ x.lim.toNat ∧
    x.A.toNat + 8 * aWords ≤ 2 ^ 64 ∧ x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := ∃∗ gen' : BitVec 32, ∃∗ aws' : List (BitVec 64),
    ⌜aws'.length = aWords ∧ StampsLe gen' aws' ∧ ∀ k, k < 16 → k ≠ lpKind → LiveFrom k x.gen x.aws gen' aws'⌝ ∗
    NCells x t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec gen' aws' t.regs.rsp.toBitVec
  res x t s := ∃ b, allLPDefinedH x.st (names x.pv) t.regs.rsi.toBitVec.toNat = some b ∧
    s.regs.rax.toBitVec.toNat = b.toNat
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted"
  acc x t := RdOK t.regs.r15.toBitVec (4 * x.us.length) ∧ RdOK t.regs.rdi.toBitVec (4 * x.pv.length) ∧
    RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧ WrOK (t.regs.r14.toBitVec + 532#64) 4 ∧
    RdOK (t.regs.r14.toBitVec + 928#64) 8 ∧ WrOK x.A (8 * aWords) ∧ StackArea x.lo t.regs.rsp.toBitVec

end ConLecheX86.F2.Prove.F9.Lp
