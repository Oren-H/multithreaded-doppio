import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.Prove.Pins.ReadSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Pins

/-- `rdOp` reads exactly the lines `ls0` and gives `o`, whatever follows, with every fuel that covers them. -/
def ReadsOp (ls0 : Lines) (o : POp) : Prop :=
  ∀ fuel, ls0.length ≤ fuel → ∀ ls', rdOp fuel (ls0 ++ ls') = some (o, ls')

/-- The ghost values of a call of `pn_op`. -/
structure OpArgs where
  b : BlobArgs
  rp : BitVec 64
  rws : List (BitVec 64)
  j : Nat

/-- The first word of op block `f` in a record. -/
def opBlock (f : Nat) : Nat := 16 + 16 * f

/-- `pn_op`'s facts. -/
def OpRes (x : OpArgs) (st' : Store) (rws' : List (BitVec 64)) (rax : BitVec 64) : Prop :=
  ∃ n ls0 o oh, LinesAt x.b.L n ls0 ∧ ReadsOp ls0 o ∧ o.op = opNameAt.getD x.j "" ∧
    opH x.b.anonH x.b.lzH o x.b.st = some (oh, st') ∧
    OpBlockOK rws' (opBlock (fieldAt.getD x.j 0)) oh.pin oh.proofs oh.typePins ∧ rws'.length = 256 ∧
    (∀ q, (q < opBlock (fieldAt.getD x.j 0) ∨ opBlock (fieldAt.getD x.j 0) + 16 ≤ q) →
      rws'.getD q 0 = x.rws.getD q 0) ∧
    rax = x.b.p + BitVec.ofNat 64 n

variable [XHost]

def pnOpC : Contract OpArgs where
  pre x t := (x.b.p ↦ᵣ x.b.L) ∗ (x.rp ↦₆₄* x.rws) ∗
    WholeCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.b.w ∗ EnvCells t.regs.r14.toBitVec x.b.e ∗ PinTabs
  args x t := t.regs.rdi.toBitVec = x.b.p ∧ t.regs.rsi.toBitVec = x.b.p + BitVec.ofNat 64 x.b.m ∧
    t.regs.rdx.toBitVec = x.rp ∧ t.regs.rcx.toBitVec.toNat = x.j ∧ x.j < 11 ∧ EndInv x.b.L x.b.m ∧
    StoreOK x.b.st x.b.w x.b.anonH x.b.lzH ∧ StoreEnvOK x.b.st x.b.w x.b.e ∧ EnvOK x.b.e ∧ x.rws.length = 256 ∧
    x.rp.toNat + 8 * 256 ≤ 2 ^ 64
  post x t s := ∃∗ st' : Store, ∃∗ w' : WholeImg, ∃∗ e' : Env, ∃∗ rws' : List (BitVec 64),
    ⌜OpRes x st' rws' s.regs.rax.toBitVec ∧ StoreOK st' w' x.b.anonH x.b.lzH ∧ StoreEnvOK st' w' e' ∧
      WGrow x.b.w w' ∧ WholeAcc t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧ EnvOK e' ∧ EnvKeepB x.b.e e' ∧ Store.Ext x.b.st st' ∧ ConLecheX86.Compose.Bridge.FreshFrom x.b.st st' w'.img ∧ WGeo x.b.w w'⌝ ∗
    ((x.b.p ↦ᵣ x.b.L) ∗ (x.rp ↦₆₄* rws') ∗ WholeCells t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗
      EnvCells t.regs.r14.toBitVec e' ∗ PinTabs)
  res x _ s := ∃ n, n ≤ x.b.m ∧ s.regs.rax.toBitVec = x.b.p + BitVec.ofNat 64 n
  ends _ t a s := F1.GiveUpAt t a s
  acc x t := RdOK x.b.p (x.b.m + 16) ∧ WrOK x.rp (8 * 256) ∧
    WholeAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.b.w ∧ EnvAcc t.regs.r14.toBitVec x.b.e ∧ PinTabsAcc

end ConLecheX86.Prove.Pins
