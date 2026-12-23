import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.Prove.Pins.OpSpec
import ConLecheX86.Prove.PinsC16.OpSpec
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open_if_ns ConLecheX86.Model.Pins
open ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins
open_if_ns ConLecheX86.F2.Prove.Pins

/-- The ghost values of a call of `pn_op`. -/
structure OpArgs where
  b : ConLecheX86.F2.Prove.PinsC16.BlobArgs
  rp : BitVec 64
  rws : List (BitVec 64)
  j : Nat

/-- `pn_op`'s facts. -/
def OpRes (x : OpArgs) (st' : Store) (rws' : List (BitVec 64)) (rax : BitVec 64) : Prop :=
  ∃ n ls0 o oh, LinesAt x.b.L n ls0 ∧ ConLecheX86.Prove.PinsC16.ReadsOp ls0 o ∧ o.op = opNameAt.getD x.j "" ∧
    opHMkF2 x.b.anonH x.b.lzH o x.b.st = some (oh, st') ∧
    OpBlockOK rws' (ConLecheX86.Prove.PinsC16.opBlock (fieldAt.getD x.j 0)) oh.pin oh.proofs oh.typePins ∧ rws'.length = 256 ∧
    (∀ q, (q < ConLecheX86.Prove.PinsC16.opBlock (fieldAt.getD x.j 0) ∨ ConLecheX86.Prove.PinsC16.opBlock (fieldAt.getD x.j 0) + 16 ≤ q) →
      rws'.getD q 0 = x.rws.getD q 0) ∧
    rax = x.b.p + BitVec.ofNat 64 n

variable [XHost]

def pnOpC : Contract OpArgs where
  pre x t := (x.b.p ↦ᵣ x.b.L) ∗ (x.rp ↦₆₄* x.rws) ∗
    WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.b.w ∗ ConLecheX86.Prove.PinsC16.EnvCells t.regs.r14.toBitVec x.b.e ∗ ConLecheX86.Prove.PinsC16.PinTabs
  args x t := t.regs.rdi.toBitVec = x.b.p ∧ t.regs.rsi.toBitVec = x.b.p + BitVec.ofNat 64 x.b.m ∧
    t.regs.rdx.toBitVec = x.rp ∧ t.regs.rcx.toBitVec.toNat = x.j ∧ x.j < 11 ∧ EndInv x.b.L x.b.m ∧
    ConLecheX86.F2.Prove.Pins.StoreOK x.b.st x.b.w x.b.anonH x.b.lzH ∧ ConLecheX86.F2.Prove.PinsC16.StoreEnvOK x.b.st x.b.w x.b.e ∧ ConLecheX86.Prove.PinsC16.EnvOK x.b.e ∧ x.rws.length = 256 ∧
    x.rp.toNat + 8 * 256 ≤ 2 ^ 64
  post x t s := ∃∗ st' : Store, ∃∗ w' : WholeImg2, ∃∗ e' : ConLecheX86.Prove.PinsC16.Env, ∃∗ rws' : List (BitVec 64),
    ⌜OpRes x st' rws' s.regs.rax.toBitVec ∧ ConLecheX86.F2.Prove.Pins.StoreOK st' w' x.b.anonH x.b.lzH ∧ ConLecheX86.F2.Prove.PinsC16.StoreEnvOK st' w' e' ∧
      WGrow2 x.b.w w' ∧ WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧ ConLecheX86.Prove.PinsC16.EnvOK e' ∧ ConLecheX86.Prove.PinsC16.EnvKeepB x.b.e e' ∧ Store.Ext x.b.st st' ∧ F2.Compose.Bridge.FreshFrom x.b.st st' w'.img ∧ ConLecheX86.F2.Prove.Pins.WGeo x.b.w w' ∧
      (ConLecheX86.Model.Store.PadsOK2 x.b.st x.b.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' w'.img.us)⌝ ∗
    ((x.b.p ↦ᵣ x.b.L) ∗ (x.rp ↦₆₄* rws') ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗
      ConLecheX86.Prove.PinsC16.EnvCells t.regs.r14.toBitVec e' ∗ ConLecheX86.Prove.PinsC16.PinTabs)
  res x _ s := ∃ n, n ≤ x.b.m ∧ s.regs.rax.toBitVec = x.b.p + BitVec.ofNat 64 n
  ends _ t a s := F1.GiveUpAt t a s
  acc x t := RdOK x.b.p (x.b.m + 16) ∧ WrOK x.rp (8 * 256) ∧
    WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.b.w ∧ ConLecheX86.Prove.PinsC16.EnvAcc t.regs.r14.toBitVec x.b.e ∧ ConLecheX86.Prove.PinsC16.PinTabsAcc

end ConLecheX86.F2.Prove.PinsC16
