import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.G7aEtaCode
import ConLecheX86.F2.Prove.F7.StructEtaFullM
import ConLecheX86.F2.Prove.F7.EnvKView
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.StructEtaFull
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.StructEtaFull

/-- The nine slots of the fixed frame, from `rbp` up: `0 b, 8 d, 16 n_a, 24 c, 32 T, 40 k_t = nP, 48 nF, 56 wtb,
64 us'`. -/
structure Slots where
  b : BitVec 64
  d : BitVec 64
  na : BitVec 64
  c : BitVec 64
  T : BitVec 64
  np : BitVec 64
  nf : BitVec 64
  wtb : BitVec 64
  us' : BitVec 64

/-- The fixed frame below the entry's `rsp` (`t` the entry): the return cell, the four saved registers, the nine
slots (slot `0` at `t.rsp - 104` = `rbp`). -/
def FrameF (ra : Int64) (t : MachineData) (sl : Slots) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ sl.us') ∗ ((t.regs.rsp.toBitVec - 48#64) ↦₆₄ sl.wtb) ∗
    ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ sl.nf) ∗ ((t.regs.rsp.toBitVec - 64#64) ↦₆₄ sl.np) ∗
    ((t.regs.rsp.toBitVec - 72#64) ↦₆₄ sl.T) ∗ ((t.regs.rsp.toBitVec - 80#64) ↦₆₄ sl.c) ∗
    ((t.regs.rsp.toBitVec - 88#64) ↦₆₄ sl.na) ∗ ((t.regs.rsp.toBitVec - 96#64) ↦₆₄ sl.d) ∗
    ((t.regs.rsp.toBitVec - 104#64) ↦₆₄ sl.b)

/-- The ghost values at the cut. -/
structure OkG (V : KView) where
  σc : RState
  xc : KImg V
  φc : Nat
  sl : Slots
  us : Nat
  us' : Nat
  T : Nat
  tbl : ProjTableH
  aargs : List Handle
  targs : List Handle

variable (W : KView) (K : EnvV → Nat → Bool → KnotH) [XHost]

/-- What holds at the cut besides the memory (`x` the call's ghost record, `t` the entry state). -/
def OkPre (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (t : MachineData) (g : OkG (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64 ∧ s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 104#64 ∧
  s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec.toNat = x.a.a ∧ s.regs.r12.toBitVec.toNat = g.us ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  g.sl.b.toNat = x.a.b ∧ g.sl.d.toNat = x.a.d ∧ g.sl.na.toNat = g.aargs.length ∧ g.sl.T.toNat = g.T ∧
  g.sl.np.toNat = g.tbl.numParams ∧ g.sl.nf.toNat = g.tbl.numFields ∧ g.sl.us'.toNat = g.us' ∧
  g.aargs.length < 2 ^ 33 ∧ g.tbl.numParams < 2 ^ 32 ∧ g.tbl.numFields < 2 ^ 32 ∧
  g.targs.length = g.tbl.numParams ∧
  M3c.structEtaFullHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ =
    back x.e (K x.fe n x.e) x.fe x.a.d x.a.b g.T g.us g.us' g.tbl g.aargs g.targs g.σc ∧
  Red.appArgsAccS g.σc.store x.a.a [] = some g.aargs ∧ Red.numArgsS g.σc.store x.a.a 0 = some g.aargs.length ∧
  Red.appArgsAccS g.σc.store g.sl.wtb.toNat [] = some g.targs ∧
  Red.numArgsS g.σc.store g.sl.wtb.toNat 0 = some g.targs.length ∧
  LiveE g.σc.store x.a.a ∧ LiveE g.σc.store x.a.b ∧ LiveE g.σc.store g.sl.wtb.toNat ∧
  g.us < 2 ^ 32 ∧ g.us' < 2 ^ 32 ∧ (g.σc.store.decodeLs g.us).isSome ∧ (g.σc.store.decodeLs g.us').isSome ∧
  (g.σc.store.decodeN g.T).isSome ∧
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe g.xc g.σc ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x g.xc ∧ x.σ.store.Ext g.σc.store ∧
  g.φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store g.σc.store x.x.img g.xc.img ∧ KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x

/-- The memory at the cut. -/
def OkMem (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : OkG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : SepProp :=
  FrameF ra t g.sl ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B g.xc ∗ KnotWords x.S x.lim g.φc x.e ∗
    memRegion x.lo ((t.regs.rsp.toBitVec - 104#64).toNat - x.lo.toNat)) ∗ R)

/-- **The back half's statement**: from the cut, every run ends in the contract's outcome. -/
def BackRuns (n : Nat) : Prop :=
  ∀ (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (g : OkG (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (s : MachineData), OkPre W K n x t g s → SepProp.Satisfies (OkMem W x R ra t g) s.dmem →
    Runs (Kraken.Labels.label! "struct_eta_full__lps_ok") s ((structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t)

end ConLecheX86.F2.Prove.F7.StructEtaFull
