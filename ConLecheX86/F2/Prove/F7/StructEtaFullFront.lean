-- Holds text of con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE), changed.
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.F2.Prove.F7.StructEtaFullCut
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.Prove.Env.View
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aEtaCode
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.GivenReads
open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.StructEtaFull
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.StructEtaFull

/-! ## The stack frame -/

theorem sub_toNat {r : BitVec 64} {k : Nat} (h : k ≤ r.toNat) (hk : k < 2 ^ 64) :
    (r - BitVec.ofNat 64 k).toNat = r.toNat - k := by
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hk]
  lia

theorem split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h, sub_toNat (k := 8) (by lia) (by decide)]

/-- The 104 bytes of the frame below `r` (four pushes, nine slots), as thirteen 8-byte regions, and the rest. -/
theorem frame13 {lo r : BitVec 64} (h : lo.toNat + 104 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗
      memRegion (r - 40#64) 8 ∗ memRegion (r - 48#64) 8 ∗ memRegion (r - 56#64) 8 ∗ memRegion (r - 64#64) 8 ∗
      memRegion (r - 72#64) 8 ∗ memRegion (r - 80#64) 8 ∗ memRegion (r - 88#64) 8 ∗ memRegion (r - 96#64) 8 ∗
      memRegion (r - 104#64) 8 ∗ memRegion lo ((r - 104#64).toNat - lo.toNat) := by
  have e : ∀ k, k ≤ 104 → (r - BitVec.ofNat 64 k).toNat = r.toNat - k := fun k hk =>
    sub_toNat (by lia) (by lia)
  rw [split8 (r := r) (by lia)]
  rw [split8 (r := r - 8#64) (by rw [e 8 (by decide)]; lia), show r - 8#64 - 8#64 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [split8 (r := r - 16#64) (by rw [e 16 (by decide)]; lia), show r - 16#64 - 8#64 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [split8 (r := r - 24#64) (by rw [e 24 (by decide)]; lia), show r - 24#64 - 8#64 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [split8 (r := r - 32#64) (by rw [e 32 (by decide)]; lia), show r - 32#64 - 8#64 = r - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [split8 (r := r - 40#64) (by rw [e 40 (by decide)]; lia), show r - 40#64 - 8#64 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [split8 (r := r - 48#64) (by rw [e 48 (by decide)]; lia), show r - 48#64 - 8#64 = r - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [split8 (r := r - 56#64) (by rw [e 56 (by decide)]; lia), show r - 56#64 - 8#64 = r - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [split8 (r := r - 64#64) (by rw [e 64 (by decide)]; lia), show r - 64#64 - 8#64 = r - 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [split8 (r := r - 72#64) (by rw [e 72 (by decide)]; lia), show r - 72#64 - 8#64 = r - 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [split8 (r := r - 80#64) (by rw [e 80 (by decide)]; lia), show r - 80#64 - 8#64 = r - 88#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [split8 (r := r - 88#64) (by rw [e 88 (by decide)]; lia), show r - 88#64 - 8#64 = r - 96#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [split8 (r := r - 96#64) (by rw [e 96 (by decide)]; lia), show r - 96#64 - 8#64 = r - 104#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- The frame at the false exit (`t` the entry): the return cell, the four saved registers, the nine slots as
regions (any bytes). -/
def FrameZ (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 56#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 64#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 72#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 80#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 88#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 96#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 104#64) 8

/-- The same frame relative to the body's `rsp` `b` (the entry's is `b + 104`). -/
def FrameZB (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 104#64) ↦₆₄ ra.toBitVec) ∗ ((b + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((b + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((b + 72#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    memRegion (b + 64#64) 8 ∗ memRegion (b + 56#64) 8 ∗ memRegion (b + 48#64) 8 ∗ memRegion (b + 40#64) 8 ∗
    memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗ memRegion (b + 16#64) 8 ∗ memRegion (b + 8#64) 8 ∗
    memRegion b 8

theorem frameZ_rel {ra : Int64} {t : MachineData} {b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 104#64) :
    FrameZ ra t = FrameZB ra t b := by
  have e1 : b + 104#64 - 8#64 = b + 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 104#64 - 16#64 = b + 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 104#64 - 24#64 = b + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 104#64 - 32#64 = b + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 104#64 - 40#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 104#64 - 48#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : b + 104#64 - 56#64 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : b + 104#64 - 64#64 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : b + 104#64 - 72#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e10 : b + 104#64 - 80#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e11 : b + 104#64 - 88#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e12 : b + 104#64 - 96#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e13 : b + 104#64 - 104#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [FrameZ, FrameZB, hb, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]

/-! ## The cut table -/

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The machine part of `OkPre` (what depends on the state). -/
def OkMach (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (t : MachineData) (g : OkG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (s : MachineData) :
    Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64 ∧ s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 104#64 ∧
  s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec.toNat = x.a.a ∧ s.regs.r12.toBitVec.toNat = g.us

/-- The ghost part of `OkPre` besides the model's equation. -/
def OkGh (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (t : MachineData) (g : OkG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : Prop :=
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  g.sl.b.toNat = x.a.b ∧ g.sl.d.toNat = x.a.d ∧ g.sl.na.toNat = g.aargs.length ∧ g.sl.T.toNat = g.T ∧
  g.sl.np.toNat = g.tbl.numParams ∧ g.sl.nf.toNat = g.tbl.numFields ∧ g.sl.us'.toNat = g.us' ∧
  g.aargs.length < 2 ^ 33 ∧ g.tbl.numParams < 2 ^ 32 ∧ g.tbl.numFields < 2 ^ 32 ∧
  g.targs.length = g.tbl.numParams ∧
  Red.appArgsAccS g.σc.store x.a.a [] = some g.aargs ∧ Red.numArgsS g.σc.store x.a.a 0 = some g.aargs.length ∧
  Red.appArgsAccS g.σc.store g.sl.wtb.toNat [] = some g.targs ∧
  Red.numArgsS g.σc.store g.sl.wtb.toNat 0 = some g.targs.length ∧
  LiveE g.σc.store x.a.a ∧ LiveE g.σc.store x.a.b ∧ LiveE g.σc.store g.sl.wtb.toNat ∧
  g.us < 2 ^ 32 ∧ g.us' < 2 ^ 32 ∧ (g.σc.store.decodeLs g.us).isSome ∧ (g.σc.store.decodeLs g.us').isSome ∧
  (g.σc.store.decodeN g.T).isSome ∧
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe g.xc g.σc ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x g.xc ∧ x.σ.store.Ext g.σc.store ∧
  g.φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store g.σc.store x.x.img g.xc.img ∧ KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x

theorem okPre_mk {n : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD} {t : MachineData} {g : OkG (ConLecheX86.F2.Prove.F7.KView.withEnv W)}
    {s : MachineData} (hm : OkMach W x t g s) (hg : OkGh W n x t g)
    (he : M3c.structEtaFullHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ =
      back x.e (K x.fe n x.e) x.fe x.a.d x.a.b g.T g.us g.us' g.tbl g.aargs g.targs g.σc) :
    OkPre W K n x t g s := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hm
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22,
    g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, g35, g36, g37⟩ := hg
  exact ⟨m1, m2, m3, m4, m5, m6, m7, m8, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16,
    g17, g18, g19, he, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, g35, g36, g37⟩

/-- The two lists of level parameters the loop compares: the lists `lt` (the IND CREC's, in ENV at word `pT`) and
`lc` (the constructor CREC's, in ENV or in the overlay records at word `pC`). -/
structure LpsG where
  lc : List Handle
  lt : List Handle
  bC : BitVec 64
  wsC : List (BitVec 64)
  limC : Nat
  pC : Nat
  pT : Nat

/-- What holds at the loop head besides the memory (`rcx` = the items still to compare). -/
def LpsPre (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (t : MachineData) (g : OkG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (l : LpsG)
    (s : MachineData) : Prop :=
  OkMach W x t g s ∧ OkGh W n x t g ∧
  s.regs.rsi.toBitVec = g.xc.env.eb + BitVec.ofNat 64 (8 * l.pT) ∧ s.regs.r13.toBitVec = l.bC + BitVec.ofNat 64 (8 * l.pC) ∧
  ((l.bC = g.xc.env.eb ∧ l.wsC = g.xc.env.ews ∧ l.limC = g.xc.env.et) ∨
    (l.bC = g.xc.env.rb ∧ l.wsC = g.xc.env.rws ∧ l.limC = g.xc.env.rt)) ∧
  ListAt g.xc.env.ews g.xc.env.et l.pT l.lt ∧ ListAt l.wsC l.limC l.pC l.lc ∧ l.lc.length = l.lt.length ∧
  s.regs.rcx.toBitVec.toNat ≤ l.lt.length ∧
  (∀ j, s.regs.rcx.toBitVec.toNat ≤ j → j < l.lt.length → l.lt.getD j 0 = l.lc.getD j 0) ∧
  (l.lc = l.lt → M3c.structEtaFullHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ =
      back x.e (K x.fe n x.e) x.fe x.a.d x.a.b g.T g.us g.us' g.tbl g.aargs g.targs g.σc) ∧
  (l.lc ≠ l.lt → M3c.structEtaFullHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ = .ok (false, g.σc))

/-- What holds at the false exit besides the memory: the answer is `false` at `σc`. -/
def FlsPre (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (t : MachineData) (σc : RState)
    (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧
  x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧
  M3c.structEtaFullHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ = .ok (false, σc) ∧
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe xc σc ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x xc ∧ x.σ.store.Ext σc.store ∧ φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img

inductive Cut (V : KView) where
  | entry
  | lps (g : OkG V) (l : LpsG)
  | fls (σc : RState) (xc : KImg V) (φc : Nat)
  | ok (g : OkG V)

def cuts (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut (ConLecheX86.F2.Prove.F7.KView.withEnv W)) where
  lab
    | .entry => "struct_eta_full"
    | .lps .. => "struct_eta_full__lps"
    | .fls .. => "struct_eta_full__false"
    | .ok _ => "struct_eta_full__lps_ok"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).args x s ∧
        (structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).acc x s
    | .lps g l => LpsPre W K n x t g l
    | .fls σc xc φc => FlsPre W K n x t σc xc φc
    | .ok g => OkPre W K n x t g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗
          KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .lps g _ => fun _ => SepProp.Satisfies (OkMem W x R ra t g)
    | .fls _ xc φc => fun _ => SepProp.Satisfies (FrameZ ra t ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 104#64).toNat - x.lo.toNat)) ∗ R))
    | .ok g => fun _ => SepProp.Satisfies (OkMem W x R ra t g)
  meas
    | .entry => fun _ => 2 ^ 64
    | .lps .. => fun s => s.regs.rcx.toBitVec.toNat + 1
    | .fls .. => fun _ => 0
    | .ok _ => fun _ => 0

/-! ## The back half's cut: its region is `BackRuns` -/

theorem r_ok (n : Nat) (hB : BackRuns W K n) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : OkG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) :
    (cuts W K n x R ra t).Region ((structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t) (.ok g) := by
  intro s hpre m hmem
  exact Runs.mono (hB x R ra t g { s with dmem := m } hpre hmem) (fun _ h => Or.inl h)

/-! ## The false exit -/

/-- **A return of `struct_eta_full`** from the body's `rsp` `b` (the entry's `b + 104`): the frame's thirteen
cells back into the stack area, the return cell into a region. -/
theorem ret_out {n : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD} {R : SepProp} {ra : Int64} {t st : MachineData}
    {b : BitVec 64} (v : Bool) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat)
    (hb : t.regs.rsp.toBitVec = b + 104#64) (h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = b + 112#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : M3c.structEtaFullHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ = .ok (v, σ') ∧
      resB v σ' st.noMem ∧ KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x' σ' ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x' ∧
      x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    {P : SepProp} (hm : st.dmem ⊨ P)
    (hP : P ⊢ memRegion (b + 104#64) 8 ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗
      (memRegion (b + 96#64) 8 ∗ memRegion (b + 88#64) 8 ∗ memRegion (b + 80#64) 8 ∗ memRegion (b + 72#64) 8 ∗
        memRegion (b + 64#64) 8 ∗ memRegion (b + 56#64) 8 ∗ memRegion (b + 48#64) 8 ∗ memRegion (b + 40#64) 8 ∗
        memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗ memRegion (b + 16#64) 8 ∗ memRegion (b + 8#64) 8 ∗
        memRegion b 8 ∗ memRegion x.lo (b.toNat - x.lo.toNat))) ∗ R)) :
    (structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret (ConLecheX86.F2.Prove.F7.KView.withEnv W) v σ' x' φ' (by rw [hrsp, hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf hsaved hkept hres ?_
  have e1 : b + 104#64 - 8#64 = b + 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 104#64 - 16#64 = b + 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 104#64 - 24#64 = b + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 104#64 - 32#64 = b + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 104#64 - 40#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 104#64 - 48#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : b + 104#64 - 56#64 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : b + 104#64 - 64#64 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : b + 104#64 - 72#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e10 : b + 104#64 - 80#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e11 : b + 104#64 - 88#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e12 : b + 104#64 - 96#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e13 : b + 104#64 - 104#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [frame13 h104, hb, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]
  exact Satisfies.mono hP hm

set_option maxHeartbeats 4000000 in
theorem r_fls {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.StructEtaFull.code k) (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD)
    (R : SepProp) (ra : Int64) (t : MachineData) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) :
    (cuts W K n x R ra t).Region ((structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t) (.fls σc xc φc) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hS, hB, hlim, harea, hlo, hmod, hrep, hgeo, hext, hφ, hext_pk⟩ := hpre
  have hcs : cStackSlack = 331776 := rfl
  have hb : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 104#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hfrR, hfrW⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard h104
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hfrR hfrW
  rw [frameZ_rel hb]
  simp only [FrameZB]
  xrun hk
  xend
  refine ret_out W K false σc xc φc hb h104 rfl hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hmod, rfl, hrep, hgeo, hext, hφ, hext_pk⟩ hm ?_
  rw [← hsp]
  xent

/-! ## The level-parameter loop -/

/-- The byte offset of the `rc`-th u32 of a counted list at word `p` of a word array at `base`. -/
theorem lst_off {r base rc : BitVec 64} {p : Nat} (hr : r.toNat = base.toNat + 8 * p)
    (hb : base.toNat + 8 * p + 4 * rc.toNat < 2 ^ 64) :
    (r + rc * 4#64 - base).toNat = 8 * p + 4 * rc.toNat := by
  have := base.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  lia

theorem getD_eq_getElem' {hs : List Nat} {i : Nat} (h : i < hs.length) : hs.getD i 0 = hs[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- **An item of a counted u32 list, read at an even index** (the low half of a word). -/
theorem lst_item_ev {ws : List (BitVec 64)} {lim p : Nat} {hs : List Nat} {r base rc : BitVec 64}
    (hL : ListAt ws lim p hs) (hr : r.toNat = base.toNat + 8 * p) (hgeo : base.toNat + 8 * ws.length ≤ 2 ^ 64)
    (hlim : lim ≤ ws.length) (h1 : 1 ≤ rc.toNat) (h2 : rc.toNat ≤ hs.length) (hev : rc.toNat % 2 = 0) :
    (BitVec.setWidth 32 (ws.getD ((r + rc * 4#64 - base).toNat / 8) 0#64)).toNat = hs.getD (rc.toNat - 1) 0 := by
  obtain ⟨hb, -, hit⟩ := hL
  unfold listWords at hb
  rw [lst_off hr (by lia), show (8 * p + 4 * rc.toNat) / 8 = p + rc.toNat / 2 by lia,
    getD_eq_getElem' (by lia), ← hit (rc.toNat - 1) (by lia)]
  simp only [u32At, Store.fld, BitVec.toNat_setWidth, show rc.toNat - 1 + 1 = rc.toNat by lia, hev, Nat.mul_zero,
    Nat.pow_zero, Nat.div_one]
  rfl

/-- **An item of a counted u32 list, read at an odd index** (the high half of a word). -/
theorem lst_item_od {ws : List (BitVec 64)} {lim p : Nat} {hs : List Nat} {r base rc : BitVec 64}
    (hL : ListAt ws lim p hs) (hr : r.toNat = base.toNat + 8 * p) (hgeo : base.toNat + 8 * ws.length ≤ 2 ^ 64)
    (hlim : lim ≤ ws.length) (h1 : 1 ≤ rc.toNat) (h2 : rc.toNat ≤ hs.length) (hod : rc.toNat % 2 = 1) :
    (BitVec.setWidth 32 (ws.getD ((r + rc * 4#64 - base).toNat / 8) 0#64 >>>
      (8 * ((r + rc * 4#64 - base).toNat % 8)))).toNat = hs.getD (rc.toNat - 1) 0 := by
  obtain ⟨hb, -, hit⟩ := hL
  unfold listWords at hb
  rw [lst_off hr (by lia), show (8 * p + 4 * rc.toNat) / 8 = p + rc.toNat / 2 by lia,
    show 8 * ((8 * p + 4 * rc.toNat) % 8) = 32 by lia,
    getD_eq_getElem' (by lia), ← hit (rc.toNat - 1) (by lia)]
  simp only [u32At, Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    show rc.toNat - 1 + 1 = rc.toNat by lia, hod, Nat.mul_one, Nat.shiftRight_eq_div_pow]
  rfl

/-- The load of such an item, at an even index. -/
theorem lst_rd_ev {P F : SepProp} {base r rc : BitVec 64} {ws : List (BitVec 64)} {p : Nat} (h : P ⊢ (base ↦₆₄* ws) ∗ F)
    (ho : (r + rc * 4#64 - base).toNat = 8 * p + 4 * rc.toNat) (hev : rc.toNat % 2 = 0) (hb : p + rc.toNat / 2 < ws.length) :
    X86WP.MemRd (Satisfies P) (r + rc * 4#64) .W32 (BitVec.setWidth 32 (ws.getD ((r + rc * 4#64 - base).toNat / 8) 0#64)) :=
  X86WP.Heap.MemRd.of_words64_in_low h rfl (by rw [ho]; lia) (by rw [ho]; lia)

/-- The load of such an item, at an odd index. -/
theorem lst_rd_od {P F : SepProp} {base r rc : BitVec 64} {ws : List (BitVec 64)} {p : Nat} (h : P ⊢ (base ↦₆₄* ws) ∗ F)
    (ho : (r + rc * 4#64 - base).toNat = 8 * p + 4 * rc.toNat) (hod : rc.toNat % 2 = 1) (hb : p + rc.toNat / 2 < ws.length) :
    X86WP.MemRd (Satisfies P) (r + rc * 4#64) .W32 (BitVec.setWidth 32 (ws.getD ((r + rc * 4#64 - base).toNat / 8) 0#64 >>>
      (8 * ((r + rc * 4#64 - base).toNat % 8)))) :=
  X86WP.Heap.MemRd.of_words64_in_at h rfl (by rw [ho]; show (8 * p + 4 * rc.toNat) % 8 + 4 ≤ 8; lia) (by rw [ho]; lia)

theorem list_eq_of_getD {lc lt : List Nat} (hlen : lc.length = lt.length)
    (h : ∀ j, j < lt.length → lt.getD j 0 = lc.getD j 0) : lc = lt := by
  apply List.ext_getElem hlen
  intro j h1 h2
  have := h j h2
  rw [getD_eq_getElem' h2, getD_eq_getElem' h1] at this
  exact this.symm

set_option hygiene false in
/-- The loop body's three exits, with the item lemma `itm` of the parity at hand and the next cut's lists `lg`:
`rcx = 0` (on to the back half), the items differ (the false exit), the items agree (the loop head, `rcx - 1`). -/
local macro "lps_exits " itm:ident lg:term : tactic => `(tactic| (
  xrun hk
  ·
    rename_i hz
    have hz0 : s.regs.rcx.toBitVec.toNat = 0 := by rw [hz]; rfl
    have heq : lc = lt := list_eq_of_getD hlen (fun j hj' => hall j (by omega) hj')
    xcut (.ok g)
    · exact okPre_mk W K hmach0 hgh0 (hgate heq)
    · simp only [OkMem, KCells]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B g.xc.env = EnvCells x.S g.xc.env from rfl]
      simp only [EnvCells]
      xsep hm
    · omega
  ·
    rename_i hz hne
    have hz1 : 1 ≤ s.regs.rcx.toBitVec.toNat := by
      have h0 : s.regs.rcx.toBitVec ≠ 0#64 := by simpa using hz
      have h0' : s.regs.rcx.toBitVec.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      omega
    have hne' : lt.getD (s.regs.rcx.toBitVec.toNat - 1) 0 ≠ lc.getD (s.regs.rcx.toBitVec.toNat - 1) 0 := by
      intro h
      apply ne_of_beq_false hne
      apply BitVec.eq_of_toNat_eq
      rw [$itm hLT hrsiN hebg.2 hetl hz1 hi (by omega), $itm hLC hr13N hCg.1 hCg.2 hz1 (by omega) (by omega), h]
    have hd : lc ≠ lt := fun h => hne' (by rw [h])
    xcut (.fls g.σc g.xc g.φc)
    · exact ⟨hsp, hdf, hkept, h14, h15, hS14, hB15, hlim, harea, hlo, hfail hd, hrep, hgeo, hext, hφ, hext_pk⟩
    · simp only [FrameZ, FrameF, KCells] at hm ⊢
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B g.xc.env = EnvCells x.S g.xc.env from rfl]
      simp only [EnvCells]
      xsep hm
    · omega
  ·
    rename_i hz heqi
    have hz1 : 1 ≤ s.regs.rcx.toBitVec.toNat := by
      have h0 : s.regs.rcx.toBitVec ≠ 0#64 := by simpa using hz
      have h0' : s.regs.rcx.toBitVec.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      omega
    have heqI : lt.getD (s.regs.rcx.toBitVec.toNat - 1) 0 = lc.getD (s.regs.rcx.toBitVec.toNat - 1) 0 := by
      have h := congrArg BitVec.toNat heqi
      rwa [$itm hLT hrsiN hebg.2 hetl hz1 hi (by omega), $itm hLC hr13N hCg.1 hCg.2 hz1 (by omega) (by omega)] at h
    have hrc' : (s.regs.rcx.toBitVec - 1#64).toNat = s.regs.rcx.toBitVec.toNat - 1 :=
      sub_toNat (k := 1) hz1 (by decide)
    xcut (.lps g $lg)
    · refine ⟨hmach0, hgh0, hrsi, hr13, hC0, hLT, hLC, hlen, ?_, ?_, hgate, hfail⟩
      · show (s.regs.rcx.toBitVec - 1#64).toNat ≤ lt.length
        rw [hrc']; omega
      · intro j' hj1 hj2
        change (s.regs.rcx.toBitVec - 1#64).toNat ≤ j' at hj1
        rw [hrc'] at hj1
        rcases Nat.lt_or_ge j' s.regs.rcx.toBitVec.toNat with h | h
        · rw [show j' = s.regs.rcx.toBitVec.toNat - 1 by omega]; exact heqI
        · exact hall j' h hj2
    · simp only [OkMem, KCells]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B g.xc.env = EnvCells x.S g.xc.env from rfl]
      simp only [EnvCells]
      xsep hm
    · show (s.regs.rcx.toBitVec - 1#64).toNat + 1 < s.regs.rcx.toBitVec.toNat + 1
      rw [hrc']; omega))

set_option maxHeartbeats 4000000 in
theorem r_lps {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.StructEtaFull.code k) (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD)
    (R : SepProp) (ra : Int64) (t : MachineData) (g : OkG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (l : LpsG) :
    (cuts W K n x R ra t).Region ((structEtaFullC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t) (.lps g l) := by
  rcases l with ⟨lc, lt, bC, wsC, limC, pC, pT⟩
  xenter hk
  obtain ⟨hmach, hgh, hrsi, hr13, hC, hLT, hLC, hlen, hi, hall, hgate, hfail⟩ := hpre
  dsimp only at hrsi hr13 hC hLT hLC hlen hi hall hgate hfail
  have hgh0 := hgh
  have hmach0 := hmach
  obtain ⟨hS14, hB15, hal, hlim, harea, hlo, hφn, hφt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, hrep, hgeo, hext, hφ, hext_pk, hacc0⟩ := hgh
  obtain ⟨hsp, hbp, hdf, hkept, h14, h15, hbx, h12⟩ := hmach
  have hER := hrep.2.2.1.1
  obtain ⟨hwE0, hwE1, hwE2, hwE3⟩ : EnvAcc g.xc.env := (hacc0.of_geom hgeo).2.2.1
  have hebg := hER.eb_geom
  have hrbg := hER.rb_geom
  have hetl := hER.et_le
  have hrtl := hER.rt_le
  have hrsiN : s.regs.rsi.toBitVec.toNat = g.xc.env.eb.toNat + 8 * pT := by
    rw [hrsi]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := hLT.1; unfold listWords at this; lia
  have hLTb : pT + (lt.length + 2) / 2 ≤ g.xc.env.et := hLT.1
  have hLCb : pC + (lc.length + 2) / 2 ≤ limC := hLC.1
  simp only [OkMem, KCells]
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B g.xc.env = EnvCells x.S g.xc.env from rfl]
  simp only [EnvCells]
  have hCg : bC.toNat + 8 * wsC.length ≤ 2 ^ 64 ∧ limC ≤ wsC.length := by
    rcases hC with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨hebg.2, hetl⟩
    · exact ⟨Nat.le_of_lt hrbg.2, hrtl⟩
  have hr13N : s.regs.r13.toBitVec.toNat = bC.toNat + 8 * pC := by
    rw [hr13]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hoT := lst_off (rc := s.regs.rcx.toBitVec) hrsiN (by lia)
  have hoC := lst_off (rc := s.regs.rcx.toBitVec) hr13N (by lia)
  have hbT : pT + s.regs.rcx.toBitVec.toNat / 2 < g.xc.env.ews.length := by lia
  have hbC : pC + s.regs.rcx.toBitVec.toNat / 2 < wsC.length := by have := hCg.2; lia
  have hwC : WrOK bC (8 * wsC.length) := by
    rcases hC with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hwE0
    · exact hwE3
  have haT : RdOK (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := RdOK.within (RdOK.of_wr hwE0) (by rw [hoT]; lia)
  have haC : RdOK (s.regs.r13.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := RdOK.within (RdOK.of_wr hwC) (by rw [hoC]; lia)
  have hC0 := hC
  obtain ⟨j, hj | hj⟩ : ∃ j, s.regs.rcx.toBitVec.toNat = 2 * j ∨ s.regs.rcx.toBitVec.toNat = 2 * j + 1 :=
    ⟨s.regs.rcx.toBitVec.toNat / 2, by lia⟩
  · rcases hC with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ConLecheX86.F2.Store.Given.wpS_rd (lst_rd_ev (base := g.xc.env.eb) (ws := g.xc.env.ews) (by xent) hoT (by lia) hbT) (fun _ => ?_)
      refine ConLecheX86.F2.Store.Given.wpS_rd (lst_rd_ev (base := g.xc.env.eb) (ws := g.xc.env.ews) (by xent) hoC (by lia) hbC) (fun _ => ?_)
      lps_exits lst_item_ev ⟨lc, lt, g.xc.env.eb, g.xc.env.ews, g.xc.env.et, pC, pT⟩
    · refine ConLecheX86.F2.Store.Given.wpS_rd (lst_rd_ev (base := g.xc.env.eb) (ws := g.xc.env.ews) (by xent) hoT (by lia) hbT) (fun _ => ?_)
      refine ConLecheX86.F2.Store.Given.wpS_rd (lst_rd_ev (base := g.xc.env.rb) (ws := g.xc.env.rws) (by xent) hoC (by lia) hbC) (fun _ => ?_)
      lps_exits lst_item_ev ⟨lc, lt, g.xc.env.rb, g.xc.env.rws, g.xc.env.rt, pC, pT⟩
  · rcases hC with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ConLecheX86.F2.Store.Given.wpS_rd (lst_rd_od (base := g.xc.env.eb) (ws := g.xc.env.ews) (by xent) hoT (by lia) hbT) (fun _ => ?_)
      refine ConLecheX86.F2.Store.Given.wpS_rd (lst_rd_od (base := g.xc.env.eb) (ws := g.xc.env.ews) (by xent) hoC (by lia) hbC) (fun _ => ?_)
      lps_exits lst_item_od ⟨lc, lt, g.xc.env.eb, g.xc.env.ews, g.xc.env.et, pC, pT⟩
    · refine ConLecheX86.F2.Store.Given.wpS_rd (lst_rd_od (base := g.xc.env.eb) (ws := g.xc.env.ews) (by xent) hoT (by lia) hbT) (fun _ => ?_)
      refine ConLecheX86.F2.Store.Given.wpS_rd (lst_rd_od (base := g.xc.env.rb) (ws := g.xc.env.rws) (by xent) hoC (by lia) hbC) (fun _ => ?_)
      lps_exits lst_item_od ⟨lc, lt, g.xc.env.rb, g.xc.env.rws, g.xc.env.rt, pC, pT⟩

/-! ## The entry -/

/-! ### Facts of the store, the arena and the CREC -/

/-- A constant node's name is a NAME node. -/
theorem const_name {st : Store} (hwf : st.WF) {h c us : Nat} (hv : st.viewE? h = some (.const c us)) :
    ∃ v, st.node? c = some (.n v) := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hs
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨N, Us, hN, -, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  rw [Store.decodeN.eq_def] at hN
  split at hN
  · rename_i hvn; exact ⟨_, ConLecheX86.Link.node?_of_viewN hvn⟩
  · rename_i hvn; exact ⟨_, ConLecheX86.Link.node?_of_viewN hvn⟩
  · rename_i hvn; exact ⟨_, ConLecheX86.Link.node?_of_viewN hvn⟩
  · cases hN

/-- A constant node's two children decode (its name, its level list). -/
theorem const_dec {st : Store} (hwf : st.WF) {h c us : Nat} (hv : st.viewE? h = some (.const c us)) :
    (st.decodeN c).isSome ∧ (st.decodeLs us).isSome := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hs
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨N, Us, hN, hU, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  exact ⟨by rw [hN]; rfl, by rw [hU]; rfl⟩

theorem viewLs_of_decLs {st : Store} {h : Handle} (hd : (st.decodeLs h).isSome) : ∃ l, st.viewLs? h = some l := by
  unfold Store.decodeLs at hd
  cases hv : st.viewLs? h with
  | none => rw [hv] at hd; simp at hd
  | some l => exact ⟨l, rfl⟩

theorem ls_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {l : List Handle}
    (hv : st.viewLs? h = some l) :
    u64At img.us (h + 2) = BitVec.ofNat 64 l.length ∧ h < 2 ^ 32 ∧ l.length < 2 ^ 33 ∧ h + 4 ≤ img.us.length := by
  have hn := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  obtain ⟨-, hF⟩ := hok.arena.node h ent hent
  have h1 := hok.wf2.span h ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  rw [hev] at hF h1
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at h1
  obtain ⟨h1a, h1b⟩ := h1
  simp only [Handle] at h1a h1b h3 h4 h5 ⊢
  exact ⟨hF.1, by lia, by lia, by lia⟩

/-- A spine whose count is defined has its arguments. -/
theorem appArgs_of_num {st : Store} :
    ∀ {h : Handle} {acc : List Handle} {n m : Nat}, Red.numArgsS st h n = some m →
      ∃ r, Red.appArgsAccS st h acc = some r := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro acc n m hm
    rw [Red.numArgsS] at hm
    rw [Red.appArgsAccS]
    cases hv : st.viewE? h with
    | none => rw [hv] at hm; cases hm
    | some v =>
      rw [hv] at hm
      cases v with
      | app f a =>
        simp only at hm ⊢
        split at hm
        · rename_i hf; rw [if_pos hf]; exact ih f hf hm
        · cases hm
      | _ => exact ⟨_, rfl⟩

/-- The kind byte 5 is a constructor's. -/
theorem kind5 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : fld (ws.getD o 0) 0 8 = 5) : ∃ cvF2 np nf T, c = .ctorInfo cvF2 np nf T := by
  obtain ⟨-, -, -, -, hK⟩ := hc
  cases c with
  | ctorInfo cvF2 np nf T => exact ⟨cvF2, np, nf, T, rfl⟩
  | axiomInfo _ => simp only [KindAt] at hK; lia
  | defnInfo _ _ _ => simp only [KindAt] at hK; lia
  | thmInfo _ => simp only [KindAt] at hK; lia
  | indInfo _ _ => simp only [KindAt] at hK; lia
  | recInfo _ _ _ _ _ => simp only [KindAt] at hK; lia

theorem kind_ne5 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : fld (ws.getD o 0) 0 8 ≠ 5) : ∀ cvF2 np nf T, c ≠ .ctorInfo cvF2 np nf T := by
  rintro cvF2 np nf T rfl
  exact hk hc.2.2.2.2.1

theorem kind4 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : fld (ws.getD o 0) 0 8 = 4) : ∃ cvF2 capsF2, c = .indInfo cvF2 capsF2 := by
  obtain ⟨-, -, -, -, hK⟩ := hc
  cases c with
  | indInfo cvF2 capsF2 => exact ⟨cvF2, capsF2, rfl⟩
  | axiomInfo _ => simp only [KindAt] at hK; lia
  | defnInfo _ _ _ => simp only [KindAt] at hK; lia
  | thmInfo _ => simp only [KindAt] at hK; lia
  | ctorInfo _ _ _ _ => simp only [KindAt] at hK; lia
  | recInfo _ _ _ _ _ => simp only [KindAt] at hK; lia

/-- The kind byte 5 read by the text: a constructor's record, with its fields. -/
theorem ctor_of {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hb : BitVec.setWidth 8 (ws.getD o 0#64) = 5#8) :
    ∃ cvF2 np nf T, c = .ctorInfo cvF2 np nf T ∧ fld (ws.getD (o + 3) 0) 0 32 = np ∧
      fld (ws.getD (o + 3) 0) 32 32 = nf ∧ fld (ws.getD (o + 2) 0) 32 32 = T := by
  have hk : fld (ws.getD o 0) 0 8 = 5 := by
    have := congrArg BitVec.toNat hb
    rw [ConLecheX86.Prove.F5.Spine.tag_byte] at this
    exact this
  obtain ⟨cvF2, np, nf, T, rfl⟩ := kind5 hc hk
  obtain ⟨-, -, -, -, -, hT, hnp, hnf⟩ := hc
  exact ⟨cvF2, np, nf, T, rfl, hnp, hnf, hT⟩

theorem lo_val {w : BitVec 64} {v : Nat} (h : fld w 0 32 = v) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = v := by
  simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one] at h
  simp only [BitVec.toNat_setWidth]; lia

theorem hi_valF {w : BitVec 64} {k v : Nat} (hk : k = 32) (h : fld w 32 32 = v) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> k))).toNat = v := by
  subst hk
  simp only [ConLecheX86.Prove.Store.fld] at h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; lia

theorem fld32_ltF (w : BitVec 64) (lo : Nat) : fld w lo 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)

theorem sum_val {w : BitVec 64} {k np nf : Nat} (hk : k = 32) (hnp : fld w 0 32 = np) (hnf : fld w 32 32 = nf) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> k)) + BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat =
      nf + np := by
  have h1 := fld32_ltF w 0
  have h2 := fld32_ltF w 32
  rw [BitVec.toNat_add, hi_valF hk hnf, lo_val hnp]
  lia

theorem ne_of_beqF {w : Nat} {a b : BitVec w} (h : (a == b) = false) : a.toNat ≠ b.toNat := by
  intro h'
  have := BitVec.eq_of_toNat_eq h'
  subst this
  simp at h

theorem and_pow16 (v : Nat) : v &&& 2 ^ 16 = v / 2 ^ 16 % 2 * 2 ^ 16 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ 16) with h | h
  · rw [h, Nat.zero_mul, Nat.zero_testBit]
    by_cases hi : 16 = i
    · subst hi; simp [Nat.testBit_eq_decide_div_mod_eq, h]
    · simp [hi]
  · rw [h, Nat.one_mul, Nat.testBit_two_pow]
    by_cases hi : 16 = i
    · subst hi; simp [Nat.testBit_eq_decide_div_mod_eq, h]
    · simp [hi]

theorem bit16_toNat (w : BitVec 64) :
    (BitVec.setWidth 32 w &&& 65536#32).toNat = w.toNat / 2 ^ 16 % 2 * 2 ^ 16 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (65536#32).toNat = 2 ^ 16 from rfl, and_pow16]
  lia

theorem eta_toNat {w : BitVec 64} {b : Bool} (hb : BitIs w 16 b) :
    (BitVec.setWidth 32 w &&& 65536#32).toNat = b.toNat * 2 ^ 16 := by
  have h : w.toNat / 2 ^ 16 % 2 = b.toNat := by
    have := hb; simp only [BitIs, ConLecheX86.Prove.Store.fld, Nat.pow_one] at this; exact this
  rw [bit16_toNat, h]

theorem eta_false {w : BitVec 64} {b : Bool} (hb : BitIs w 16 b)
    (hz : BitVec.setWidth 32 w &&& 65536#32 = 0#32) : b = false := by
  have := eta_toNat hb
  rw [hz] at this
  cases b <;> simp_all

theorem eta_true {w : BitVec 64} {b : Bool} (hb : BitIs w 16 b)
    (hz : (BitVec.setWidth 32 w &&& 65536#32 == 0#32) = false) : b = true := by
  have h1 := ne_of_beqF hz
  rw [eta_toNat hb] at h1
  cases b <;> simp_all

theorem tag_valS {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have ht := (har.node h ent hn).1.tag
  rw [he] at ht
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  have ht' : (BitVec.setWidth 8 (us.getD h 0#32)).toNat = tagOf (.e e) := by
    rw [F2.Prove.F5.Spine.tag_byte]; exact ht
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, ht', BitVec.toNat_ofNat]

theorem crec_gen2 {st : Store} {V : EnvV} {img : StoreImg2} {S : BitVec 64} {e : EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (hc : CRecAt e c rax rdx) (hR : EnvRep st V img e) :
    ∃ (base : BitVec 64) (ws : List (BitVec 64)) (lim o : Nat) (Oth : SepProp),
      rax.toNat = base.toNat + 8 * o ∧ rdx = base ∧ CRecOK ws lim o c ∧ lim ≤ ws.length ∧
      base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ 0 < base.toNat ∧
      ((base = e.eb ∧ ws = e.ews ∧ lim = e.et) ∨ (base = e.rb ∧ ws = e.rws ∧ lim = e.rt)) ∧
      EnvCells S e = (base ↦₆₄* ws) ∗ Oth := by
  obtain ⟨o, ⟨hax, hdx, hcr⟩ | ⟨hax, hdx, hcr⟩⟩ := hc
  · have hg := hR.eb_geom
    have hl := hR.et_le
    have h6 := hcr.1
    refine ⟨e.eb, e.ews, e.et, o, ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), ?_, hdx, hcr, hl, hg.2, hg.1,
      Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
    · rw [hax, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    · simp only [EnvCells]; ac_rfl
  · have hg := hR.rb_geom
    have hl := hR.rt_le
    have h6 := hcr.1
    refine ⟨e.rb, e.rws, e.rt, o, ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws), ?_, hdx, hcr, hl, Nat.le_of_lt hg.2, hg.1,
      Or.inr ⟨rfl, rfl, rfl⟩, ?_⟩
    · rw [hax, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    · simp only [EnvCells]; ac_rfl

/-- A callee's give-up: the caller's frame is dropped into `anyHeap`, `R` stays (EtaCert's `any_drop`). -/
theorem any_dropF {F R X : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ F) (h : F ⊢ R ∗ X) : m ⊨ anyHeap ∗ R := by
  have h1 := Satisfies.mono (sepConj_mono_right h) hm
  rw [sepConj_comm R X, ← sepConj_assoc] at h1
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h1

syntax "xcallF " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallF $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

end ConLecheX86.F2.Prove.F7.StructEtaFull

/-! Axiom guards: every theorem of this file on the three standard axioms. -/
