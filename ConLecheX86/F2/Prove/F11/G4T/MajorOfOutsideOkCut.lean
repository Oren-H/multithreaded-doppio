import ConLecheX86.F2.Prove.F11.G4T.MajorOfOutsideCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.Out
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.IbTargetMajorOf ConLecheX86.Prove.F11.G4T.IbTargetMajorOf.Out

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf

inductive KCut (T : TierI)
  | outok (g : Sp) (c : NCG) (k : KSt T) (rt2 : BitVec 64) (nIdx : Nat)

variable [XHost] (T : TierI)

/-- The outside arm's value (`outsideM_ok`'s). -/
def outV (a : IArgs T Args) (g : Sp) (c : NCG) (nIdx : Nat) : TargetMajor :=
  { ind := g.I, lvls := g.us, ds := g.args.take c.n, nPc := c.n, nIdx := nIdx, ctors := c.cs, member := none,
    nfs := [], pfvs := a.a.pfvs }

def OkRegs (a : IArgs T Args) (g : Sp) (c : NCG) (k : KSt T) (rt2 : BitVec 64) (nIdx : Nat) (s : MachineData) :
    Prop :=
  s.regs.rbx.toBitVec = a.a.pA ∧ s.regs.rbp.toBitVec = a.rt ∧ s.regs.r12.toBitVec = a.rt + 64#64 ∧
    IbRoomOK a.rb rt2 a.rl ∧ c.rt1.toNat ≤ rt2.toNat ∧ nIdx < 2 ^ 32 ∧
    model T a.a a.fe a.σ = .ok (outV T a g c nIdx, k.σ) ∧ (∃ D, nIdx ≤ D ∧ 3 * D < 2 ^ 32)

def OkMem (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : Sp) (c : NCG) (k : KSt T)
    (rt2 : BitVec 64) (nIdx : Nat) (b : BitVec 64) : SepProp :=
  FrameF ra t b ∗ ((b + 56#64) ↦₆₄ c.cA) ∗ ((b + 48#64) ↦₆₄ BitVec.ofNat 64 nIdx) ∗
    ((b + 40#64) ↦₆₄ BitVec.ofNat 64 c.n) ∗ ((b + 32#64) ↦₆₄ c.rt1) ∗ ((b + 24#64) ↦₆₄ BitVec.ofNat 64 g.hd) ∗
    ((b + 16#64) ↦₆₄ a.a.fvA) ∗ ((b + 8#64) ↦₆₄ BitVec.ofNat 64 a.a.pfvs.length) ∗ (b ↦₆₄ a.a.pfA) ∗
    memRegion a.lo (b.toNat - a.lo.toNat) ∗
    F7.KCells T.V a.S a.B k.x ∗ KnotWords a.S a.lim k.φ false ∗ IbRoom a.S a.rb rt2 a.rl ∗ Recs T a g c R ∗
    memRegion c.rt1 (rt2.toNat - c.rt1.toNat)

variable (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

def okcuts (nd : Nat) (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (KCut T) where
  lab
    | .outok _ _ _ _ _ => "ib_target_major_of__outok"
  pre
    | .outok g c k rt2 nIdx => fun s =>
        Base T L nd a t s ∧ Fix T a g ∧ NcOK T a g c ∧ KOK T a k ∧ OkRegs T a g c k rt2 nIdx s
  mem
    | .outok g c k rt2 nIdx => fun s => SepProp.Satisfies (OkMem T a R ra t g c k rt2 nIdx s.regs.rsp.toBitVec)
  meas
    | .outok _ _ _ _ _ => fun _ => 0

def SegOutok (nd : Nat) : Prop :=
  ∀ (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : Sp) (c : NCG) (k : KSt T)
    (rt2 : BitVec 64) (nIdx : Nat),
    (okcuts T L nd a R ra t).Region ((majorOfC T L nd).Outcome 0 a R ra t) (.outok g c k rt2 nIdx)

theorem runs_outok {nd : Nat} (h : SegOutok T L nd) (a : IArgs T Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Sp) (c : NCG) (k : KSt T) (rt2 : BitVec 64) (nIdx : Nat) {s : MachineData}
    (hpre : Base T L nd a t s ∧ Fix T a g ∧ NcOK T a g c ∧ KOK T a k ∧ OkRegs T a g c k rt2 nIdx s)
    (hmem : SepProp.Satisfies (OkMem T a R ra t g c k rt2 nIdx s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "ib_target_major_of__outok") s ((majorOfC T L nd).Outcome 0 a R ra t) :=
  Cuts.runs_label (okcuts T L nd a R ra t)
    (fun i => match i with | .outok g c k rt2 nIdx => h a R ra t g c k rt2 nIdx) (.outok g c k rt2 nIdx) rfl hpre hmem

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.Out
