import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsJoinB
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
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
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.ClassesCtorsJoinC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.ClassesCtors

open_if_ns ConLecheX86.F2.Prove.F11

/-- The JoinC point's ghost: `ib_target_ctor_at`'s answer `t0` and the state it reached `g` (`σ1`, `x1`, `φ1`,
`rt1`). -/
structure Gc2 (T : TierI) where
  t0 : Handle
  g : Rc T

variable [XHost] (T : TierI)
variable (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

/-- **At the JoinC point** (after `ib_target_ctor_at`): JoinB's facts (they name only the kept registers `rbx`,
`r12`, `rbp`, `r13`), the model step of `targetCtorAt` from `B.g.σ`, `rax` = `t0` a live node of `C.g`, the knot at
`C.g` (relative to `B.g`, in the order of `ibEC`'s post; the last conjunct `ctorAtC`'s exit fact). -/
def JoinCRegs (a : IArgs T Cc) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf) (O : ConLecheX86.Prove.F11.G4T.ClassesCtors.Go) (B : Gb T) (C : Gc2 T)
    (s : MachineData) : Prop :=
  JoinBRegs T a G J Fl O B s ∧
    @targetCtorAtF2 RState T.I J.M Fl.ct.1 B.g.σ = .ok (C.t0, C.g.σ) ∧
    s.regs.rax.toBitVec.toNat = C.t0 ∧ LiveE C.g.σ.store C.t0 ∧
    KRep T.V a.fe C.g.x C.g.σ ∧ IGeom T B.g.x C.g.x ∧ KAcc T.V a.S a.B C.g.x ∧
    B.g.σ.store.Ext C.g.σ.store ∧ C.g.φ ≤ B.g.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept B.g.σ.store C.g.σ.store B.g.x.img C.g.x.img ∧ B.g.rt.toNat ≤ C.g.rt.toNat ∧ IbRoomOK a.rb C.g.rt a.rl ∧
    C.g.x.env = B.g.x.env

/-- What holds at the JoinC point, besides the memory. -/
def JoinCPre (nd : Nat) (a : IArgs T Cc) (t : MachineData) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf) (O : ConLecheX86.Prove.F11.G4T.ClassesCtors.Go) (B : Gb T)
    (C : Gc2 T) (s : MachineData) : Prop :=
  CcBase T L nd a t s ∧ JoinCRegs T a G J Fl O B C s

/-- **The memory at the JoinC point** (`b` = `rsp`): JoinBMem's, with the knot's cells and the room's head at `C.g`,
and `ib_target_ctor_at`'s room bytes `[B.g.rt, C.g.rt)` after the CX's any bytes. -/
def JoinCMem (a : IArgs T Cc) (R : SepProp) (ra : Int64) (t : MachineData) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf)
    (O : ConLecheX86.Prove.F11.G4T.ClassesCtors.Go) (B : Gb T) (C : Gc2 T) (b : BitVec 64) : SepProp :=
  ConLecheX86.Prove.F11.G4T.ClassesCtors.FrameC ra t b ∗ ((b + 48#64) ↦₆₄ (tmCtors Fl.tm + BitVec.ofNat 64 (24 * J.ys.length))) ∗
    ((b + 56#64) ↦₆₄ Fl.E) ∗ ((b + 64#64) ↦₆₄ BitVec.ofNat 64 Fl.ew.length) ∗ ((b + 72#64) ↦₆₄ O.P) ∗
    ((b + 80#64) ↦₆₄ BitVec.ofNat 64 O.ihs.length) ∗ ((b + 88#64) ↦₆₄ O.F) ∗ ((b + 96#64) ↦₆₄ B.KA) ∗
    ((b + 104#64) ↦₆₄ BitVec.ofNat 64 O.e0.ty) ∗ ((b + 112#64) ↦₆₄ B.CX) ∗
    Slots0 T a b ∗ memRegion a.lo (b.toNat - a.lo.toNat) ∗
    CcKnot T a C.g ∗ ConLecheX86.Prove.F11.G4T.ClassesCtors.CcCellsOpen a.a G.cw.length J.M Fl.tm Fl.as ∗ CtorRoom T a G J Fl.E ∗ ConLecheX86.Prove.F11.G4T.ClassesCtors.EsList J Fl ∗
    RoomWith (Fl.E + BitVec.ofNat 64 (8 + 8 * J.M.nfs.length)) B.KA O.F (4 * O.fvs.length)
      (IbList O.F (O.fvs.map (BitVec.ofNat 32))) ∗
    (B.KA ↦₆₄* B.kinds.map kindWord) ∗
    memRegion (B.KA + BitVec.ofNat 64 (8 * O.fvs.length)) (B.CX.toNat - B.KA.toNat - 8 * O.fvs.length) ∗
    (B.CX ↦₆₄* B.cw) ∗
    memRegion (B.CX + BitVec.ofNat 64 64) (B.g.rt.toNat - (B.CX + BitVec.ofNat 64 64).toNat) ∗
    memRegion B.g.rt (C.g.rt.toNat - B.g.rt.toNat) ∗ R

def JoinCRegion (k nd : Nat) : Prop :=
  ∀ (a : IArgs T Cc) (R : SepProp) (ra : Int64) (t : MachineData) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf) (O : ConLecheX86.Prove.F11.G4T.ClassesCtors.Go)
    (B : Gb T) (C : Gc2 T) (s : MachineData),
    JoinCPre T L nd a t G J Fl O B C s → SepProp.Satisfies (JoinCMem T a R ra t G J Fl O B C s.regs.rsp.toBitVec) s.dmem →
      Runs (ConLecheX86.Prove.F11.G4T.ClassesCtors.joinCAddr k) s ((cuts T L nd a R ra t).Tgt (ccPost T L nd a R ra t) (measFiltd T a G J))

end ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
