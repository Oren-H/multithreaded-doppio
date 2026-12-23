import ConLecheX86.F2.Prove.F11.G2.SumCtorCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G2.SumCtorSeg

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.SumCtor
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.F11.G2.SumCtor (b0 b1 b2 b4 b5 b6 sms sc St zx wpS_ent' roAcc_rd ro_agree free8)

section Seg

variable [XHost] (T : TierI)

structure SG (T : TierI) where
  hdr : List (BitVec 64)
  e : List (BitVec 64)
  cw : List (BitVec 64)
  cq : List Handle × Handle
  cqL : BitVec 64
  xq : List Handle × Handle
  xqL : BitVec 64
  hd : Handle
  xargs : List Handle
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64

/-- **The facts every segment point shares**: the frame (`rsp` = entry `rsp` - 88), `rbx` the SHAPE, `rbp` the MS
entry, `r12` the CS entry, `r13 = nP`; the records and their fields; the image. -/
def SegBase (nd : Nat) (a : IArgs T SumA) (t s : MachineData) (g : SG T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 88#64 ∧ s.regs.rbx.toBitVec = a.a.pa ∧
    s.regs.rbp.toBitVec = MsAddr g.hdr a.a.i ∧ s.regs.r12.toBitVec = CsAddr g.hdr g.e a.a.j ∧
    s.regs.r13.toBitVec.toNat = a.a.p.nP ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (sumC T nd).args a s0 ∧ (sumC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    InRO a.a.R a.a.pa g.hdr ∧ ShapeHdr a.a.R a.a.b a.a.p g.hdr ∧
    InRO a.a.R (MsAddr g.hdr a.a.i) g.e ∧ g.e.length = 5 ∧ (lo32 g.e 0).toNat = (sms a.a).cvT.name ∧
    (hi32 g.e 0).toNat = (sms a.a).cvT.type ∧ (hi32 g.e 1).toNat = (sms a.a).nIdx ∧
    InRO a.a.R (CsAddr g.hdr g.e a.a.j) g.cw ∧ g.cw.length = 3 ∧ (lo32 g.cw 0).toNat = (sc a.a).1.name ∧
    (hi32 g.cw 0).toNat = (sc a.a).1.type ∧ (lo32 g.cw 1).toNat = (sc a.a).2 ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl ∧
    g.x.env = a.x.env

def SegMem (a : IArgs T SumA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : SG T)
    (c48 c40 c32 c24 c16 room : SepProp) : SepProp :=
  ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ ra.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗ c48 ∗ c40 ∗ c32 ∗ c24 ∗ c16 ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ g.cqL) ∗
    (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (a.a.isProp.toNat + 2 * a.a.p.large.toNat)) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
    ROCells a.a.R ∗ a.a.b.cells ∗ room ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- The room with the first list: junk `[a.rt, cqL)`, the list, junk up to `rt`. -/
def Room1 (a : IArgs T SumA) (g : SG T) : SepProp :=
  memRegion a.rt (g.cqL.toNat - a.rt.toNat) ∗ IbList g.cqL (u32s g.cq.1) ∗
    memRegion (g.cqL + BitVec.ofNat 64 (4 * a.a.p.nP)) (g.rt.toNat - (g.cqL.toNat + 4 * a.a.p.nP))

/-- The room with the first list and the field list. -/
def Room2 (a : IArgs T SumA) (g : SG T) : SepProp :=
  memRegion a.rt (g.cqL.toNat - a.rt.toNat) ∗ IbList g.cqL (u32s g.cq.1) ∗
    memRegion (g.cqL + BitVec.ofNat 64 (4 * a.a.p.nP)) (g.xqL.toNat - (g.cqL.toNat + 4 * a.a.p.nP)) ∗
    IbList g.xqL (u32s g.xq.1) ∗
    memRegion (g.xqL + BitVec.ofNat 64 (4 * (sc a.a).2)) (g.rt.toNat - (g.xqL.toNat + 4 * (sc a.a).2))

/-! ### Point 1: before instruction 38 (the first telescope opened and saved) -/

/-- The registers and facts at point 1: the model ran the constant check, the strip, the result shape and the first
telescope (`cq` at `g.σ`); `cq`'s list at `cqL`, its residual in `32(%rsp)`. -/
def P1 (nd : Nat) (a : IArgs T SumA) (t s : MachineData) (g : SG T) : Prop :=
  SegBase T nd a t s g ∧
    (∃ (σ1 σ3 : RState) (ds : List Handle) (cbody : Handle),
      @Ind.checkConstantVal RState T.I a.a.mode a.fe (sc a.a).1 false false false a.σ = .ok ((), σ1) ∧
      @stripPis RState T.I (a.a.p.nP + (sc a.a).2) (sc a.a).1.type σ1 = .ok (some (ds, cbody), σ1) ∧
      @structCtorResidOkMkF2 RState T.I (sms a.a).cvT.name a.a.p.lps a.a.p.nP (sc a.a).2 (sms a.a).nIdx cbody σ1 =
        .ok (true, σ3) ∧
      @openPisAtFvarsFF2 RState T.I a.a.p.nP (sc a.a).1.type 0 σ3 = .ok (some g.cq, g.σ)) ∧
    g.cq.1.length = a.a.p.nP ∧ LiveE g.σ.store g.cq.2 ∧
    (∀ f ∈ g.cq.1, ∃ i ty, g.σ.store.viewE? f = some (.fvar i ty) ∧ LiveE g.σ.store ty) ∧
    a.rt.toNat ≤ g.cqL.toNat ∧ g.cqL.toNat + 4 * a.a.p.nP ≤ g.rt.toNat ∧
    3 * (a.a.p.nP + (sc a.a).2) < 2 ^ 32

def M1 (a : IArgs T SumA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : SG T) : SepProp :=
  SegMem T a R ra t s g (free8 s 48#64) (free8 s 40#64)
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 g.cq.2) (free8 s 24#64) (free8 s 16#64) (Room1 T a g)

/-! ### Point 2: before instruction 59 (the domains compared, the field telescope opened and saved) -/

def P2 (nd : Nat) (a : IArgs T SumA) (t s : MachineData) (g : SG T) : Prop :=
  SegBase T nd a t s g ∧
    (∃ (σ1 σ3 σ4 σ5 σ6 : RState) (ds : List Handle) (cbody : Handle) (tq : List Handle × Handle),
      @Ind.checkConstantVal RState T.I a.a.mode a.fe (sc a.a).1 false false false a.σ = .ok ((), σ1) ∧
      @stripPis RState T.I (a.a.p.nP + (sc a.a).2) (sc a.a).1.type σ1 = .ok (some (ds, cbody), σ1) ∧
      @structCtorResidOkMkF2 RState T.I (sms a.a).cvT.name a.a.p.lps a.a.p.nP (sc a.a).2 (sms a.a).nIdx cbody σ1 =
        .ok (true, σ3) ∧
      @openPisAtFvarsFF2 RState T.I a.a.p.nP (sc a.a).1.type 0 σ3 = .ok (some g.cq, σ4) ∧
      @openPisAtFvarsFF2 RState T.I a.a.p.nP (sms a.a).cvT.type 0 σ4 = .ok (some tq, σ5) ∧
      @Leaf.structDomsM RState T.I a.a.mode a.fe 0 g.cq.1 tq.1 a.a.p.nP σ5 = .ok (true, σ6) ∧
      @openPisAtFvarsFF2 RState T.I (sc a.a).2 g.cq.2 a.a.p.nP σ6 = .ok (some g.xq, g.σ)) ∧
    g.cq.1.length = a.a.p.nP ∧ (∀ f ∈ g.cq.1, LiveE g.σ.store f) ∧
    g.xq.1.length = (sc a.a).2 ∧ LiveE g.σ.store g.xq.2 ∧
    (∀ f ∈ g.xq.1, ∃ i ty, g.σ.store.viewE? f = some (.fvar i ty) ∧ LiveE g.σ.store ty) ∧
    a.rt.toNat ≤ g.cqL.toNat ∧ g.cqL.toNat + 4 * a.a.p.nP ≤ g.xqL.toNat ∧
    g.xqL.toNat + 4 * (sc a.a).2 ≤ g.rt.toNat ∧
    3 * (a.a.p.nP + (sc a.a).2) < 2 ^ 32

def M2 (a : IArgs T SumA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : SG T) : SepProp :=
  SegMem T a R ra t s g (free8 s 48#64) (free8 s 40#64)
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 g.xq.2) (free8 s 24#64)
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ g.xqL) (Room2 T a g)

/-! ### Point 3: before instruction 73 (the head and the argument count checked: `rax` = nP + nIdx) -/

def P3 (nd : Nat) (a : IArgs T SumA) (t s : MachineData) (g : SG T) : Prop :=
  SegBase T nd a t s g ∧
    @PreM RState T.I a.a.mode a.fe (sms a.a).cvT.name a.a.p.lps a.a.p.nP (sms a.a).nIdx (sc a.a).1 (sc a.a).2
      (sms a.a).cvT a.σ g.cq g.xq g.hd g.σ g.xargs ∧
    s.regs.rax.toBitVec.toNat = a.a.p.nP + (sms a.a).nIdx ∧
    (∀ f ∈ g.cq.1, LiveE g.σ.store f) ∧ (∀ h ∈ g.xargs, LiveE g.σ.store h) ∧ LiveE g.σ.store g.xq.2 ∧
    (∀ f ∈ g.xq.1, ∃ i ty, g.σ.store.viewE? f = some (.fvar i ty) ∧ LiveE g.σ.store ty) ∧
    a.rt.toNat ≤ g.cqL.toNat ∧ g.cqL.toNat + 4 * a.a.p.nP ≤ g.xqL.toNat ∧
    g.xqL.toNat + 4 * (sc a.a).2 ≤ g.rt.toNat

def M3 (a : IArgs T SumA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : SG T) : SepProp :=
  SegMem T a R ra t s g (free8 s 48#64) ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ BitVec.ofNat 64 g.hd)
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 g.xq.2) (free8 s 24#64)
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ g.xqL) (Room2 T a g)

/-- The fall-through and exit continuations of `r_entry`'s goal. -/
abbrev SegQ (nd : Nat) (kk : Nat) (a : IArgs T SumA) (R : SepProp) (ra : Int64) (t : MachineData) :
    MachineData → Prop :=
  fun s' => Runs (Host.addrOf (kk + List.length b0)) s'
    ((cuts T nd a R ra t).Tgt ((sumC T nd).Outcome 0 a R ra t) (2 ^ 64))

abbrev SegE (nd : Nat) (a : IArgs T SumA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Int64 → MachineData → Prop :=
  fun a' s' => Runs a' s' ((cuts T nd a R ra t).Tgt ((sumC T nd).Outcome 0 a R ra t) (2 ^ 64))

end Seg

end ConLecheX86.F2.Prove.F11.G2.SumCtor
