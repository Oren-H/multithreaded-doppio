import ConLecheX86.F2.Prove.F11.DreadReadModel
import ConLecheX86.F2.Prove.F11.Code.IbClassRead
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.F11.Dread.ReadProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open ConLecheX86.F2.Prove.F11.Dread.ReadModel
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread
open ConLecheX86.F2.Prove.F11.Code.IbClassRead (code code_eq_text)

variable (T : TierI)

/-- The model of the contract. -/
noncomputable abbrev mR (x : ReadArgs) (fe : EnvV) : RM (Option ClassRead) := @classReadF2 RState T.I x.p fe x.p.nP x.p.recs

/-- What the slots' call left, fixed through the loop. -/
structure Lp where
  sls : List ClassSlot
  Ps : List (BitVec 64)
  SA : BitVec 64
  M : BitVec 64
  RC : BitVec 64

inductive Cut (T : TierI) where
  | entry
  | n (rc0 : RecShape) (rs : List RecShape) (σ1 : RState) (x1 : KImg T.V) (φ1 : Nat) (rt1 : BitVec 64)
      (fvs : List Handle) (body : Handle)
  | loop (L : Lp) (cs : List Nat) (σj : RState) (xj : KImg T.V) (φj : Nat) (rtj : BitVec 64)
  | hd (L : Lp) (cs : List Nat) (σj : RState) (xj : KImg T.V) (φj : Nat) (rtj : BitVec 64) (h : Handle)
  | none (σn : RState) (xn : KImg T.V) (φn : Nat) (rn : BitVec 64)

variable [XHost]

/-- The records the function reads (read-only) and the RD's 24 bytes. -/
def XC (x : ReadArgs) : SepProp :=
  ((x.pa ↦₆₄ᵣ* x.hdr) ∗ (shMembers x.hdr ↦₆₄ᵣ* x.mws) ∗ (shRecs x.hdr ↦₆₄ᵣ* x.rs)) ∗ memRegion x.out 24

/-- The return cell and the four saved words, from the body's `rsp` `b`. -/
def Saved (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 104#64) ↦₆₄ ra.toBitVec) ∗ ((b + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 72#64) ↦₆₄ t.regs.r13.toBitVec)

/-- What the entry hands every cut. -/
structure Fix (nd : Nat) (x : IArgs T ReadArgs) (t : MachineData) : Prop where
  S : t.regs.r14.toBitVec = x.S
  B : t.regs.r15.toBitVec = x.B
  regs : ReadArgs.regs x.σ x.a t
  top : x.φ ≤ fuelTop
  slack : x.lo.toNat + cStackSlack ≤ x.lim.toNat
  need : x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat
  room : IbRoomOK x.rb x.rt x.rl
  rb0 : 0 < x.rb.toNat
  racc : IbRoomAcc x.S x.rt x.rl
  xacc : (readSig nd).xacc x.a
  area : StackArea x.lo t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The registers and facts at every cut after the entry. -/
structure Base (nd : Nat) (x : IArgs T ReadArgs) (t s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64
  df : s.df = false
  kept : Kept t s
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  fix : Fix T nd x t

/-- The model state after some calls: its image, fuel and room top. -/
structure St (x : IArgs T ReadArgs) (σc : RState) (xc : KImg T.V) (φc : Nat) (rc : BitVec 64) : Prop where
  rep : KRep T.V x.fe xc σc
  geo : IGeom T x.x xc
  acc : KAcc T.V x.S x.B xc
  ext : x.σ.store.Ext σc.store
  φle : φc ≤ x.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img
  rt : x.rt.toNat ≤ rc.toNat
  room : IbRoomOK x.rb rc x.rl

/-- The slots' facts, fixed through the loop. -/
structure SlotsOK (x : IArgs T ReadArgs) (L : Lp) : Prop where
  recs : 0 < x.a.p.recs.length
  len : L.sls.length = (x.a.p.recs[0]'recs).rP - x.a.p.nP
  ps : L.Ps.length = L.sls.length
  m : L.M.toNat = L.SA.toNat + 24 * L.sls.length
  mw : L.M.toNat + round8 (4 * L.sls.length) ≤ L.RC.toNat
  n32 : L.sls.length < 2 ^ 32
  sa : x.rt.toNat ≤ L.SA.toNat

/-- The loop's registers: `rbp` the recursors left, `rbx` the next RS entry, `r13` the next class cell, `r12` nP. -/
def LoopRegs (x : IArgs T ReadArgs) (L : Lp) (j : Nat) (s : MachineData) : Prop :=
  s.regs.rbp.toBitVec.toNat = x.a.p.recs.length - j ∧ s.regs.rbx.toBitVec = shRecs x.a.hdr + BitVec.ofNat 64 (48 * j) ∧
    s.regs.r13.toBitVec = L.RC + BitVec.ofNat 64 (4 * j) ∧ s.regs.r12.toBitVec.toNat = x.a.p.nP

/-- The memory at the loop head and at the conclusion's head (`b` the body's `rsp`). -/
def LoopMem (x : IArgs T ReadArgs) (t : MachineData) (ra : Int64) (R : SepProp) (L : Lp) (cs : List Nat)
    (xj : KImg T.V) (φj : Nat) (rtj : BitVec 64) (b : BitVec 64) : SepProp :=
  Saved ra t b ∗ memRegion (b + 64#64) 8 ∗ ((b + 56#64) ↦₆₄ BitVec.ofNat 64 L.sls.length) ∗ ((b + 48#64) ↦₆₄ L.SA) ∗
    ((b + 40#64) ↦₆₄ L.RC) ∗ ((b + 32#64) ↦₆₄ BitVec.ofNat 64 (motPosOf L.sls).length) ∗ ((b + 24#64) ↦₆₄ L.M) ∗
    ((b + 16#64) ↦₆₄ x.a.out) ∗ ((b + 8#64) ↦₆₄ x.a.pa) ∗ (b ↦₆₄ x.rt) ∗
    ((KCells T.V x.S x.B xj ∗ KnotWords x.S x.lim φj false ∗ IbRoom x.S x.rb rtj x.rl ∗ XC x.a ∗
      memRegion x.rt (L.SA.toNat - x.rt.toNat) ∗ slotArr L.SA L.sls L.Ps ∗
      IbList L.M (u32s (motPosOf L.sls)) ∗
      memRegion (L.M + BitVec.ofNat 64 (4 * (motPosOf L.sls).length))
        (round8 (4 * L.sls.length) - 4 * (motPosOf L.sls).length) ∗
      chunks L.sls L.Ps (L.M + BitVec.ofNat 64 (round8 (4 * L.sls.length))) L.RC ∗
      IbList L.RC (u32s cs) ∗
      memRegion (L.RC + BitVec.ofNat 64 (4 * cs.length)) (4 * x.a.p.recs.length - 4 * cs.length) ∗
      memRegion (L.RC + BitVec.ofNat 64 (4 * x.a.p.recs.length))
        (rtj.toNat - L.RC.toNat - 4 * x.a.p.recs.length) ∗
      memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

def NMem (x : IArgs T ReadArgs) (t : MachineData) (ra : Int64) (R : SepProp) (x1 : KImg T.V) (φ1 : Nat)
    (rt1 : BitVec 64) (b : BitVec 64) : SepProp :=
  Saved ra t b ∗ memRegion (b + 64#64) 8 ∗ memRegion (b + 56#64) 8 ∗ memRegion (b + 48#64) 8 ∗
    memRegion (b + 40#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗
    ((b + 16#64) ↦₆₄ x.a.out) ∗ ((b + 8#64) ↦₆₄ x.a.pa) ∗ (b ↦₆₄ x.rt) ∗
    ((KCells T.V x.S x.B x1 ∗ KnotWords x.S x.lim φ1 false ∗ IbRoom x.S x.rb rt1 x.rl ∗ XC x.a ∗
      memRegion x.rt (rt1.toNat - x.rt.toNat) ∗ memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

def NoneMem (x : IArgs T ReadArgs) (t : MachineData) (ra : Int64) (R : SepProp) (xn : KImg T.V) (φn : Nat)
    (rn : BitVec 64) (b : BitVec 64) : SepProp :=
  Saved ra t b ∗ memRegion (b + 64#64) 8 ∗ memRegion (b + 56#64) 8 ∗ memRegion (b + 48#64) 8 ∗
    memRegion (b + 40#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗
    memRegion (b + 16#64) 8 ∗ memRegion (b + 8#64) 8 ∗ (b ↦₆₄ x.rt) ∗
    ((KCells T.V x.S x.B xn ∗ KnotWords x.S x.lim φn false ∗ IbRoom x.S x.rb rn x.rl ∗ XC x.a ∗
      memRegion x.rt (rn.toNat - x.rt.toNat) ∗ memRegion x.lo (b.toNat - x.lo.toNat) ∗ anyHeap) ∗ R)

def cuts (nd : Nat) (x : IArgs T ReadArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_class_read"
    | .n .. => "ib_class_read__n"
    | .loop .. => "ib_class_read__loop"
    | .hd .. => "ib_class_read__hd"
    | .none .. => "ib_class_read__none"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (readC T nd).args x s ∧ (readC T nd).acc x s ∧
        (readC T nd).args x t
    | .n rc0 rs σ1 x1 φ1 rt1 fvs body => fun s => Base T nd x t s ∧ St T x σ1 x1 φ1 rt1 ∧
        x.a.p.recs = rc0 :: rs ∧ s.regs.rdi.toBitVec = x.a.pa ∧ s.regs.rsi.toBitVec.toNat = rc0.rP - x.a.p.nP ∧
        s.regs.rax.toBitVec.toNat = body ∧ LiveE σ1.store body ∧
        @openPisAtFvarsFF2 RState T.I x.a.p.nP rc0.cvR.type 0 x.σ = .ok (some (fvs, body), σ1) ∧
        rt1.toNat = x.rt.toNat + round8 (4 * x.a.p.nP)
    | .loop L cs σj xj φj rtj => fun s => Base T nd x t s ∧ St T x σj xj φj rtj ∧ SlotsOK T x L ∧
        LoopRegs T x L cs.length s ∧ cs.length ≤ x.a.p.recs.length ∧ (∀ c ∈ cs, c < 2 ^ 32) ∧
        L.RC.toNat + 4 * x.a.p.recs.length ≤ rtj.toNat ∧
        mR T x.a x.fe x.σ = @readRest RState T.I x.a.p.nP L.sls cs (x.a.p.recs.drop cs.length) σj
    | .hd L cs σj xj φj rtj h => fun s => Base T nd x t s ∧ St T x σj xj φj rtj ∧ SlotsOK T x L ∧
        LoopRegs T x L cs.length s ∧ cs.length < x.a.p.recs.length ∧ (∀ c ∈ cs, c < 2 ^ 32) ∧
        L.RC.toNat + 4 * x.a.p.recs.length ≤ rtj.toNat ∧
        s.regs.rcx.toBitVec.toNat = h ∧ LiveE σj.store h ∧
        mR T x.a x.fe x.σ = @hdRest RState T.I x.a.p.nP L.sls cs (Dread.fvarHeadP σj.store h)
          (x.a.p.recs.drop (cs.length + 1)) σj
    | .none σn xn φn rn => fun s => Base T nd x t s ∧ St T x σn xn φn rn ∧ mR T x.a x.fe x.σ = .ok (none, σn)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((readC T nd).pre x t.noMem ∗ R))
    | .n _ _ _ x1 φ1 rt1 _ _ => fun s => SepProp.Satisfies (NMem T x t ra R x1 φ1 rt1 s.regs.rsp.toBitVec)
    | .loop L cs _ xj φj rtj => fun s => SepProp.Satisfies (LoopMem T x t ra R L cs xj φj rtj s.regs.rsp.toBitVec)
    | .hd L cs _ xj φj rtj _ => fun s => SepProp.Satisfies (LoopMem T x t ra R L cs xj φj rtj s.regs.rsp.toBitVec)
    | .none _ xn φn rn => fun s => SepProp.Satisfies (NoneMem T x t ra R xn φn rn s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 200
    | .n .. => fun _ => 2 ^ 100
    | .loop _ cs .. => fun _ => 2 ^ 34 * (x.a.p.recs.length - cs.length) + 2 ^ 33 + 1
    | .hd _ cs _ _ _ _ h => fun _ => 2 ^ 34 * (x.a.p.recs.length - cs.length) + h + 1
    | .none .. => fun _ => 0

end ConLecheX86.F2.Prove.F11.Dread.ReadProof
