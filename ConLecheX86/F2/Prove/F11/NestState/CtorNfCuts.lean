import ConLecheX86.F2.Prove.F11.NestState.CtorNfC
import ConLecheX86.Prove.F11.NestState.Code
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Loop.Tactic
import ConLecheX86.M1.LinkBase
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.NestSt.CtorNf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestSt ConLecheX86.Prove.F11.NestSt.CtorNf

open_if_ns ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11.Replace
open ConLecheX86.Prove.F11.Nest (NctxFix ProgRO FrameCells NFrame NsCells NsAcc nsOut)
open ConLecheX86.Prove.F11.NestState.Code
open ConLecheX86.F2.Prove.F11.G4T.K53Erase (mapM_take_succ mapM_take_zero ibList_snoc round8_le le_round8 round8_mod
  words64_region hsRO_intro wpS_sepExists wpS_pureL region40)

/-! ## The code -/

/-- `ib_nest_ctor_nf`'s blocks. -/
def nfCode : Program := b17 ++ b18 ++ b19

theorem code_split : code = (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++
    b14 ++ b15 ++ b16) ++ (nfCode ++ (b20 ++ b21 ++ b22)) := by
  simp only [code, nfCode, List.append_assoc]

/-! ## The model -/

def fmap (x : NfA) : FvMap := .holeImg x.ctx x.prog x.prog.length

variable (T : TierI)

/-- The model, run: the ds replaced, then `closed`, then the push. -/
theorem model_ok (x : NfA) {σ σ1 σ2 : RState} {vs : List Handle} {ty : Handle}
    (h1 : x.fr.ds.mapM (fun b => @replaceFVarsF2 RState T.I (fmap x) b) σ = .ok (vs, σ1))
    (h2 : @replaceFVarsF2 RState T.I (fmap x) x.closed σ1 = .ok (ty, σ2)) :
    model T x σ = .ok ({ x.ns with ctorNfs := x.ns.ctorNfs.push ⟨x.cv.name, x.fr.us, vs, ty⟩ }, σ2) := by
  simp only [model, nestCtorNfF2, fmap] at h1 h2 ⊢
  simp only [bind, StateT.bind, Pure.pure, StateT.pure, Except.bind] at h1 h2 ⊢
  rw [h1]
  simp only [h2]
  rfl

theorem isSomeE_ext {st st' : Store} (hx : st.Ext st') {y : Handle} (hs : (st.decodeE y).isSome) :
    (st'.decodeE y).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs; rw [ConLecheX86.Link.decodeE_ext hx hv]; rfl

theorem isSomeN_ext {st st' : Store} (hx : st.Ext st') {y : Handle} (hs : (st.decodeN y).isSome) :
    (st'.decodeN y).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs; rw [ConLecheX86.Link.decodeN_ext hx hv]; rfl

theorem isSomeLs_ext {st st' : Store} (hx : st.Ext st') {y : Handle} (hs : (st.decodeLs y).isSome) :
    (st'.decodeLs y).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs; rw [ConLecheX86.Link.decodeLs_ext hx hv]; rfl

/-- The map's facts survive a store extension. -/
theorem fvMapOK_ext {st st' : Store} (hx : st.Ext st') {F : FvMap} (h : FvMapOK st F) : FvMapOK st' F := by
  cases F with
  | holeImg ctx prog n =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    exact ⟨h0, fun y hy => isSomeN_ext hx (h1 y hy), isSomeLs_ext hx h2, fun y hy => isSomeE_ext hx (h3 y hy),
      fun hl hh => ⟨isSomeN_ext hx (h4 hl hh).1, isSomeLs_ext hx (h4 hl hh).2.1,
        fun y hy => isSomeE_ext hx ((h4 hl hh).2.2 y hy)⟩⟩
  | keyMap ds holes => exact fun y hy => isSomeE_ext hx (h y hy)
  | erase => trivial
  | canon pfvs => exact fun y hy => isSomeE_ext hx (h y hy)

/-! ## The cut table -/

inductive Cut where
  | entry
  | loop (vs : List Handle) (σi : RState) (xi : KImg T.V) (φi : Nat) (fw : List (BitVec 64))
      (dsw : List (BitVec 32))
  | ty (vs : List Handle) (σi : RState) (xi : KImg T.V) (φi : Nat) (fw : List (BitVec 64))
      (dsw : List (BitVec 32))

variable [XHost]

structure LoopOK (x : IArgs T NfA) (vs : List Handle) (σi : RState) (xi : KImg T.V) (φi : Nat) : Prop where
  run : (x.a.fr.ds.take vs.length).mapM (fun b => @replaceFVarsF2 RState T.I (fmap x.a) b) x.σ = .ok (vs, σi)
  le : vs.length ≤ x.a.fr.ds.length
  rep : KRep T.V x.fe xi σi
  geo : KGeom T.V x.x xi
  ext : x.σ.store.Ext σi.store
  φle : φi ≤ x.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σi.store x.x.img xi.img
  live : ∀ h ∈ vs, LiveE σi.store h

/-- The registers at the loop head (`t` the entry state). -/
def LoopRegs (x : IArgs T NfA) (t s : MachineData) (vs : List Handle) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64 ∧ s.regs.rbx.toBitVec = x.a.F ∧
    s.regs.rbp.toBitVec = x.rt ∧ s.regs.r12.toBitVec.toNat = vs.length ∧
    s.regs.r13.toBitVec.toNat = x.a.cv.name ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s

def CellMem (x : IArgs T NfA) (fw : List (BitVec 64)) (vs : List Handle) : SepProp :=
  memRegion x.rt 8 ∗ ((x.rt + 8#64) ↦₃₂ BitVec.ofNat 32 x.a.cv.name) ∗
    ((x.rt + 12#64) ↦₃₂ BitVec.setWidth 32 (fw.getD 3 0#64)) ∗ ((x.rt + 16#64) ↦₆₄ (x.rt + 40#64)) ∗
    ((x.rt + 24#64) ↦₆₄ fw.getD 5 0#64) ∗ memRegion (x.rt + 32#64) 8 ∗
    IbList (x.rt + 40#64) (vs.map (BitVec.ofNat 32)) ∗
    memRegion (x.rt + 40#64 + BitVec.ofNat 64 (4 * vs.length)) (4 * x.a.fr.ds.length - 4 * vs.length) ∗
    memRegion (x.rt + BitVec.ofNat 64 (40 + 4 * x.a.fr.ds.length))
      (round8 (40 + 4 * x.a.fr.ds.length) - (40 + 4 * x.a.fr.ds.length))

/-- The FRAME opened: its 11 words `fw`, its ds list's cells `dsw` (read-only), the other lists and the inline
FVMAP as in `FrameCells`. -/
def FrameOpen (x : IArgs T NfA) (fw : List (BitVec 64)) (dsw : List (BitVec 32)) : SepProp :=
  (x.a.F ↦₆₄* fw) ∗ (fw.getD 4 0#64 ↦₃₂ᵣ* dsw) ∗ HsRO (fw.getD 6 0#64) x.a.fr.names ∗
    HsRO (fw.getD 8 0#64) x.a.fr.holes ∗ Rfv.FvOwn (x.a.F + 88#64) (.keyMap x.a.fr.ds x.a.fr.holes)

/-- The FRAME's facts (`FrameCells`' pure part with the ds list's). -/
structure FrameOK (x : IArgs T NfA) (fw : List (BitVec 64)) (dsw : List (BitVec 32)) : Prop where
  len : fw.length = 11
  w0 : fw.getD 0 0#64 = x.a.C
  w1 : fw.getD 1 0#64 = x.a.P
  w2 : (fw.getD 2 0#64).toNat = x.a.fr.hi
  w3 : (fw.getD 3 0#64).toNat = x.a.fr.us
  w5 : (fw.getD 5 0#64).toNat = x.a.fr.ds.length
  w7 : (fw.getD 7 0#64).toNat = x.a.fr.names.length
  hl : x.a.fr.holes.length = x.a.fr.names.length
  w9 : (fw.getD 9 0#64).toNat = x.a.fr.fuel
  w10 : fw.getD 10 0#64 = (if x.a.fr.root then 1#64 else 0#64)
  rd : RdOK x.a.F 128
  dsEq : dsw.map BitVec.toNat = x.a.fr.ds
  dsRd : RdOK (fw.getD 4 0#64) (4 * dsw.length)

def LoopMem (x : IArgs T NfA) (t : MachineData) (ra : Int64) (R : SepProp) (vs : List Handle) (xi : KImg T.V)
    (φi : Nat) (fw : List (BitVec 64)) (dsw : List (BitVec 32)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
    ((KCells T.V x.S x.B xi ∗ KnotWords x.S x.lim φi false ∗
      IbRoom x.S x.rb (x.rt + BitVec.ofNat 64 (round8 (40 + 4 * x.a.fr.ds.length))) x.rl ∗
      CellMem T x fw vs ∗ FrameOpen T x fw dsw ∗ NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog ∗
      NsCells x.a.C x.a.ns ∗
      Rfv.FvOwn (t.regs.rsp.toBitVec - 88#64) (fmap x.a) ∗
      memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗
      ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ BitVec.ofNat 64 x.a.closed) ∗
      ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 88#64).toNat - x.lo.toNat) ∗ anyHeap) ∗ R)

/-- What the loop keeps of the entry's facts. -/
structure LoopFix (nd : Nat) (x : IArgs T NfA) (t : MachineData) (fw : List (BitVec 64))
    (dsw : List (BitVec 32)) : Prop where
  S : t.regs.r14.toBitVec = x.S
  B : t.regs.r15.toBitVec = x.B
  regs : ∃ s0 : MachineData, NfA.regs x.σ x.a s0
  frame : FrameOK T x fw dsw
  top : x.φ ≤ fuelTop
  slack : x.lo.toNat + cStackSlack ≤ x.lim.toNat
  need : x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat
  room : IbRoomOK x.rb x.rt x.rl
  room' : x.rt.toNat + round8 (40 + 4 * x.a.fr.ds.length) ≤ x.rl.toNat
  rb0 : 0 < x.rb.toNat
  nsroom : ConLecheX86.Prove.F11.Nest.NsRoomOK x.a.ns x.rt
  acc : KAcc T.V x.S x.B x.x
  racc : IbRoomAcc x.S x.rt x.rl
  nsacc : NsAcc x.a.C
  area : StackArea x.lo t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  saved : Kraken.X64.SysV.SavedRegs t t

def cuts (nd : Nat) (x : IArgs T NfA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_nest_ctor_nf"
    | .loop .. => "ib_nest_ctor_nf__ds"
    | .ty .. => "ib_nest_ctor_nf__ty"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctorNfC T nd).args x s ∧ (ctorNfC T nd).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .loop vs σi xi φi fw dsw => fun s => LoopRegs T x t s vs ∧ LoopOK T x vs σi xi φi ∧ LoopFix T nd x t fw dsw
    | .ty vs σi xi φi fw dsw => fun s => LoopRegs T x t s vs ∧ LoopOK T x vs σi xi φi ∧
        LoopFix T nd x t fw dsw ∧ vs.length = x.a.fr.ds.length
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((ctorNfC T nd).pre x t.noMem ∗ R))
    | .loop vs _ xi φi fw dsw => fun _ => SepProp.Satisfies (LoopMem T x t ra R vs xi φi fw dsw)
    | .ty vs _ xi φi fw dsw => fun _ => SepProp.Satisfies (LoopMem T x t ra R vs xi φi fw dsw)
  meas
    | .entry => fun _ => 2 ^ 64 + 1
    | .loop vs .. => fun _ => x.a.fr.ds.length - vs.length + 1
    | .ty .. => fun _ => 0

end ConLecheX86.F2.Prove.F11.NestSt.CtorNf
