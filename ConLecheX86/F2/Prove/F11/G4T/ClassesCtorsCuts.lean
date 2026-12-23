import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors
import X86WP.Loop.Cuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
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
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.ClassesCtorsCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.ClassesCtors

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO)

/-! ## The model, from a cut on -/

section Model

variable (T : TierI)

/-- `classesCtors` at the call's arguments, from class `c` on, over `ms`. -/
noncomputable abbrev ccM (a : IArgs T Cc) (c : Nat) (ms : List TargetMajor) :=
  @classesCtorsF2 RState T.I a.a.mode a.fe a.a.p a.a.formerTys a.a.rd a.a.ms c ms

/-- `classCtorsOf` at the call's arguments: class `c`'s constructors `cs`. -/
noncomputable abbrev coM (a : IArgs T Cc) (c : Nat) (cs : List (CValH × Nat)) :=
  @classCtorsOfF2 RState T.I a.a.mode a.fe a.a.p a.a.formerTys a.a.rd a.a.ms c cs

/-- **The rest of `classCtorOf` after `openPisAtFvarsF`**: the fields'
kinds, the fields' agreement, the constructor's type at the class, its parameters instantiated. -/
noncomputable def afterOpenM (a : IArgs T Cc) (M : TargetMajor) (ct : CValH × Nat) (es : List NestCtorNf) (e0 : NestCtorNf)
    (ihs : List (Nat × Nat)) (fvs : List Handle) : AM RState ClassCtor := do
  let kinds ← @classFieldsOf RState T.I a.a.p ihs 0 fvs
  @classFieldsAgreeF2 RState T.I a.a.mode a.fe a.a.p a.a.formerTys a.a.ms fvs es 0 kinds
  let t0 ← @targetCtorAtF2 RState T.I M ct.1
  match ← @instPisWithF2 RState T.I M.ds t0 with
  | none => fail (.internal "generated recursor: constructor parameter telescope")
  | some tyD => pure ⟨ct.1, ct.2, kinds, tyD, e0.ty⟩

end Model

/-! ## The ghosts -/

/-- The state a cut has reached: the model's state, the image, the fuel, the room's top. -/
structure Rc (T : TierI) where
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64

/-- The outer loop's ghost: the state reached, the classes' constructors made (`yss`), the CTORS words written
(`cw`, one CCTL address per class done), the room's records before the current class's CCTL. -/
structure Gc (T : TierI) where
  g : Rc T
  yss : List (List ClassCtor)
  cw : List (BitVec 64)
  rs : ConLecheX86.Prove.F11.G4T.ClassesCtors.Recs

/-! ## The pure facts -/

variable [XHost] (T : TierI)

variable (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

/-- What `ibEC`'s post asks of a state reached (at the call's view `a.fe`), the image's environment the entry's
(`classesCtorsC`'s exit fact, and what makes `ctorAtC`'s entry fact hold at every call: the last conjunct). -/
def RcOK (a : IArgs T Cc) (g : Rc T) : Prop :=
  KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl ∧ g.x.env = a.x.env

/-- What holds at every cut after the prologue, besides the memory and the loop registers: the entry's `rsp` 152
above, `r14`, `r15`, the kept registers, `df` clear, the entry's contract facts (at a state with the entry's `rsp`),
the alignment. -/
def CcBase (nd : Nat) (a : IArgs T Cc) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 152#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (classesCtorsC T L nd).args a s0 ∧
      (classesCtorsC T L nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

def ClsRegs (a : IArgs T Cc) (G : Gc T) (s : MachineData) : Prop :=
  s.regs.rbx.toBitVec.toNat = G.cw.length ∧ G.cw.length ≤ a.a.ms.length ∧ ConLecheX86.Prove.F11.G4T.ClassesCtors.CtorsDone G.rs G.yss G.cw ∧
    RcOK T a G.g ∧ a.rt.toNat + 8 * a.a.ms.length ≤ G.g.rt.toNat ∧
    ccM T a 0 a.a.ms a.σ = (do
      let v ← ccM T a G.cw.length (a.a.ms.drop G.cw.length)
      pure (G.yss ++ v)) G.g.σ ∧
    ConLecheX86.Prove.F11.G4T.ClassesCtors.TyDsLive G.g.σ.store G.yss

def CtorFacts (a : IArgs T Cc) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (s : MachineData) : Prop :=
  G.cw.length < a.a.ms.length ∧ a.a.ms[G.cw.length]? = some J.M ∧ ConLecheX86.Prove.F11.G4T.ClassesCtors.CtorsDone G.rs G.yss G.cw ∧
    ConLecheX86.Prove.F11.G4T.ClassesCtors.CctlPart J.rs2 J.ys J.M.ctors.length J.lw ∧ J.ys.length ≤ J.M.ctors.length ∧ RcOK T a G.g ∧
    a.rt.toNat + 8 * a.a.ms.length ≤ J.L.toNat ∧
    s.regs.rbx.toBitVec.toNat = G.cw.length ∧
    s.regs.r12.toBitVec = a.a.msa + BitVec.ofNat 64 (64 * G.cw.length) ∧
    s.regs.rbp.toBitVec.toNat = J.ys.length ∧ s.regs.r13.toBitVec = J.L + BitVec.ofNat 64 (8 + 24 * J.ys.length) ∧
    ConLecheX86.Prove.F11.G4T.ClassesCtors.TyDsLive G.g.σ.store (J.ys :: G.yss)

/-- The model inside class `c` before constructor `j = |ys|`: the rest of class `c`'s constructors, then the rest
of the classes. -/
def CtorM (a : IArgs T Cc) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) : Prop :=
  ccM T a 0 a.a.ms a.σ = (do
    let xs ← coM T a G.cw.length (J.M.ctors.drop J.ys.length)
    let xss ← ccM T a (G.cw.length + 1) (a.a.ms.drop (G.cw.length + 1))
    pure (G.yss ++ (J.ys ++ xs) :: xss)) G.g.σ

def CtorRegs (a : IArgs T Cc) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (s : MachineData) : Prop :=
  CtorFacts T a G J s ∧ CtorM T a G J ∧ J.L.toNat + 8 + 24 * J.M.ctors.length ≤ G.g.rt.toNat

def FiltFacts (a : IArgs T Cc) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf) : Prop :=
  J.ys.length < J.M.ctors.length ∧ J.M.ctors[J.ys.length]? = some Fl.ct ∧ TmOK J.M Fl.tm ∧
    Fl.as.length = J.M.nfs.length ∧ J.L.toNat + 8 + 24 * J.M.ctors.length ≤ Fl.E.toNat ∧
    Fl.E.toNat + 8 + 8 * J.M.nfs.length ≤ G.g.rt.toNat

def FiltRegs (a : IArgs T Cc) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf) (s : MachineData) : Prop :=
  CtorFacts T a G J s ∧ CtorM T a G J ∧ FiltFacts T a G J Fl ∧ Fl.i ≤ J.M.nfs.length ∧
    s.regs.rsi.toBitVec = tmNfs Fl.tm + BitVec.ofNat 64 (8 * Fl.i) ∧
    s.regs.rcx.toBitVec.toNat = J.M.nfs.length - Fl.i ∧ s.regs.r8.toBitVec.toNat = Fl.ew.length ∧
    s.regs.rax.toBitVec = Fl.E ∧ s.regs.rdx.toBitVec.toNat = Fl.ct.1.name ∧
    Fl.ew = ConLecheX86.Prove.F11.G4T.ClassesCtors.esAddrs (Fl.as.take Fl.i) (J.M.nfs.take Fl.i) Fl.ct.1.name ∧
    G.g.rt = Fl.E + BitVec.ofNat 64 (8 + 8 * J.M.nfs.length)

def FiltdRegs (a : IArgs T Cc) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf) (s : MachineData) : Prop :=
  CtorFacts T a G J s ∧ CtorM T a G J ∧ FiltFacts T a G J Fl ∧ Fl.i = J.M.nfs.length ∧
    s.regs.r8.toBitVec.toNat = Fl.ew.length ∧ s.regs.rax.toBitVec = Fl.E ∧
    Fl.ew = ConLecheX86.Prove.F11.G4T.ClassesCtors.esAddrs Fl.as J.M.nfs Fl.ct.1.name ∧
    G.g.rt = Fl.E + BitVec.ofNat 64 (8 + 8 * J.M.nfs.length)

/-- **At the JOIN** (after `ib_open_pis`, `rax ≠ 0`), at the state reached `g` (the outer ghost's `yss`, `cw`, `rs`
unchanged): the filter's entries `e0 :: esr`, the minor slot `sl` (its pairs `ihs`, payload `P`), the fields `fvs`
(`|fvs| = ct.2`, `ib_open_pis`'s facts at `g`), `rax = r`, `rdx = F`; the model from `afterOpenM` on. -/
def JoinRegs (a : IArgs T Cc) (G : Gc T) (g : Rc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf) (O : ConLecheX86.Prove.F11.G4T.ClassesCtors.Go) (s : MachineData) : Prop :=
  CtorFacts T a { G with g := g } J s ∧ FiltFacts T a { G with g := g } J Fl ∧ Fl.i = J.M.nfs.length ∧
    Fl.ew = ConLecheX86.Prove.F11.G4T.ClassesCtors.esAddrs Fl.as J.M.nfs Fl.ct.1.name ∧
    J.M.nfs.filter (·.ctor == Fl.ct.1.name) = O.e0 :: O.esr ∧
    a.a.rd.slots[O.sl]? = some (ClassSlot.minor G.cw.length Fl.ct.1.name O.ihs) ∧ a.a.Ps[O.sl]? = some O.P ∧
    O.fvs.length = Fl.ct.2 ∧ LiveE g.σ.store O.r ∧
    (∀ f ∈ O.fvs, ∃ i ty, g.σ.store.viewE? f = some (.fvar i ty) ∧ LiveE g.σ.store ty) ∧
    s.regs.rax.toBitVec.toNat = O.r ∧ O.r ≠ 0 ∧ s.regs.rdx.toBitVec = O.F ∧
    (Fl.E + BitVec.ofNat 64 (8 + 8 * J.M.nfs.length)).toNat ≤ O.F.toNat ∧
    O.F.toNat + 4 * O.fvs.length ≤ g.rt.toNat ∧
    ccM T a 0 a.a.ms a.σ = (do
      let x ← afterOpenM T a J.M Fl.ct (O.e0 :: O.esr) O.e0 O.ihs O.fvs
      let xs ← coM T a G.cw.length (J.M.ctors.drop (J.ys.length + 1))
      let xss ← ccM T a (G.cw.length + 1) (a.a.ms.drop (G.cw.length + 1))
      pure (G.yss ++ (J.ys ++ x :: xs) :: xss)) g.σ

/-! ## The memory -/

/-- The slots the entry writes (`0(b) ... 40(b)`): p, formerTys, RD, MS, nCls, CTORS. -/
def Slots0 (a : IArgs T Cc) (b : BitVec 64) : SepProp :=
  (b ↦₆₄ a.a.pa) ∗ ((b + 8#64) ↦₆₄ a.a.ft) ∗ ((b + 16#64) ↦₆₄ a.a.rda) ∗ ((b + 24#64) ↦₆₄ a.a.msa) ∗
    ((b + 32#64) ↦₆₄ BitVec.ofNat 64 a.a.ms.length) ∗ ((b + 40#64) ↦₆₄ a.rt)

/-- The knot's cells at a state reached, and the room's head. -/
def CcKnot (a : IArgs T Cc) (g : Rc T) : SepProp :=
  KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl

/-- The room inside class `c`, up to `e`: CTORS (`CTORS[c] = L` written), the records before the CCTL, the CCTL
(`lw` written), the records after it up to `e`. -/
def CtorRoom (a : IArgs T Cc) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (e : BitVec 64) : SepProp :=
  ConLecheX86.Prove.F11.G4T.ClassesCtors.CtorsPart a.rt a.a.ms.length (G.cw ++ [J.L]) ∗
    RoomRecs (a.rt + BitVec.ofNat 64 (8 * a.a.ms.length)) J.L G.rs ∗ (J.L ↦₆₄* J.lw) ∗
    memRegion (J.L + BitVec.ofNat 64 (8 * J.lw.length)) (8 + 24 * J.M.ctors.length - 8 * J.lw.length) ∗
    RoomRecs (J.L + BitVec.ofNat 64 (8 + 24 * J.M.ctors.length)) e J.rs2

def ClsMem (a : IArgs T Cc) (R : SepProp) (ra : Int64) (t : MachineData) (G : Gc T) (b : BitVec 64) : SepProp :=
  ConLecheX86.Prove.F11.G4T.ClassesCtors.FrameC ra t b ∗ memRegion (b + 48#64) 72 ∗ Slots0 T a b ∗ memRegion a.lo (b.toNat - a.lo.toNat) ∗
    CcKnot T a G.g ∗ a.a.cells ∗ ConLecheX86.Prove.F11.G4T.ClassesCtors.CtorsPart a.rt a.a.ms.length G.cw ∗
    RoomRecs (a.rt + BitVec.ofNat 64 (8 * a.a.ms.length)) G.g.rt G.rs ∗ R

def CtorMem (a : IArgs T Cc) (R : SepProp) (ra : Int64) (t : MachineData) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (b : BitVec 64) :
    SepProp :=
  ConLecheX86.Prove.F11.G4T.ClassesCtors.FrameC ra t b ∗ memRegion (b + 48#64) 72 ∗ Slots0 T a b ∗ memRegion a.lo (b.toNat - a.lo.toNat) ∗
    CcKnot T a G.g ∗ a.a.cells ∗ CtorRoom T a G J G.g.rt ∗ R

def FiltMem (a : IArgs T Cc) (R : SepProp) (ra : Int64) (t : MachineData) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf)
    (b : BitVec 64) : SepProp :=
  ConLecheX86.Prove.F11.G4T.ClassesCtors.FrameC ra t b ∗ ((b + 48#64) ↦₆₄ (tmCtors Fl.tm + BitVec.ofNat 64 (24 * J.ys.length))) ∗
    ((b + 56#64) ↦₆₄ Fl.E) ∗ memRegion (b + 64#64) 56 ∗ Slots0 T a b ∗ memRegion a.lo (b.toNat - a.lo.toNat) ∗
    CcKnot T a G.g ∗ ConLecheX86.Prove.F11.G4T.ClassesCtors.CcCellsOpen a.a G.cw.length J.M Fl.tm Fl.as ∗ CtorRoom T a G J Fl.E ∗ ConLecheX86.Prove.F11.G4T.ClassesCtors.EsList J Fl ∗ R

/-- **The memory at the JOIN**: slots 48 ... 80 and 104 written (`|ew|`, `P`, `|ihs|`, `e0.ty`); after the es list,
`ib_open_pis`'s room bytes with the fvs list at `F`. -/
def JoinMem (a : IArgs T Cc) (R : SepProp) (ra : Int64) (t : MachineData) (G : Gc T) (g : Rc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf)
    (O : ConLecheX86.Prove.F11.G4T.ClassesCtors.Go) (b : BitVec 64) : SepProp :=
  ConLecheX86.Prove.F11.G4T.ClassesCtors.FrameC ra t b ∗ ((b + 48#64) ↦₆₄ (tmCtors Fl.tm + BitVec.ofNat 64 (24 * J.ys.length))) ∗
    ((b + 56#64) ↦₆₄ Fl.E) ∗ ((b + 64#64) ↦₆₄ BitVec.ofNat 64 Fl.ew.length) ∗ ((b + 72#64) ↦₆₄ O.P) ∗
    ((b + 80#64) ↦₆₄ BitVec.ofNat 64 O.ihs.length) ∗ memRegion (b + 88#64) 16 ∗
    ((b + 104#64) ↦₆₄ BitVec.ofNat 64 O.e0.ty) ∗ memRegion (b + 112#64) 8 ∗
    Slots0 T a b ∗ memRegion a.lo (b.toNat - a.lo.toNat) ∗
    CcKnot T a g ∗ ConLecheX86.Prove.F11.G4T.ClassesCtors.CcCellsOpen a.a G.cw.length J.M Fl.tm Fl.as ∗ CtorRoom T a G J Fl.E ∗ ConLecheX86.Prove.F11.G4T.ClassesCtors.EsList J Fl ∗
    RoomWith (Fl.E + BitVec.ofNat 64 (8 + 8 * J.M.nfs.length)) g.rt O.F (4 * O.fvs.length)
      (IbList O.F (O.fvs.map (BitVec.ofNat 32))) ∗ R

/-! ## The cut table -/

/-- The cuts of `ib_classes_ctors`. -/
inductive Cut (T : TierI)
  | entry
  | cls (G : Gc T)
  | ctor (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj)
  | filt (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf)
  | filtd (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf)

/-- The measure inside class `c`, before constructor `j` (the outer weight `2^80`, the inner `2^40`). -/
def measIn (a : IArgs T Cc) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) : Nat :=
  (a.a.ms.length - G.cw.length - 1) * 2 ^ 80 + (J.M.ctors.length - J.ys.length) * 2 ^ 40

def measFiltd (a : IArgs T Cc) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) : Nat := measIn T a G J + 1

def cuts (nd : Nat) (a : IArgs T Cc) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_classes_ctors"
    | .cls _ => "ib_classes_ctors__cls"
    | .ctor _ _ => "ib_classes_ctors__ctor"
    | .filt _ _ _ => "ib_classes_ctors__filt"
    | .filtd _ _ _ => "ib_classes_ctors__filtd"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (classesCtorsC T L nd).args a s ∧ (classesCtorsC T L nd).acc a s
    | .cls G => fun s => CcBase T L nd a t s ∧ ClsRegs T a G s
    | .ctor G J => fun s => CcBase T L nd a t s ∧ CtorRegs T a G J s
    | .filt G J Fl => fun s => CcBase T L nd a t s ∧ FiltRegs T a G J Fl s
    | .filtd G J Fl => fun s => CcBase T L nd a t s ∧ FiltdRegs T a G J Fl s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((classesCtorsC T L nd).pre a t.noMem ∗ R))
    | .cls G => fun s => SepProp.Satisfies (ClsMem T a R ra t G s.regs.rsp.toBitVec)
    | .ctor G J => fun s => SepProp.Satisfies (CtorMem T a R ra t G J s.regs.rsp.toBitVec)
    | .filt G J Fl => fun s => SepProp.Satisfies (FiltMem T a R ra t G J Fl s.regs.rsp.toBitVec)
    | .filtd G J Fl => fun s => SepProp.Satisfies (FiltMem T a R ra t G J Fl s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 200
    | .cls G => fun _ => (a.a.ms.length - G.cw.length) * 2 ^ 80
    | .ctor G J => fun _ => measIn T a G J + 2 ^ 39
    | .filt G J Fl => fun _ => measIn T a G J + 2 * (J.M.nfs.length - Fl.i) + 2
    | .filtd G J _ => fun _ => measFiltd T a G J

/-- The function's outcome for the call `(a, R, ra, t)`. -/
abbrev ccPost (nd : Nat) (a : IArgs T Cc) (R : SepProp) (ra : Int64) (t : MachineData) : MachineState → Prop :=
  (classesCtorsC T L nd).Outcome 0 a R ra t

def EntryRegion (nd : Nat) : Prop :=
  ∀ (a : IArgs T Cc) (R : SepProp) (ra : Int64) (t : MachineData),
    (cuts T L nd a R ra t).Region (ccPost T L nd a R ra t) .entry

def ClsRegion (nd : Nat) : Prop :=
  ∀ (a : IArgs T Cc) (R : SepProp) (ra : Int64) (t : MachineData) (G : Gc T),
    (cuts T L nd a R ra t).Region (ccPost T L nd a R ra t) (.cls G)

def CtorRegion (nd : Nat) : Prop :=
  ∀ (a : IArgs T Cc) (R : SepProp) (ra : Int64) (t : MachineData) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj),
    (cuts T L nd a R ra t).Region (ccPost T L nd a R ra t) (.ctor G J)

def FiltRegion (nd : Nat) : Prop :=
  ∀ (a : IArgs T Cc) (R : SepProp) (ra : Int64) (t : MachineData) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf),
    (cuts T L nd a R ra t).Region (ccPost T L nd a R ra t) (.filt G J Fl)

/-- What holds at the JOIN, besides the memory. -/
def JoinPre (nd : Nat) (a : IArgs T Cc) (t : MachineData) (G : Gc T) (g : Rc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf) (O : ConLecheX86.Prove.F11.G4T.ClassesCtors.Go)
    (s : MachineData) : Prop :=
  CcBase T L nd a t s ∧ JoinRegs T a G g J Fl O s

def JoinRegion (k nd : Nat) : Prop :=
  ∀ (a : IArgs T Cc) (R : SepProp) (ra : Int64) (t : MachineData) (G : Gc T) (g : Rc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf)
    (O : ConLecheX86.Prove.F11.G4T.ClassesCtors.Go) (s : MachineData),
    JoinPre T L nd a t G g J Fl O s → SepProp.Satisfies (JoinMem T a R ra t G g J Fl O s.regs.rsp.toBitVec) s.dmem →
      Runs (ConLecheX86.Prove.F11.G4T.ClassesCtors.joinAddr k) s ((cuts T L nd a R ra t).Tgt (ccPost T L nd a R ra t) (measFiltd T a G J))

def FiltdRegion (k nd : Nat) : Prop :=
  ∀ (a : IArgs T Cc) (R : SepProp) (ra : Int64) (t : MachineData) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf),
    (∀ (g : Rc T) (O : ConLecheX86.Prove.F11.G4T.ClassesCtors.Go) (s : MachineData), JoinPre T L nd a t G g J Fl O s →
      SepProp.Satisfies (JoinMem T a R ra t G g J Fl O s.regs.rsp.toBitVec) s.dmem →
        Runs (ConLecheX86.Prove.F11.G4T.ClassesCtors.joinAddr k) s ((cuts T L nd a R ra t).Tgt (ccPost T L nd a R ra t) (measFiltd T a G J))) →
    (cuts T L nd a R ra t).Region (ccPost T L nd a R ra t) (.filtd G J Fl)

end ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
