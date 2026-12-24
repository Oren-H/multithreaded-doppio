-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.Prove.F11.G4T.ClassesCtorsLemmas
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsCuts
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
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.ClassesCtorsJoinB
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
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO)

/-! ## The model after `classFieldsAgree` -/

section Model

variable (T : TierI)

/-- **The rest of `classCtorOf` after `classFieldsAgree`**: the
constructor's type at the class, its parameters instantiated. -/
noncomputable def afterAgreeM (M : TargetMajor) (ct : CValH × Nat) (e0 : NestCtorNf) (kinds : List ClassField) :
    AM RState ClassCtor := do
  let t0 ← @targetCtorAtF2 RState T.I M ct.1
  match ← @instPisWithF2 RState T.I M.ds t0 with
  | none => fail (.internal "generated recursor: constructor parameter telescope")
  | some tyD => pure ⟨ct.1, ct.2, kinds, tyD, e0.ty⟩

/-- `afterOpenM` is `classFieldsOf`, `classFieldsAgree`, then `afterAgreeM`. -/
theorem afterOpenM_eq (a : IArgs T Cc) (M : TargetMajor) (ct : CValH × Nat) (es : List NestCtorNf)
    (e0 : NestCtorNf) (ihs : List (Nat × Nat)) (fvs : List Handle) :
    afterOpenM T a M ct es e0 ihs fvs = (do
      let kinds ← @classFieldsOf RState T.I a.a.p ihs 0 fvs
      @classFieldsAgreeF2 RState T.I a.a.mode a.fe a.a.p a.a.formerTys a.a.ms fvs es 0 kinds
      afterAgreeM T M ct e0 kinds) := rfl

end Model

/-! ## The point -/

structure Gb (T : TierI) where
  g : Rc T
  kinds : List ClassField
  KA : BitVec 64
  CX : BitVec 64
  cw : List (BitVec 64)

variable [XHost] (T : TierI)
variable (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

/-- **At the JoinB point** (after `ib_class_fields_agree`), at the state reached `B.g` (the outer ghost's `yss`,
`cw`, `rs` unchanged): the JOIN's facts (`O` as at the JOIN), the kinds (`|kinds| = |fvs|`, `KindsOK`), the room's
layout after the fvs list (`KA`, `CX`, the top), the model from `afterAgreeM` on. -/
def JoinBRegs (a : IArgs T Cc) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf) (O : ConLecheX86.Prove.F11.G4T.ClassesCtors.Go) (B : Gb T) (s : MachineData) : Prop :=
  CtorFacts T a { G with g := B.g } J s ∧ FiltFacts T a { G with g := B.g } J Fl ∧ Fl.i = J.M.nfs.length ∧
    Fl.ew = ConLecheX86.Prove.F11.G4T.ClassesCtors.esAddrs Fl.as J.M.nfs Fl.ct.1.name ∧
    J.M.nfs.filter (·.ctor == Fl.ct.1.name) = O.e0 :: O.esr ∧
    O.fvs.length = Fl.ct.2 ∧ B.kinds.length = O.fvs.length ∧ KindsOK B.kinds ∧ B.cw.length = 8 ∧
    B.KA.toNat + 8 * O.fvs.length ≤ B.CX.toNat ∧ B.CX.toNat + 64 ≤ B.g.rt.toNat ∧
    ccM T a 0 a.a.ms a.σ = (do
      let x ← afterAgreeM T J.M Fl.ct O.e0 B.kinds
      let xs ← coM T a G.cw.length (J.M.ctors.drop (J.ys.length + 1))
      let xss ← ccM T a (G.cw.length + 1) (a.a.ms.drop (G.cw.length + 1))
      pure (G.yss ++ (J.ys ++ x :: xs) :: xss)) B.g.σ

/-- What holds at the JoinB point, besides the memory. -/
def JoinBPre (nd : Nat) (a : IArgs T Cc) (t : MachineData) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf) (O : ConLecheX86.Prove.F11.G4T.ClassesCtors.Go) (B : Gb T)
    (s : MachineData) : Prop :=
  CcBase T L nd a t s ∧ JoinBRegs T a G J Fl O B s

/-- **The memory at the JoinB point** (`b` = `rsp`): JoinMem's, with slots `88(b)` = `F`, `96(b)` = `KA`,
`112(b)` = `CX` written, the knot's cells and the room's head at `B.g`, and after the es list: the fvs list at `F`
(up to `KA`), the KIND words at `KA` (owned), any bytes, the CX's words at `CX` (owned), any bytes up to the top. -/
def JoinBMem (a : IArgs T Cc) (R : SepProp) (ra : Int64) (t : MachineData) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf)
    (O : ConLecheX86.Prove.F11.G4T.ClassesCtors.Go) (B : Gb T) (b : BitVec 64) : SepProp :=
  ConLecheX86.Prove.F11.G4T.ClassesCtors.FrameC ra t b ∗ ((b + 48#64) ↦₆₄ (tmCtors Fl.tm + BitVec.ofNat 64 (24 * J.ys.length))) ∗
    ((b + 56#64) ↦₆₄ Fl.E) ∗ ((b + 64#64) ↦₆₄ BitVec.ofNat 64 Fl.ew.length) ∗ ((b + 72#64) ↦₆₄ O.P) ∗
    ((b + 80#64) ↦₆₄ BitVec.ofNat 64 O.ihs.length) ∗ ((b + 88#64) ↦₆₄ O.F) ∗ ((b + 96#64) ↦₆₄ B.KA) ∗
    ((b + 104#64) ↦₆₄ BitVec.ofNat 64 O.e0.ty) ∗ ((b + 112#64) ↦₆₄ B.CX) ∗
    Slots0 T a b ∗ memRegion a.lo (b.toNat - a.lo.toNat) ∗
    CcKnot T a B.g ∗ ConLecheX86.Prove.F11.G4T.ClassesCtors.CcCellsOpen a.a G.cw.length J.M Fl.tm Fl.as ∗ CtorRoom T a G J Fl.E ∗ ConLecheX86.Prove.F11.G4T.ClassesCtors.EsList J Fl ∗
    RoomWith (Fl.E + BitVec.ofNat 64 (8 + 8 * J.M.nfs.length)) B.KA O.F (4 * O.fvs.length)
      (IbList O.F (O.fvs.map (BitVec.ofNat 32))) ∗
    (B.KA ↦₆₄* B.kinds.map kindWord) ∗
    memRegion (B.KA + BitVec.ofNat 64 (8 * O.fvs.length)) (B.CX.toNat - B.KA.toNat - 8 * O.fvs.length) ∗
    (B.CX ↦₆₄* B.cw) ∗
    memRegion (B.CX + BitVec.ofNat 64 64) (B.g.rt.toNat - (B.CX + BitVec.ofNat 64 64).toNat) ∗ R

def JoinBRegion (k nd : Nat) : Prop :=
  ∀ (a : IArgs T Cc) (R : SepProp) (ra : Int64) (t : MachineData) (G : Gc T) (J : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gj) (Fl : ConLecheX86.Prove.F11.G4T.ClassesCtors.Gf) (O : ConLecheX86.Prove.F11.G4T.ClassesCtors.Go)
    (B : Gb T) (s : MachineData),
    JoinBPre T L nd a t G J Fl O B s → SepProp.Satisfies (JoinBMem T a R ra t G J Fl O B s.regs.rsp.toBitVec) s.dmem →
      Runs (ConLecheX86.Prove.F11.G4T.ClassesCtors.joinBAddr k) s ((cuts T L nd a R ra t).Tgt (ccPost T L nd a R ra t) (measFiltd T a G J))

end ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
