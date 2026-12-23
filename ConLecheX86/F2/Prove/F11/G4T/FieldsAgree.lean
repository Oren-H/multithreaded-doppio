import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Loop.Tactic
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
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FieldsAgree
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsAgree

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## The model -/

section Model

/-- `targetPiDomsWith xs e` answers `some ds` only with one domain per handle of `xs`. -/
theorem pdw_length {I : IndCtx RState} : ∀ (xs : List Handle) (e : Handle) {σ σ' : RState}
    {ds : List Handle}, @targetPiDomsWithF2 RState I xs e σ = .ok (some ds, σ') → ds.length = xs.length
  | [], e, σ, σ', ds, h => by
    simp only [targetPiDomsWithF2, Pure.pure, StateT.pure] at h
    cases h; rfl
  | x :: xs, e, σ, σ', ds, h => by
    unfold targetPiDomsWithF2 at h
    obtain ⟨tg, σ1, -, h⟩ := ConLecheX86.Prove.F11.G4T.FieldsAgree.st_bind_ok h
    split at h
    · obtain ⟨vb, σ2, -, h⟩ := ConLecheX86.Prove.F11.G4T.FieldsAgree.st_bind_ok h
      split at h
      · simp only [failDanglingE, ConLecheX86.Model.Ind.fail, throw, throwThe, MonadExceptOf.throw] at h
        cases h
      · obtain ⟨b', σ3, -, h⟩ := ConLecheX86.Prove.F11.G4T.FieldsAgree.st_bind_ok h
        obtain ⟨o, σ4, ho, h⟩ := ConLecheX86.Prove.F11.G4T.FieldsAgree.st_bind_ok h
        split at h
        · simp only [Pure.pure, StateT.pure] at h
          cases h
          simp only [List.length_cons, pdw_length xs b' (σ := σ3) ho]
        · simp only [Pure.pure, StateT.pure] at h
          cases h
    · simp only [Pure.pure, StateT.pure] at h
      cases h

theorem cna_step {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape}
    {fts : List Handle} {M : TargetMajor} {tele : List Handle} {leaf : Handle} {fvs : List Handle} {i : Nat}
    {e : NestCtorNf} {es : List NestCtorNf} {σ σ1 σ2 : RState} {ds : List Handle} {f : Handle}
    (h1 : @targetPiDomsWithF2 RState I fvs e.ty σ = .ok (some ds, σ1)) (hf : ds[i]? = some f)
    (h2 : @targetK53F2 RState I mode fe p fts M tele leaf f σ1 = .ok (true, σ2)) :
    @classNodesAgreeF2 RState I mode fe p fts M tele leaf fvs i (e :: es) σ =
      @classNodesAgreeF2 RState I mode fe p fts M tele leaf fvs i es σ2 := by
  conv => lhs; rw [classNodesAgreeF2]
  rw [ConLecheX86.Prove.F11.G4T.FieldsAgree.st_bind_of h1]
  simp only [Option.getD, hf]
  rw [ConLecheX86.Prove.F11.G4T.FieldsAgree.st_bind_of h2]
  rfl

/-- What the entry loop has done after `q` entries: every run of the model on the rest from `σq` is a run of the
whole model from the entry state. -/
def NDone (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (fts : List Handle)
    (M : TargetMajor) (tele : List Handle) (leaf : Handle) (fvs : List Handle) (i : Nat) (es : List NestCtorNf)
    (σ0 : RState) (q : Nat) (σq : RState) : Prop :=
  ∀ σ', @classNodesAgreeF2 RState I mode fe p fts M tele leaf fvs i (es.drop q) σq = .ok ((), σ') →
    @classNodesAgreeF2 RState I mode fe p fts M tele leaf fvs i es σ0 = .ok ((), σ')

theorem NDone.zero (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (fts : List Handle) (M : TargetMajor) (tele : List Handle) (leaf : Handle) (fvs : List Handle) (i : Nat)
    (es : List NestCtorNf) (σ0 : RState) : NDone I mode fe p fts M tele leaf fvs i es σ0 0 σ0 := by
  intro σ' h; simpa using h

theorem NDone.step {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape}
    {fts : List Handle} {M : TargetMajor} {tele : List Handle} {leaf : Handle} {fvs : List Handle} {i : Nat}
    {es : List NestCtorNf} {σ0 σq σ1 σ2 : RState} {q : Nat} {ds : List Handle} {f : Handle}
    (hq : q < es.length) (hd : NDone I mode fe p fts M tele leaf fvs i es σ0 q σq)
    (h1 : @targetPiDomsWithF2 RState I fvs (es[q]).ty σq = .ok (some ds, σ1)) (hf : ds[i]? = some f)
    (h2 : @targetK53F2 RState I mode fe p fts M tele leaf f σ1 = .ok (true, σ2)) :
    NDone I mode fe p fts M tele leaf fvs i es σ0 (q + 1) σ2 := by
  intro σ' h
  apply hd
  rw [List.drop_eq_getElem_cons hq, cna_step h1 hf h2]
  exact h

theorem NDone.last {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape}
    {fts : List Handle} {M : TargetMajor} {tele : List Handle} {leaf : Handle} {fvs : List Handle} {i : Nat}
    {es : List NestCtorNf} {σ0 σq : RState} (hd : NDone I mode fe p fts M tele leaf fvs i es σ0 es.length σq) :
    @classNodesAgreeF2 RState I mode fe p fts M tele leaf fvs i es σ0 = .ok ((), σq) := by
  apply hd
  rw [List.drop_length]
  rfl

end Model

/-! ## Read-only records may be held twice -/

/-! ## Memory facts at the level of `⊨` (the logic is affine there) -/

variable [XHost] in
variable [XHost] in

/-! ## The NFS cells, opened -/

/-! ## W_IB lists given back as bytes -/

/-! ## Two u32 values in one word -/

/-! ## The stack frame of four pushed words and 24 bytes -/

/-! ## `ib_class_nodes_agree` -/

section NodesAgree

open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree
open ConLecheX86.F2.Prove.F11.G4T.ACallees
open ConLecheX86.Prove.F11.G4T.ACallees (PdArgs pdOut pdRes)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s)

def faCode : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

/-- `ib_class_nodes_agree`'s blocks. -/
def naCode : Program := b7 ++ b8 ++ b9

theorem code_split : code = ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.faCode ++ ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.naCode := by
  simp only [code, ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.faCode, ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.naCode, List.append_assoc]
variable (T : TierI)

/-- The ghost of the entry loop's head after `q` entries: the model state, the image, the fuel word, the room's
top. -/
structure NG where
  q : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64

/-- The cuts: the entry, and the loop head with the table's addresses `as`, the NFS cells' words `nws` (both
read at the entry), the packed word `pk` of slot 16, and the ghost `g`. -/
inductive NCut (T : TierI) where
  | entry
  | loop (as : List (BitVec 64)) (nws : List (List (BitVec 64))) (pk : BitVec 64) (g : NG T)

variable [XHost]

/-- What the loop keeps of the entry's facts. -/
structure NFix (nd : Nat) (a : IArgs T Na) (t : MachineData) (as : List (BitVec 64))
    (nws : List (List (BitVec 64))) (pk : BitVec 64) : Prop where
  S : t.regs.r14.toBitVec = a.S
  B : t.regs.r15.toBitVec = a.B
  ok : CxOK a.a.c
  live : CxLive a.σ.store a.a.c
  hi : a.a.i < a.a.c.fvs.length
  tl : a.a.tele.length < 2 ^ 32
  lf : a.a.leaf < 2 ^ 32
  leafl : LiveE a.σ.store a.a.leaf
  telel : ∀ h ∈ a.a.tele, LiveE a.σ.store h
  tml : TmLive a.σ.store a.a.M
  top : a.φ ≤ fuelTop
  slack : a.lo.toNat + cStackSlack ≤ a.lim.toNat
  need : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat
  room : IbRoomOK a.rb a.rt a.rl
  acc : KAcc T.V a.S a.B a.x
  racc : IbRoomAcc a.S a.rt a.rl
  area : StackArea a.lo t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  tlen : as.length = a.a.c.es.length
  nfs : ConLecheX86.Prove.F11.G4T.FieldsAgree.NfsW as a.a.c.es nws
  rdcx : RdOK a.a.c.cx 64
  rdt : RdOK (cxEs a.a.c.cw) (8 * as.length)
  pkv : pk.toNat = a.a.tele.length + a.a.leaf * 2 ^ 32

/-- The registers at the loop head after `g.q` entries. -/
def NRegs (a : IArgs T Na) (t s : MachineData) (g : NG T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.rbx.toBitVec = a.a.mt ∧
    s.regs.rbp.toBitVec = a.a.L ∧ s.regs.r12.toBitVec = cxEs a.a.c.cw + BitVec.ofNat 64 (8 * g.q) ∧
    s.regs.r13.toBitVec.toNat = a.a.c.es.length - g.q ∧ g.q ≤ a.a.c.es.length ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

/-- The model's facts at the loop head after `g.q` entries. -/
def NOk (a : IArgs T Na) (g : NG T) : Prop :=
  NDone T.I a.a.c.mode a.fe a.a.c.p a.a.c.formerTys a.a.M a.a.tele a.a.leaf a.a.c.fvs a.a.i a.a.c.es a.σ g.q g.σ ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

end NodesAgree

end ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
