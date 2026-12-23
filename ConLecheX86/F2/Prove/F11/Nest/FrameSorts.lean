import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.Nest.Code.IbNestFrameSorts
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F7.KArm
import X86WP.Heap.Store
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Nest.FrameSorts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.FrameSorts
open_if_ns ConLecheX86.Prove.F11.Nest.FrameSorts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-! ## Small facts -/

variable [XHost] in
variable [XHost] in
/-! ## The OUTS entries as one word list -/

variable [XHost] in
variable [XHost] in
variable [XHost] in
variable [XHost] in
variable [XHost] in
variable [XHost] in
/-! ## The model, one entry at a time -/

theorem nfs_cons (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (sort : Handle) (hi : Nat)
    (c : CValH × Nat) (cs : List (CValH × Nat)) (o : List NestFieldKind × Handle)
    (os : List (List NestFieldKind × Handle)) :
    @nestFrameSortsF2 RState I mode fe sort hi (c :: cs) (o :: os) = (do
      let xq ← unwrapOr (← @openPisAtFvarsFF2 RState I c.2 o.2 hi)
        (.internal "nested positivity: a walked constructor's fields")
      @checkStructFieldSortsIF2 RState I mode fe false false sort hi xq.1 [] c.2
      @nestFrameSortsF2 RState I mode fe sort hi cs os) := rfl

/-- What the loop has done after `i` entries: every run of the model on the rest from `σi` is a run of the whole
model from the entry state. -/
def Done (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (sort : Handle) (hi : Nat)
    (cs : List (CValH × Nat)) (outs : List (List NestFieldKind × Handle)) (σ0 : RState) (i : Nat)
    (σi : RState) : Prop :=
  ∀ σ', @nestFrameSortsF2 RState I mode fe sort hi (cs.drop i) (outs.drop i) σi = .ok ((), σ') →
    @nestFrameSortsF2 RState I mode fe sort hi cs outs σ0 = .ok ((), σ')

theorem Done.zero (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (sort : Handle) (hi : Nat)
    (cs : List (CValH × Nat)) (outs : List (List NestFieldKind × Handle)) (σ0 : RState) :
    Done I mode fe sort hi cs outs σ0 0 σ0 := by
  intro σ' h; simpa using h

theorem Done.step {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {sort : Handle} {hi : Nat}
    {cs : List (CValH × Nat)} {outs : List (List NestFieldKind × Handle)}
    {σ0 σi σ1 σ2 : RState} {i : Nat} (hc : i < cs.length) (ho : i < outs.length)
    (hd : Done I mode fe sort hi cs outs σ0 i σi) {fvs : List Handle} {r : Handle}
    (h1 : @openPisAtFvarsFF2 RState I (cs[i]).2 (outs[i]).2 hi σi = .ok (some (fvs, r), σ1))
    (h2 : @checkStructFieldSortsIF2 RState I mode fe false false sort hi fvs [] (cs[i]).2 σ1 = .ok ((), σ2)) :
    Done I mode fe sort hi cs outs σ0 (i + 1) σ2 := by
  intro σ' h
  apply hd
  rw [List.drop_eq_getElem_cons hc, List.drop_eq_getElem_cons ho, nfs_cons, RM.bind_ok h1]
  have hu : (@unwrapOr RState _ (some (fvs, r))
      (CheckError.internal "nested positivity: a walked constructor's fields")) σ1 = Except.ok ((fvs, r), σ1) := rfl
  rw [RM.bind_ok hu, RM.bind_ok h2]
  exact h

theorem Done.last {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {sort : Handle} {hi : Nat}
    {cs : List (CValH × Nat)} {outs : List (List NestFieldKind × Handle)} {σ0 σn : RState}
    (hd : Done I mode fe sort hi cs outs σ0 cs.length σn) :
    @nestFrameSortsF2 RState I mode fe sort hi cs outs σ0 = .ok ((), σn) :=
  hd σn (by rw [List.drop_length]; rfl)

/-! ## The cuts -/

section Proof

variable [XHost] (T : TierI)

/-- The ghost of the loop head after `i` entries: the model state, the image, the fuel word, the room's top, the
CS words, the OUTS words, the sort word in the frame. -/
structure G where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  cw : List (BitVec 64)
  ow : List (BitVec 64)
  sw : BitVec 64

inductive Cut (T : TierI) | entry | loop (g : G T)

abbrev fsc (mode : ConLeche.CheckMode) (nd : Nat) := frameSortsC T mode nd

/-- The facts of the loop head (registers and ghost) after `g.i` entries. -/
def LoopRegs (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T FS) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧
    s.regs.rbx.toBitVec = a.a.X + 8#64 ∧ s.regs.rbp.toBitVec = a.a.O ∧ s.regs.r12.toBitVec.toNat = a.a.hi ∧
    s.regs.r13.toBitVec.toNat = g.i ∧ g.i ≤ a.a.cs.length ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (fsc T mode nd).args a s0 ∧ (fsc T mode nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK a.a.X 8 ∧
    CsRep a.a.cs g.cw ∧ CsLps (fun _ _ => True) a.a.cs g.cw ∧ RdOK (a.a.X + 8#64) (8 * g.cw.length) ∧
    ConLecheX86.Prove.F11.Nest.FrameSorts.OutsW a.a.outs g.ow ∧ (g.sw.setWidth 32).toNat = a.a.ctx.sort ∧
    Done T.I mode a.fe a.a.ctx.sort a.a.hi a.a.cs a.a.outs a.σ g.i g.σ ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

def cuts (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T FS) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut T) where
  lab | .entry => "ib_nest_frame_sorts" | .loop _ => "ib_nest_frame_sorts__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (fsc T mode nd).args a s ∧ (fsc T mode nd).acc a s
    | .loop g => fun s => LoopRegs T mode nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((fsc T mode nd).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (NctxFix a.a.C a.a.ctx a.a.holes ∗
        (a.a.X ↦₆₄ᵣ BitVec.ofNat 64 a.a.cs.length) ∗ ((a.a.X + 8#64) ↦₆₄ᵣ* g.cw) ∗
        (a.a.O ↦₆₄* g.ow) ∗ ConLecheX86.Prove.F11.Nest.FrameSorts.ksCells a.a.outs g.ow ∗
        ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 a.a.cs.length) ∗ (s.regs.rsp.toBitVec ↦₆₄ g.sw) ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
        memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop g => fun _ => a.a.cs.length - g.i

end Proof

end ConLecheX86.F2.Prove.F11.Nest.FrameSorts
