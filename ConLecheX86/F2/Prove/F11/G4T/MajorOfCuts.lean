-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import X86WP.Loop.Cuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4T.MSpec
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
import ConLecheX86.F2.Prove.F5.SpineC2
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
open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.IbTargetMajorOf

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## The model's outside arm -/

section Model

variable {σ : Type} [IndCtx σ]

noncomputable def outsideM (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (pfvs : List Handle) (args : List Handle)
    (I us : Handle) : AM σ TargetMajor := do
        let q ← pinQuotF2
        if I == q then
          fail (.invalid "target rec: the recursor's major is Quot, which is no inductive")
        else
          match ← targetCtorsOf fe I with
          | none => fail (.invalid "target rec: the recursor's major is not a stored inductive")
          | some (nPc, ctors) => do
            let ds := args.take nPc
            if ds.length != nPc then
              fail (.invalid "target rec: the major's parameters mention more than the \
                recursor's parameters")
            else
              let closed ← ds.allM fun x => do
                if (← bvarB coreWalkFuel x) != 0 then pure false
                else pure (decide ((← fvarB coreWalkFuel x) ≤ p.nP))
              if !closed then
                fail (.invalid "target rec: the major's parameters mention more than the \
                  recursor's parameters")
              else
                let names := p.memberNames
                unless ← ds.anyM (fun x => nestOcc names 0 0 x) do
                  fail (.invalid "target rec: the recursor's major is an outside inductive \
                    at an instantiation that is no auxiliary type of the block (official \
                    generates no such auxiliary recursor: `elim_nested_inductive`, \
                    `is_nested`)")
                let (nIdx, sI) ← targetOutsideInstF2 mode fe I us ds
                unless ← liftFueled "level comparison" (← lvlEq? sI p.resSort) do
                  fail (.invalid "target rec: the recursor's major lives in another \
                    universe than the block (Q1)")
                pure { ind := I, lvls := us, ds := ds, nPc := nPc, nIdx := nIdx,
                       ctors := ctors, member := none, nfs := [], pfvs := pfvs }

end Model

section Runs

variable (T : TierI)

/-- **The model's run at an outside major**: the spine read, the head a constant `I.{us}`, no member named `I`; the
rest is `outsideM`. -/
theorem model_outside {a : Args} {fe : EnvV} {σ : RState} {args : List Handle} {hd I us : Handle}
    (hA : @getAppArgs RState T.I coreWalkFuel a.mty σ = .ok (args, σ))
    (hF : @getAppFn RState T.I coreWalkFuel a.mty σ = .ok (hd, σ))
    (hv : σ.store.viewE? hd = some (.const I us))
    (hfi : a.p.memberNames.findIdx? (· == I) = none) :
    model T a fe σ = @outsideM RState T.I a.mode fe a.p a.pfvs args I us σ := by
  have ht := tagOf_const T hv
  have hc := viewConst_const T hv
  unfold model targetMajorOfF2
  refine (RM.bind_ok hA).trans ((RM.bind_ok hF).trans ((RM.bind_ok ht).trans ?_))
  simp only [beq_self_eq_true, ↓reduceIte]
  refine (RM.bind_ok hc).trans ?_
  simp only [hfi]
  rfl

end Runs

/-! ## The state at the cuts after the entry -/

/-- The spine the entry read: the arguments (`A`, outermost first), the head, a constant `I.{us}`. -/
structure Sp where
  args : List Handle
  hd : Handle
  I : Handle
  us : Handle

/-- The spine calls' answers at the model state of the call. -/
def SpOK (st : Store) (e : Handle) (g : Sp) : Prop :=
  Red.numArgsS st e 0 = some g.args.length ∧ Red.appFnS st e = some g.hd ∧
    Red.appArgsAccS st e [] = some g.args ∧ st.viewE? g.hd = some (.const g.I g.us)

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

/-- The room's top after the two allocations of the entry (the TMAJ, the list `A` of `k` u32). -/
abbrev topA (rt : BitVec 64) (k : Nat) : BitVec 64 := rt + 64#64 + BitVec.ofNat 64 (round8 (4 * k))

/-- The frame at `b` (the stack pointer after the prologue): the return address, the four saved registers of the
entry state `t`, the free word at `64(b)`. -/
def FrameF (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 104#64) ↦₆₄ ra.toBitVec) ∗ ((b + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 72#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (b + 64#64) 8

/-- What holds at every cut after the prologue, besides the memory: the entry state's `rsp` 104 above, `r14`, `r15`,
the kept registers, `df` clear, the entry's contract facts (at a state with the entry's `rsp`), the alignment. -/
def Base (nd : Nat) (a : IArgs T Args) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 104#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (majorOfC T L nd).args a s0 ∧ (majorOfC T L nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

def FindMem (a : IArgs T Args) (ra : Int64) (t : MachineData) (g : Sp) (R : SepProp) (b : BitVec 64) : SepProp :=
  FrameF ra t b ∗ memRegion (b + 56#64) 8 ∗ ((b + 48#64) ↦₆₄ BitVec.ofNat 64 a.a.mty) ∗
    memRegion (b + 40#64) 8 ∗ memRegion (b + 32#64) 8 ∗ ((b + 24#64) ↦₆₄ BitVec.ofNat 64 g.hd) ∗
    ((b + 16#64) ↦₆₄ a.a.fvA) ∗ ((b + 8#64) ↦₆₄ BitVec.ofNat 64 a.a.pfvs.length) ∗ (b ↦₆₄ a.a.pfA) ∗
    memRegion a.lo (b.toNat - a.lo.toNat) ∗
    F7.KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb (topA a.rt g.args.length) a.rl ∗
    cells a.a ∗ memRegion a.rt 64 ∗ IbList (a.rt + 64#64) (g.args.map (BitVec.ofNat 32)) ∗
    memRegion (a.rt + 64#64 + BitVec.ofNat 64 (4 * g.args.length))
      (round8 (4 * g.args.length) - 4 * g.args.length) ∗ R

def OutRegs (a : IArgs T Args) (g : Sp) (s : MachineData) : Prop :=
  s.regs.rbx.toBitVec = a.a.pA ∧ s.regs.rbp.toBitVec = a.rt ∧ s.regs.r12.toBitVec = a.rt + 64#64 ∧
    s.regs.r13.toBitVec.toNat = g.args.length ∧ s.regs.rcx.toBitVec.toNat = g.I ∧ g.I < 2 ^ 32 ∧
    SpOK a.σ.store a.a.mty g ∧
    IbRoomOK a.rb (topA a.rt g.args.length) a.rl ∧
    (topA a.rt g.args.length).toNat = a.rt.toNat + 64 + round8 (4 * g.args.length) ∧
    model T a.a a.fe a.σ = @outsideM RState T.I a.a.mode a.fe a.a.p a.a.pfvs g.args g.I g.us a.σ

def OutPre (nd : Nat) (a : IArgs T Args) (t : MachineData) (g : Sp) (s : MachineData) : Prop :=
  Base T L nd a t s ∧ OutRegs T a g s

def OutMem (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : Sp) (s : MachineData) :
    DataMem → Prop :=
  SepProp.Satisfies (FindMem T a ra t g R s.regs.rsp.toBitVec)

def OutsideRegion (nd : Nat) : Prop :=
  ∀ (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : Sp) (s : MachineData),
    OutPre T L nd a t g s → OutMem T a R ra t g s s.dmem →
      Runs (Kraken.Labels.label! "ib_target_major_of__outside") s ((majorOfC T L nd).Outcome 0 a R ra t)

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
