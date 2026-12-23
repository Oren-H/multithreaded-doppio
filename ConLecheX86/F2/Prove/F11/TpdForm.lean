import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.TpdModel
import ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F7.Knot
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.TpdForm

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.PartTpd
open_if_ns ConLecheX86.Prove.F11.PartTpd
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.PartTpd

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.TargetParamsDefeq
open ConLecheX86.Prove.F11.TargetParamsDefeq (Args cells regs acc sig)
open ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq (code code_eq_text)

/-! ## The model, pair by pair -/

variable (T : TierI)

/-- **The model from pair `i` on**: `targetParamsDefEq` at the call's arguments on the dropped lists. -/
def rest (a : Args) (fe : EnvV) (i : Nat) : RM Bool :=
  @targetParamsDefEqF2 RState T.I a.mode fe (ConLecheX86.Prove.F11.PartTpd.dArg a) a.p.memberNames a.lv (IbList.hs a.hv) a.M.pfvs
    (a.M.ds.drop i) (a.eds.drop i)

theorem rest_zero (a : Args) (fe : EnvV) : rest T a fe 0 = ConLecheX86.F2.Prove.F11.TargetParamsDefeq.model T a fe := by
  simp only [rest, ConLecheX86.F2.Prove.F11.TargetParamsDefeq.model, List.drop_zero]

/-- **What the loop has done after `i` pairs**: every answer of the model from `σi` on the pairs from `i` on is
the answer of the whole call from the entry state. -/
def Done (a : Args) (fe : EnvV) (σ0 : RState) (i : Nat) (σi : RState) : Prop :=
  ∀ v σ', rest T a fe i σi = .ok (v, σ') → ConLecheX86.F2.Prove.F11.TargetParamsDefeq.model T a fe σ0 = .ok (v, σ')

theorem Done.zero (a : Args) (fe : EnvV) (σ0 : RState) : Done T a fe σ0 0 σ0 := by
  intro v σ' h; rwa [rest_zero] at h

def Owe (a : Args) (fe : EnvV) (σ0 : RState) (k : RM Bool) (σi : RState) : Prop :=
  ∀ v σ', k σi = .ok (v, σ') → ConLecheX86.F2.Prove.F11.TargetParamsDefeq.model T a fe σ0 = .ok (v, σ')

def tpdRestAt (a : Args) (fe : EnvV) (i : Nat) : RM Bool :=
  @tpdRest RState T.I a.mode fe (ConLecheX86.Prove.F11.PartTpd.dArg a) a.p.memberNames a.lv (IbList.hs a.hv) a.M.pfvs
    (ConLecheX86.Prove.F11.PartTpd.pairA a i) (ConLecheX86.Prove.F11.PartTpd.pairB a i) (rest T a fe (i + 1))

def restA1 (a : Args) (fe : EnvV) (i : Nat) : RM Bool := do
  let closed ← do
    if (← @bvarB RState T.I coreWalkFuel (ConLecheX86.Prove.F11.PartTpd.pairB a i)) != 0 then pure false
    else if (← @fvarB RState T.I coreWalkFuel (ConLecheX86.Prove.F11.PartTpd.pairA a i)) > a.M.pfvs.length then pure false
    else pure (decide ((← @fvarB RState T.I coreWalkFuel (ConLecheX86.Prove.F11.PartTpd.pairB a i)) ≤ a.M.pfvs.length))
  if !closed then pure false else tpdRestAt T a fe i

def restA2 (a : Args) (fe : EnvV) (i : Nat) : RM Bool := do
  let closed ← do
    if (← @fvarB RState T.I coreWalkFuel (ConLecheX86.Prove.F11.PartTpd.pairA a i)) > a.M.pfvs.length then pure false
    else pure (decide ((← @fvarB RState T.I coreWalkFuel (ConLecheX86.Prove.F11.PartTpd.pairB a i)) ≤ a.M.pfvs.length))
  if !closed then pure false else tpdRestAt T a fe i

def restA3 (a : Args) (fe : EnvV) (i : Nat) : RM Bool := do
  let closed ← pure (decide ((← @fvarB RState T.I coreWalkFuel (ConLecheX86.Prove.F11.PartTpd.pairB a i)) ≤ a.M.pfvs.length))
  if !closed then pure false else tpdRestAt T a fe i

def midRest (a : Args) (fe : EnvV) (i : Nat) : Fin 3 → RM Bool
  | 0 => restA1 T a fe i
  | 1 => restA2 T a fe i
  | 2 => restA3 T a fe i

def restCmp (a : Args) (fe : EnvV) (i : Nat) (a' b' : Handle) : RM Bool :=
  if a' == b' then rest T a fe (i + 1)
  else do
    let _ ← @inferTypeCore RState T.I a.mode fe checkFuel (ConLecheX86.Prove.F11.PartTpd.dArg a) a'
    let _ ← @inferTypeCore RState T.I a.mode fe checkFuel (ConLecheX86.Prove.F11.PartTpd.dArg a) b'
    if ← @isDefEqCore RState T.I a.mode fe checkFuel (ConLecheX86.Prove.F11.PartTpd.dArg a) a' b' then rest T a fe (i + 1)
    else pure false

/-- **The bridge between the two cuts**: the rest after the closedness reads is the four abstraction steps
followed by `restCmp` at the handles they returned.  The region `__c4 → __c6` rewrites with this. -/
theorem tpdRestAt_eq (a : Args) (fe : EnvV) (i : Nat) :
    tpdRestAt T a fe i =
      (do
        let ac ← @targetCanonParamsF2 RState T.I a.M.pfvs (ConLecheX86.Prove.F11.PartTpd.pairA a i)
        let a' ← @targetAbsF2 RState T.I a.p.memberNames a.lv (IbList.hs a.hv) ac
        let bc ← @targetCanonParamsF2 RState T.I a.M.pfvs (ConLecheX86.Prove.F11.PartTpd.pairB a i)
        let b' ← @targetAbsF2 RState T.I a.p.memberNames a.lv (IbList.hs a.hv) bc
        restCmp T a fe i a' b') := rfl

/-! ## The stack frame: fifteen words (four pushes and 88 bytes) -/

/-! ## The cuts -/

variable [XHost]

/-- The ghost of the loop head after `i` pairs: the model state, the image, the fuel word, and the TMAJ's words
(fixed when the entry opens `TmajRO`'s existential). -/
structure G where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  tm : List (BitVec 64)

inductive Cut (T : TierI)
  | entry
  | loop (g : G T)
  | mid (g : G T) (j : Fin 3) (k : RM Bool)
  | cut4 (g : G T)
  | cut6 (g : G T) (aH bH : Handle)
  | next (g : G T)
  | exitE (g : G T)
  | exitF (g : G T)
  | ret (g : G T) (v : Bool)

def Frame (nd : Nat) (a : IArgs T Args) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 ∧
    s.regs.rbx.toBitVec = a.a.mA ∧ s.regs.r12.toBitVec = a.a.pA ∧
    s.regs.r13.toBitVec.toNat = ConLecheX86.Prove.F11.PartTpd.nmin a.a ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (tpdC T nd).args a s0 ∧ (tpdC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    TmOK a.a.M g.tm ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img

/-- The facts of the loop head (registers and ghost) after `g.i` pairs. -/
def LoopRegs (nd : Nat) (a : IArgs T Args) (t s : MachineData) (g : G T) : Prop :=
  Frame T nd a t s g ∧ s.regs.rbp.toBitVec.toNat = g.i ∧ g.i ≤ ConLecheX86.Prove.F11.PartTpd.nmin a.a ∧
    Done T a.a a.fe a.σ g.i g.σ

def NextRegs (nd : Nat) (a : IArgs T Args) (t s : MachineData) (g : G T) : Prop :=
  Frame T nd a t s g ∧ s.regs.rbp.toBitVec.toNat + 1 = g.i ∧ g.i ≤ ConLecheX86.Prove.F11.PartTpd.nmin a.a ∧
    Done T a.a a.fe a.σ g.i g.σ

def EndRegs (nd : Nat) (a : IArgs T Args) (t s : MachineData) (g : G T) : Prop :=
  Frame T nd a t s g ∧ Done T a.a a.fe a.σ (ConLecheX86.Prove.F11.PartTpd.nmin a.a) g.σ

def AnsRegs (nd : Nat) (a : IArgs T Args) (t s : MachineData) (g : G T) (v : Bool) : Prop :=
  Frame T nd a t s g ∧ ConLecheX86.F2.Prove.F11.TargetParamsDefeq.model T a.a a.fe a.σ = .ok (v, g.σ)

/-- The cells of the arguments at the loop head, with the TMAJ's words fixed to `g.tm`. -/
def argCells (a : IArgs T Args) (tm : List (BitVec 64)) : SepProp :=
  (a.a.pA ↦₆₄ᵣ* a.a.hdr) ∗ (shMembers a.a.hdr ↦₆₄ᵣ* a.a.msw) ∗ IbList a.a.hA a.a.hv ∗
    TmajROw a.a.mA a.a.M tm ∗ HsRO a.a.edsA a.a.eds

/-- **The memory at every cut inside the function**: the four saved registers and the return address above the
frame, the frame's own words, the reduction state at the ghost, the room, the argument records, the stack area
below, and the caller's frame `R`. -/
def CutMem (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (sp : BitVec 64) : SepProp :=
  ((sp + 120#64) ↦₆₄ ra.toBitVec) ∗ ((sp + 112#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((sp + 104#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sp + 96#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((sp + 88#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ConLecheX86.Prove.F11.PartTpd.frameCells a.a g.tm sp ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
    argCells T a g.tm ∗
    memRegion a.lo (sp.toNat - a.lo.toNat) ∗ R

def CutMem6 (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (sp : BitVec 64)
    (aH : Handle) : SepProp :=
  ((sp + 120#64) ↦₆₄ ra.toBitVec) ∗ ((sp + 112#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((sp + 104#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sp + 96#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((sp + 88#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ConLecheX86.Prove.F11.PartTpd.frameCellsA a.a g.tm sp aH ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
    argCells T a g.tm ∗
    memRegion a.lo (sp.toNat - a.lo.toNat) ∗ R

/-- The facts of a cut inside the pair at `g.i`: the frame, `rbp` the index, the pair exists, and the model's
debt `Owe` at whatever is left of this pair (`k`). -/
def PairRegs (nd : Nat) (a : IArgs T Args) (t s : MachineData) (g : G T) (k : RM Bool) : Prop :=
  Frame T nd a t s g ∧ s.regs.rbp.toBitVec.toNat = g.i ∧ g.i < ConLecheX86.Prove.F11.PartTpd.nmin a.a ∧ Owe T a.a a.fe a.σ k g.σ

end
end ConLecheX86.F2.Prove.F11.PartTpd
