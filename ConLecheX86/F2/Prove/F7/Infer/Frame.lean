import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **The frame of `infer_body`** below and at its return cell (`t` the entry): the return address, the four saved
registers, the 56 bytes of locals. -/
def BFrame (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 88#64) 56

/-- What holds of the entry `t` and the ghost `y` at every point of `infer_body` after its guard (the facts the
contract's `args` and `acc` gave, in the form the arms use). -/
def EntryOK (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) : Prop :=
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea y.lo t.regs.rsp.toBitVec ∧
    y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ y.φ ≤ n ∧ y.φ ≤ fuelTop ∧ y.a.d < 2 ^ 64 ∧ y.a.i < 2 ^ 32

/-- **The registers at an arm's label** (after the dispatch): `rsp = t.rsp - 88`, `rbx = e`, `r12 = d`,
`r13 = io`, `rax` = the tag byte of `e`'s node `v` (zero-extended), `r14`, `r15` as at the entry; the model state and
the image as at the entry (`y.σ`, `y.x`). -/
def ArmPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (v : NodeE) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64 ∧ s.df = false ∧ Kept t s ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.r12.toBitVec.toNat = y.a.d ∧
    s.regs.r13.toBitVec.toNat = y.a.f.toNat ∧ s.regs.rax.toBitVec.toNat = tagOf (.e v) ∧
    EntryOK W n y t ∧ y.σ.store.viewE? y.a.i = some v ∧
    KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe y.x y.σ ∧ KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x

/-- **The memory at an arm's label**: the frame, the reduction state's cells at the entry's image and fuel, the
stack area below the frame, the caller's frame `R`. -/
def ArmMem (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  BFrame ra t ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗
    memRegion y.lo ((t.regs.rsp.toBitVec - 88#64).toNat - y.lo.toNat)) ∗ R)

/-- **What an arm proves**: from its label, in the state the dispatch leaves for a node `v` of its kind, every run
reaches `infer_body`'s outcome (a return with the model's answer, or a give-up). -/
def ArmGoal (lab : String) (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : NodeE) : Prop :=
  ∀ s, ArmPre W n y t v s → ∀ m, m ⊨ ArmMem W y R ra t →
    Runs (Kraken.Labels.label! lab) { s with dmem := m } ((bodyC L W K n).Outcome 0 y R ra t)

/-- **The registers at `infer_body__ret`**: `rsp = t.rsp - 88`, `rax` = the answer `v` (a live node), and the model's
run of the body from `y.σ` answered `v` in `σ'`, the image `x'` stands for `σ'`, the fuel `φ'` did not rise. -/
def RetPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (v : Handle) (σ' : RState)
    (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64 ∧ s.df = false ∧ Kept t s ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rax.toBitVec.toNat = v ∧
    EntryOK W n y t ∧ bodyM L K n y.a y.fe y.e y.σ = .ok (v, σ') ∧ LiveE σ'.store v ∧
    KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x' σ' ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x' ∧ y.σ.store.Ext σ'.store ∧ φ' ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img

/-- **The memory at `infer_body__ret`**: as at an arm's label, at the new image and fuel. -/
def RetMem (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat) : SepProp :=
  BFrame ra t ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗
    memRegion y.lo ((t.regs.rsp.toBitVec - 88#64).toNat - y.lo.toNat)) ∗ R)

/-- **What `infer_body__ret` proves** (the epilogue `addq $56; popq r13 r12 rbp rbx; retq`). -/
def RetGoal (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ∀ v σ' x' φ' s, RetPre L W K n y t v σ' x' φ' s → ∀ m, m ⊨ RetMem W y R ra t x' φ' →
    Runs (Kraken.Labels.label! "infer_body__ret") { s with dmem := m } ((bodyC L W K n).Outcome 0 y R ra t)

end

end ConLecheX86.F2.Prove.F7.Infer.Body
