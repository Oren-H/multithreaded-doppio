import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.M3c.Defeq
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.DefeqC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open_if_ns ConLecheX86.F2.Prove.F7

/-- `pm_get`'s answer: `0` none, `1 + r` for `some r`. -/
def pgCode : Option Bool → Nat
  | none => 0
  | some r => r.toNat + 1

def resPG (v : Option Bool) (_ : RState) (s : MachineData) : Prop := s.regs.rax.toBitVec.toNat = pgCode v

/-- A unit answer: nothing is promised of the registers. -/
def resUnit (_ : Unit) (_ : RState) (_ : MachineData) : Prop := True

/-- `pm_put(rdi a, rsi b, edx r)`: the pair and the answer. -/
structure HHB where
  a : Handle
  b : Handle
  r : Bool

def HHB.regs (σ : RState) (x : HHB) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.a ∧ t.regs.rsi.toBitVec.toNat = x.b ∧ t.regs.rdx.toBitVec.toNat = x.r.toNat ∧
    LiveE σ.store x.a ∧ LiveE σ.store x.b

/-- One expression handle (`rdi`). -/
def E1.regs (σ : RState) (h : Handle) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = h ∧ LiveE σ.store h

/-- An optional name handle: `rax = 0` for none, else the handle (not 0, below `2^32`). -/
def resON (v : Option Handle) (_ : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec.toNat = 0
  | some c => s.regs.rax.toBitVec.toNat = c ∧ 0 < c ∧ c < 2 ^ 32

/-- `defeq_ctor_against(rdi c, rsi w)`: a constructor name and an expression. -/
structure CW where
  c : Handle
  w : Handle

/-- `c < 2^32`: the text compares only the low 32 bits of `c` (`movl %edi, %ebx; ...; cmpl %ebx, %edi`); the
caller (`defeq_body`) passes `defeq_ctor_target`'s answer, which `resON` bounds. -/
def CW.regs (σ : RState) (x : CW) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.c ∧ t.regs.rsi.toBitVec.toNat = x.w ∧ LiveE σ.store x.w ∧ x.c < 2 ^ 32

/-- **The H-area slot `BI_NAT`** (`S + 8204`, slot 3): the area has 4096 slots, and slot 3 holds the name handle of
`Nat` (`fe.wk.get .natName`). -/
def NatNameSlot [XHost] (V : KView) : Prop :=
  ∀ fe st hs, V.hOK fe st hs → hs.length = 4096 ∧ (hs.getD 3 0#32).toNat = fe.wk.get .natName

/-- **The look for a lasting entry** of the pairs' table: the pair's set, then, where that has the mark, the second home. -/
def last (σ : RState) (e : Bool) (a b : Handle) : Option Bool := (σ.getB e (a, b)).or (σ.getF e false (a, b))

/-- The probe for a lasting entry. -/
def probeLast (e : Bool) (a b : Handle) : RM (Option Bool) := fun σ => .ok (last σ e a b, σ)

/-- The probe for a phase entry: nothing without an overlay. -/
def probePhase (fe : EnvV) (e : Bool) (a b : Handle) : RM (Option Bool) := fun σ =>
  .ok (if fe.ovl.isEmpty then none else σ.getP e (a, b), σ)

variable [XHost] (V : KView)

/-- `pm_get(rdi a, rsi b)`: the defeq memo's probe for a lasting entry in the tower `e`. -/
def pmGetK (nd : Nat) : Contract (KArgs V HH) :=
  rmC V { regs := HH.regs, res := resPG, need := nd } (fun x _ e => probeLast e x.a x.b) fuelTop

/-- **`pm_get_l(rdi a, rsi b)`**: the defeq memo's probe for a phase entry in the tower `e`. -/
def pmGetLK (nd : Nat) : Contract (KArgs V HH) :=
  rmC V { regs := HH.regs, res := resPG, need := nd } (fun x fe e => probePhase fe e x.a x.b) fuelTop

/-- `pm_put(rdi a, rsi b, edx r)`: the defeq memo's put in the tower `e` (the refresh at `a`, then at `b`). -/
def pmPutK (nd : Nat) : Contract (KArgs V HHB) :=
  rmC V { regs := HHB.regs, res := resUnit, need := nd } (fun x fe e => putBM fe e x.a x.b x.r) fuelTop

/-- `defeq_ctor_target(rdi e)`: `ctorTargetH fe e`. -/
def ctorTargetK (nd : Nat) : Contract (KArgs V Handle) :=
  rmC V { regs := E1.regs, res := resON, need := nd } (fun x fe _ => ctorTargetH fe x) fuelTop

/-- `defeq_ctor_against(rdi c, rsi w)`: `ctorHeadAgainstH fe c w`. -/
def ctorAgainstK (nd : Nat) : Contract (KArgs V CW) :=
  rmC V { regs := CW.regs, res := resOB, need := nd } (fun x fe _ => ctorHeadAgainstH fe x.c x.w) fuelTop

end ConLecheX86.F2.Prove.F7.DefeqC
