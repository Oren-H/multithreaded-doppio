import ConLecheX86.FlushCone.Cap16.PromoteTopInv

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep CRecOK crecSize kindOf)
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.Prove.F5c (StackCells StackFit)

namespace ConLecheX86.Prove.Cap16.Top

open ConLecheX86.Prove.Cap16

variable [XHost]

/-! ## The labels, the stages and the measure -/

/-! ## What the entry cut carries -/

/-! ## What the cuts inside the function carry -/

def Saved (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
          memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame) 8

def BodyMem {V : Tables} (x : PromoArgs V) (R : SepProp) (ra : Int64) (t s : MachineData)
    (cur : (Handle → Handle) → CInfoH → CInfoH) (hsCur : CInfoH → List Handle)
    (extra : Ghost V → MachineData → Prop) : SepProp :=
  ∃∗ gh : Ghost V, ⌜Inv x gh cur hsCur ∧ ScanAt gh s ∧ extra gh s ∧ V.acc t.regs.r14.toBitVec gh.vi⌝ ∗
    ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
      (Mem x gh t.regs.r15.toBitVec t.regs.r14.toBitVec
        (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame) ∗ R))

def Cut.kinds : Cut → List Nat
  | .value => [2, 3]
  | .induct => [5]
  | .ind => [4]
  | .recr => [6]
  | _ => [1, 2, 3, 4, 5, 6]

/-! ## The table -/

/-! ## The unfolding lemmas, one per cut -/

end ConLecheX86.Prove.Cap16.Top
