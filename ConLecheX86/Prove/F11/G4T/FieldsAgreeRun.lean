import ConLecheX86.Prove.F11.G4T.FieldsAgreeLoop

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.Prove.F11.G4T.FieldsAgree

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.ACallees

variable (T : TierI)

variable [XHost]

/-- The frame's cells at `r` (the entry's `rsp` less 56): the return cell, the four saved registers, the three
slots. -/
def Frame (ra : Int64) (t : MachineData) (r : BitVec 64) (S16 S8 S0 : SepProp) : SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ S16 ∗ S8 ∗ S0

/-- The read copies the loop reads: the CX words, the KIND words, the fvs cells. -/
def Copies (c : Cx) (vs : List (BitVec 32)) : SepProp :=
  (c.cx ↦₆₄ᵣ* c.cw) ∗ (cxKinds c.cw ↦₆₄ᵣ* c.kinds.map kindWord) ∗ (cxFvs c.cw ↦₃₂ᵣ* vs)

/-! ## The open regions (one Prop per segment between cuts) and the assembly -/

end ConLecheX86.Prove.F11.G4T.FieldsAgree
