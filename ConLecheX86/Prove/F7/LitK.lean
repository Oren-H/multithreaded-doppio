import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.M3a.RedBase

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F7

/-- `lit_ok`'s argument register: the mask (`edi`: 1 a `Nat` literal, 2 a string literal, 4 a byte array literal). -/
def N1.regsMask (_ : RState) (x : N1) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.v ∧ (x.v = 1 ∨ x.v = 2 ∨ x.v = 4)

/-- `lit_ok`'s model: the literal flag of the mask. -/
def litOkM (x : N1) (fe : EnvV) (_ : Bool) : RM Bool :=
  if x.v = 1 then Red.natLitH fe else if x.v = 4 then Red.byteLitH fe else Red.strLitH fe

/-- `str_lit_to_ctor`'s argument register: a STR node of the model state's store (`edi`). -/
def N1.regsStr (σ : RState) (x : N1) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.v ∧ (σ.store.viewS? x.v).isSome

/-- `str_lit_to_ctor`'s model: the string's constructor term. -/
def strLitM (x : N1) (_ : EnvV) (_ : Bool) : RM Handle := do
  Red.strLitToCtor (← Red.strOf x.v)

variable (V : KView) [XHost]

/-- **`lit_ok(edi mask)`** in the knot form: `eax` = the literal flag of the mask. -/
def litOkK (nd : Nat) : Contract (KArgs V N1) :=
  rmC V { regs := N1.regsMask, res := resB, need := nd } litOkM fuelTop

/-- **`str_lit_to_ctor(edi sh)`** in the knot form: `rax` = the constructor term of the string of `sh`. -/
def strLitK (nd : Nat) : Contract (KArgs V N1) :=
  rmC V { regs := N1.regsStr, res := resH, need := nd } strLitM fuelTop

end ConLecheX86.Prove.F7
