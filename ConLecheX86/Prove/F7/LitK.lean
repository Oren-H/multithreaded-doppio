import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.M3a.RedBase

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F7

/-- `lit_ok`'s argument register: the mask (`edi`: 1 a `Nat` literal, 2 a string literal, 4 a byte array literal). -/
def N1.regsMask (_ : RState) (x : N1) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.v ∧ (x.v = 1 ∨ x.v = 2 ∨ x.v = 4)

/-- `str_lit_to_ctor`'s argument register: a STR node of the model state's store (`edi`). -/
def N1.regsStr (σ : RState) (x : N1) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.v ∧ (σ.store.viewS? x.v).isSome

variable (V : KView) [XHost]

end ConLecheX86.Prove.F7
