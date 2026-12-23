import ConLecheX86.Prove.Lvl.LvlC
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.M3c.Iface

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.Lvl.Equiv

/-- The two handle arguments. -/
structure HH where
  u : Handle
  v : Handle

/-- An answer `Option Bool` as the code in `rax` (1 some true, 0 some false, 2 none). -/
def resOB (o : Option Bool) (_ : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = LvlC.ocode o

/-- `lvl_equiv`'s signature: `rdi = u`, `rsi = v`, level handles that decode. -/
def sigEqv : KSig HH (Option Bool) where
  regs σ a t := t.regs.rdi.toBitVec.toNat = a.u ∧ t.regs.rsi.toBitVec.toNat = a.v ∧
    LvlC.LArg σ t.regs.rdi.toBitVec ∧ LvlC.LArg σ t.regs.rsi.toBitVec
  res := resOB
  need := 48

/-- `lvl_equiv_list`'s signature: `rdi = us`, `rsi = vs`, level-list handles (zero-extended) that decode. -/
def sigEqL : KSig HH (Option Bool) where
  regs σ a t := t.regs.rdi.toBitVec.toNat = a.u ∧ t.regs.rsi.toBitVec.toNat = a.v ∧
    a.u < 2 ^ 32 ∧ a.v < 2 ^ 32 ∧ (σ.store.decodeLs a.u).isSome ∧ (σ.store.decodeLs a.v).isSome
  res := resOB
  need := 96

variable [XHost] (V : KView)

end ConLecheX86.Prove.Lvl.Equiv
