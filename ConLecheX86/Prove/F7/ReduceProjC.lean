import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.M3a.WhnfCore

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F7

/-- `reduce_proj(rdi sn, rsi i, rdx c, rcx d)`: the structure name (a name handle of the store), the field index, the
scrutinee (a live expression), the depth. -/
structure RPArgs where
  sn : Handle
  i : Nat
  c : Handle
  d : Nat

def RPArgs.regs (σ : RState) (x : RPArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.sn ∧ t.regs.rsi.toBitVec.toNat = x.i ∧ t.regs.rdx.toBitVec.toNat = x.c ∧
    t.regs.rcx.toBitVec.toNat = x.d ∧ (σ.store.decodeN x.sn).isSome ∧ LiveE σ.store x.c

end ConLecheX86.Prove.F7
