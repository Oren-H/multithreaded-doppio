import ConLecheX86.Prove.F7.Knot
import ConLecheX86.M3a.Iota
import ConLecheX86.M3c.Iface

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F5c

/-- The argument of both: the const node `k` (`rdi`, zero-extended). -/
structure CK where
  k : Handle

/-- `rdi = k`, a const node of the model's store. -/
def CK.regs (σ : RState) (x : CK) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.k ∧ ∃ n us, σ.store.viewE? x.k = some (.const n us)

variable (V : KView) [XHost]

end ConLecheX86.Prove.F5c
