import ConLecheX86.Prove.Store.Acc
import ConLecheX86.Prove.Store.GenView

open Kraken.X64

open ConLecheX86.Model X86WP

namespace ConLecheX86.Prove.Store

variable [XHost]

/-- The bytes of T_GEN. -/
def GenAcc (g : GenImg) : Prop := WrOK g.base (8 * g.n)

theorem GenAcc.put {g : GenImg} (h : GenAcc g) (i : Nat) (w : BitVec 64) : GenAcc (g.put i w) := h

end ConLecheX86.Prove.Store
