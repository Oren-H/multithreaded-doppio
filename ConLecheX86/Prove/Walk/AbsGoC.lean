import ConLecheX86.Prove.Walk.AbsC
import ConLecheX86.Prove.Walk.AbsModel
import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Walk

/-- The key of a visit `(e, c)` of `abs_go`: `e | c << 32` (`e < 2^32`, `c < 2^16`). -/
def absKey (e c : Nat) : BitVec 64 := BitVec.ofNat 64 (e + c * 2 ^ 32)

variable [XHost]

end ConLecheX86.Prove.Walk
