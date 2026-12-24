import ConLecheX86.Prove.F9.PinsC.Iface
import ConLecheX86.Prove.F9.PinsC.ReducePinIface
import ConLecheX86.Prove.F9.PinsC.BiSlots
import ConLecheX86.Prove.F9.PinsC.CrGlue

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.NatPins ConLecheX86.Link ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.Env (ckOf)
open ConLecheX86.Prove.Store (Tables)

namespace ConLecheX86.Prove.F9.PinsC.ReducePin

/-! ## The slots the code reads (R0, byte offset from `S` = 8192 + 4 · slot) -/

/-- The certificate's variable: `BI_CERTVAR_NAT` (8560) / `BI_CERTVAR_BOOL` (8564). -/
def sCv (b : Bool) : Nat := if b then 92 else 93

/-! ## The hypotheses -/

/-! ## The slots by case -/

/-! ## The monad's steps -/

section Steps

variable {C : CoreI}

end Steps

/-! ## The composition -/

end ConLecheX86.Prove.F9.PinsC.ReducePin
