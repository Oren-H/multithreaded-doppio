import ConLecheX86.Prove.F11.G4T.MinorSlot
import ConLecheX86.Prove.F11.G4T.Code.IbClassMinorSlotText

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F11.G4T.MinorSlot

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.G4T.Code.IbClassMinorSlot (code code_eq_text)
open SepProp
variable [XHost]

/-- **`ib_class_minor_slot` meets its contract**: the code the reader reads from the pinned text
`ib_class_minor_slot.s`, placed anywhere in any host program. For every RD lent
read-only at `rdi` (its SLOT array with the slots `rd.slots`, every slot fitting its cells), every class `c` and
constructor `C` in the low halves of `rsi` / `rdx`: the call returns with the System V registers and `rdi rsi r11`
kept, nothing written, and M4b's `classMinorSlot rd c C` returns `(sl, ihs)` at every state, unchanged, with slot
`sl` the minor `.minor c C ihs`, `rax` its `CSL_P`, `rdx` the count of `ihs`; or it jumps to `cl_reject` (a give-up,
which claims nothing; the model fails there). -/
theorem minor_slot_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F11G4T1.fn.ib_class_minor_slot k) :
    minorSlotC.Meets 0 (Kraken.Labels.label! "ib_class_minor_slot") :=
  minor_slot_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F11.G4T.MinorSlot
