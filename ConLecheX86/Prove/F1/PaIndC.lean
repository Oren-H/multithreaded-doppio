import ConLecheX86.Prove.F1.PaIndResC
import ConLecheX86.Prove.F1.PiValidate
import ConLecheX86.Prove.F1.DeclView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
  ConLecheX86.Prove.F1.Decl

namespace ConLecheX86.Prove.F1.PaInd

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Apply

variable [XHost]

/-- The reservation: `rbx` (8), a call's return cell (8), the deepest callee's 96 (`pi_validate`). -/
abbrev D : Nat := 112

end ConLecheX86.Prove.F1.PaInd
