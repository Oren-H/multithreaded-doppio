import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.G0.Alloc

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

variable [XHost]

theorem ib_alloc_closed {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k) :
    ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") :=
  ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 hk

end ConLecheX86.F2.Compose.Closed
