import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Mech

namespace ConLecheX86.F2.Compose.Closed

variable [XHost]

theorem st_gen_fix_closed {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.st_gen_fix k) :
    ConLecheX86.F2.Prove.Store.GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix") :=
  ConLecheX86.F2.Prove.Store.GenFix.st_gen_fix_meets_f2 hk

end ConLecheX86.F2.Compose.Closed
