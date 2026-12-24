import ConLecheX86Text.Version26
import ConLecheX86.Prove.F9.BasisNamesOk
import ConLecheX86.Prove.F9.BasisReserved
import ConLecheX86.Prove.F9.CapFlush
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.F2.Prove.F9.CapFlushR
import ConLecheX86.F2.Prove.F9.CapFlushRText
import ConLecheX86.Prove.F9.BasisReservedText

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.Carried

variable [XHost]

/-- **`cap_flush` meets `flushCR I F`** at the text's `cap_flush.s`, relative to the four parts' contracts. -/
theorem capFlush_meets_f2 (I : ConLecheX86.Prove.F9.Decl.Iface) (F : ConLecheX86.Prove.F9.Flush.FlushI I) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.cap_flush k) (Q : ConLecheX86.Prove.F9.Flush.Parts I F)
    (hc : ConLecheX86.Prove.F9.Flush.Callees I F Q) :
    (ConLecheX86.F2.Prove.F9.FlushR.flushCR I F).Meets 0 (Kraken.Labels.label! "cap_flush") :=
  ConLecheX86.F2.Prove.F9.FlushR.Code.capFlush_meets I F hk Q hc

end ConLecheX86.F2.Prove.F9.Carried
