import Doppio.Safe.Layer
import Doppio.Bytes.Binary.Layer
import ConLecheX86.Check.FinalTwoStepOwn

open Kraken.X64

namespace Doppio

open ConLecheX86.Check

/-- **From the statement about the two calls with con-leche's own prelude and pin list.** -/
theorem Layer.safety_of_own {f : File} {code ro : Program} (Λ : Layer f code ro)
    (h64 : System.Platform.numBits = 64) (h : Strong.TwoStepStatementOf code ro) : Safety f :=
  Λ.safety_of h64 h.1.base h.2.1 h.2.2.1 h.2.2.2.1

/-- **Every run of the binary comes to its exit and touches, on the way, only what it may.** (The names in the
statement are written in full, from the root.) -/
theorem safe (h64 : _root_.System.Platform.numBits = 64) : _root_.Doppio.Safety _root_.Doppio.binary :=
  binaryLayer.safety_of_own h64 ConLecheX86.Check.Final.version30_two_step_own

end Doppio
