import ConLecheX86.Prove.F9.LpsEq
import ConLecheX86Text.Lps

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F9.LpsEq

variable [XHost]

omit [XHost] in
/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Lps.fn.lps_eq := by rfl

/-- **`lps_eq` meets `lpsEqC`**: the code the reader reads from the pinned text, placed
anywhere in any host program, for every input, every caller's frame and return address. -/
theorem lps_eq_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Lps.fn.lps_eq k) :
    lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq") :=
  lpsEq_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F9.LpsEq
