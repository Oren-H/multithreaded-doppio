import ConLecheX86.Prove.F9.LpsNodupRO
import ConLecheX86.Prove.F9.LpsNodupText

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F1.Decl (u32At lpsWords)

namespace ConLecheX86.Prove.F9.LpsNodup

variable [XHost]

/-- **`lps_nodup` meets `lpsNodupRC`**: the code the reader reads from the pinned text, placed anywhere in any host program, for every input, every caller's
frame and return address, with the word list held READ-ONLY throughout. -/
theorem lps_nodupRO_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.lps_nodup k) :
    lpsNodupRC.Meets 0 (Kraken.Labels.label! "lps_nodup") :=
  lpsNodupRO_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F9.LpsNodup
