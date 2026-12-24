import ConLecheX86.Prove.F9.LpsNodup
import ConLecheX86Text.F9A2

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F1.Decl (u32At lpsWords)

namespace ConLecheX86.Prove.F9.LpsNodup

/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F9A2.fn.lps_nodup := by rfl

variable [XHost]

/-- **`lps_nodup` meets `lpsNodupC`**: the code the reader reads from the pinned text, placed anywhere in any host program, for every input, every caller's frame and return
address. -/
theorem lps_nodup_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.lps_nodup k) :
    lpsNodupC.Meets 0 (Kraken.Labels.label! "lps_nodup") :=
  lpsNodup_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F9.LpsNodup
