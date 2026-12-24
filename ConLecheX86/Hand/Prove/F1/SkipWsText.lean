import ConLecheX86.Hand.Prove.F1.SkipWs
import ConLecheX86Text.Version37

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Hand.Prove.F1.SkipWs

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.SkipWs
variable [XHost]

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version37.fn.ps_skip_ws := by rfl

/-- **`ps_skip_ws`, the pinned text.** The code the reader reads from the pinned text of `ps_skip_ws`, placed anywhere in any host program, meets `skipWsC`: for every cursor `p` and bytes `L` with
the line invariant, every caller's frame and return address, the call returns with the System V registers kept,
memory unchanged, `rdx = p + k`, `rax = L[k]`, no LF among the `k` bytes, and the line from `k` on equal to
con-leche's `Json.skipWs` of the line. -/
theorem ps_skip_ws_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ps_skip_ws k) :
    skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws") :=
  skipWs_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Hand.Prove.F1.SkipWs
