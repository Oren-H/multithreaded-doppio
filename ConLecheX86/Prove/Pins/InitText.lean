import ConLecheX86.Prove.Pins.Init
import ConLecheX86Text.Pins1b

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Pins.Init

variable [XHost]

omit [XHost] in
/-- The hand-written block is the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Pins1b.fn.pn_init := by rfl

/-- **`pn_init`, the pinned text.** The code the reader reads from the pinned text of `pn_init`,
placed anywhere in any host program, meets `initC`: for every state block `S = r14` whose four pin words are
writable, every caller's frame and return address, the call returns with the System V registers kept, `rdi`,
`rsi`, `r14` kept, and `[S+1416] = rdi`, `[S+1424] = rsi`, `[S+848] = 0`, `[S+856] = 0`. -/
theorem pn_init_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Pins1b.fn.pn_init k) :
    initC.Meets 0 (Kraken.Labels.label! "pn_init") :=
  pn_init_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.Pins.Init
