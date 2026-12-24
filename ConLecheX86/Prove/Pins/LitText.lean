import ConLecheX86.Prove.Pins.Lit
import ConLecheX86Text.Pins1b

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Pins.Lit

open ConLecheX86.Prove.F1
variable [XHost]

omit [XHost] in
/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Pins1b.fn.pn_lit := by rfl

/-- **`pn_lit`, the pinned text.** The code the reader reads from the pinned text of `pn_lit`,
placed anywhere in any host program, meets `litC`: for every cursor `pos` with the bytes `D` up to `end = rsi`
and every literal `T` at `lit = rdx` (`len = rcx < 2^32`), both lent read-only and readable, every caller's frame
and return address, the call either returns (System V registers kept, `D` and `T` unchanged) and then `T` is a
prefix of `D`, `rax = pos + |T|` and `rdi`, `rsi`, `rdx`, `rcx`, `r10`, `r11` are kept; or it ends at
`cl_exhausted` with `r14`, `r15` and the machine constants as at the call and DF clear (`F1.GiveUpAt`). -/
theorem pn_lit_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Pins1b.fn.pn_lit k) :
    litC.Meets 0 (Kraken.Labels.label! "pn_lit") :=
  pn_lit_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.Pins.Lit
