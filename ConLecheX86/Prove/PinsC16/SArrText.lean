import ConLecheX86.Prove.PinsC16.SArr
import ConLecheX86.Prove.Pins.StrC16Text

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.PinsC16.SArr

open ConLecheX86.Prove.Pins ConLecheX86.Prove.Pins.SArr
open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsStr ConLecheX86.Prove.PinsC16.Str

set_option maxRecDepth 8192 in
/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Checker3C16.fn.pn_sarr := by rfl

variable [XHost]

/-- **`pn_sarr`, the pinned text.** The code the reader reads from the pinned text of `pn_sarr`,
placed anywhere in any host program whose code at `pn_str` meets `pnStrC` (`Str.pn_str_meets` proves it of the
pinned text of `pn_str`), meets `pnSArrC` with a stack of 32 bytes below its return cell: for every cursor `p` with
the line's bytes `L` (line invariant), `r14 = S`, the slot at `S + 864`, STRBUF's base word at `S + 1616` and
STRBUF (`cap` bytes, `cap ≤ 2^28`, its size word at `S + 2176`), every caller's frame and return address, the call either returns (System V registers kept,
the line, the table, the base word and STRBUF unchanged, the slot's two words free) with `rax = p + n` for
some `n` at most the line's length; or it ends at a give-up with `r14`, `r15`, DF and the machine constants as at
the call (`F1.GiveUpAt`). -/
theorem pn_sarr_meets {k : Nat} (hstr : pnStrC.Meets Str.D (Kraken.Labels.label! "pn_str"))
    (hk : XInfixAt ConLecheX86.Text.Checker3C16.fn.pn_sarr k) : pnSArrC.Meets (Str.D + 16) (Kraken.Labels.label! "pn_sarr") :=
  pn_sarr_meets_code (code_eq_text ▸ hk) hstr

end ConLecheX86.Prove.PinsC16.SArr
