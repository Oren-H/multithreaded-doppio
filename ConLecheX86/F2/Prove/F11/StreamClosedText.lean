import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCodeText

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLeche
set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F11.StreamClosed

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.F2.Prove.F5.Read ConLecheX86.Prove.Exit
variable [XHost]

omit [XHost] in
/-- The block is the reader's reading of the pinned text. -/
theorem code_eq_text' : F2.Prove.F11.StreamClosedCode.code = ConLecheX86.Text.F2.fn.ib_stream_closed :=
  F2.Prove.F11.StreamClosedCode.code_eq_text

/-- **`ib_stream_closed` meets its contract.** The code the reader reads from the pinned text of
`ib_stream_closed`, placed anywhere in any host program, meets `closedC` with reservation `0` whenever the code at
`has_loose_bvar_in` meets `hasLooseBVarInC` with reservation `0`: for every store image in memory (`StoreImgOK2`) and
live expression handles `s` in `rdi` and `g` in `rsi`, with 32 bytes of the stack area free below `rsp`, the call
returns with the System V registers kept, the cells handed back, and `rax` the Boolean `b` with
`(streamClosed s g).run s0 = .ok (b, s0)` on every model state `s0` whose store is the image's; or it ends at a
give-up of the callee with `r14`, `r15`, DF and the caller's frame kept. -/
theorem ib_stream_closed_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_stream_closed k)
    (hhlb : hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in")) :
    closedC.Meets 0 (Kraken.Labels.label! "ib_stream_closed") :=
  closed_meets_code (code_eq_text' ▸ hk) hhlb

end ConLecheX86.F2.Prove.F11.StreamClosed
