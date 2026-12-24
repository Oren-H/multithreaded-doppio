import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.PinsC16.Op
import ConLecheX86.F2.Prove.PinsC16.DumpEntry

open Kraken.X64

open X86WP X86WP.Mech
open ConLecheX86.Prove.Pins

namespace ConLecheX86.F2.Prove.PinsC16.OpText

set_option maxRecDepth 8192 in
/-- The blocks of `pn_dump` are the text of `pn_dump.s`. -/
theorem dump_code_eq_text : ConLecheX86.Prove.PinsC16.Dump.code = ConLecheX86.Text.Version30.fn.pn_dump := by rfl

variable [XHost]

/-- **`pn_dump`, the pinned text**: placed anywhere in any host program it meets `pnDumpC` with the reservation
`48 + max dL (max dS (max dA (max dI dO)))`, given the contracts of `pn_lit`, `pn_str`, `pn_sarr`, `st_intern_str`
and `pn_op`: every call either returns (System V registers kept) with the slice's bytes read to a record that the
model's `scanDump` and `setHMkF2` give, or ends at a give-up. -/
theorem pn_dump_meets {k dL dS dA dI dO : Nat}
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (hstr : ConLecheX86.Prove.PinsC16.Str.pnStrC.Meets dS (Kraken.Labels.label! "pn_str"))
    (hsarr : ConLecheX86.Prove.PinsC16.SArr.pnSArrC.Meets dA (Kraken.Labels.label! "pn_sarr"))
    (hint : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets dI (Kraken.Labels.label! "st_intern_str"))
    (hop : ConLecheX86.F2.Prove.PinsC16.pnOpC.Meets dO (Kraken.Labels.label! "pn_op"))
    (hk : XInfixAt ConLecheX86.Text.Version30.fn.pn_dump k) :
    ConLecheX86.F2.Prove.PinsC16.pnDumpC.Meets (48 + max dL (max dS (max dA (max dI dO))))
      (Kraken.Labels.label! "pn_dump") :=
  ConLecheX86.F2.Prove.PinsC16.DumpEntry.pn_dump_meets_code (dump_code_eq_text ▸ hk) hlit hstr hsarr hint hop

end ConLecheX86.F2.Prove.PinsC16.OpText
