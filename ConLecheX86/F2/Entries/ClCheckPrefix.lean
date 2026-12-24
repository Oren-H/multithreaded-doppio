import ConLecheX86Text.Version29
import Kraken.X64.Parser
import X86WP.Policy

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Entries

open X86WP (XInfixAt)

/-- The file of the two entries (`cl_parse`, then `cl_fold`). -/
abbrev tail := ConLecheX86.Text.Version29.fn.cl_entry

variable [X86WP.XHost]

/-- A placement of the file is a placement of `tail`. -/
theorem infix_tail_of_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.cl_entry k) : XInfixAt tail k := hk

end ConLecheX86.F2.Entries
