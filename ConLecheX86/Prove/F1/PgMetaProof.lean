import ConLecheX86Text.Version30
import ConLecheX86.Prove.F1.PgMetaRun
import ConLecheX86.Prove.F1.PgSkipStr
import ConLecheX86.Prove.F1.PgMetaText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech

namespace ConLecheX86.Prove.F1.PgMeta

variable [XHost]

/-- **`pg_meta`, the pinned text.** The code the reader reads from `pg_meta.s`, placed anywhere
in any host program, meets `metaC` with reservation 48 whenever `ps_skip_ws` meets its contract: a return gives
`rdx` = the byte after a JSON OBJECT that con-leche's `parseValue` reads from the cursor (no LF), the explicit
stack's cells back; the other end is a give-up. -/
theorem pg_meta_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.pg_meta k)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws")) :
    metaC.Meets 48 (Kraken.Labels.label! "pg_meta") := by
  rw [← code_eq_text] at hk
  exact pgMeta_meets_code hk.append_left hws (pgSkipStr_meets_code hk.append_right)

end ConLecheX86.Prove.F1.PgMeta
