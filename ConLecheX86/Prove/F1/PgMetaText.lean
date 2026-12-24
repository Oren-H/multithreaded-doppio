import ConLecheX86.Prove.F1.PgMeta
import ConLecheX86Text.Version37

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.Prove.F1.PgMeta

open ConLecheX86.Prove.F1

set_option maxRecDepth 8192 in
theorem code_eq_text : code = ConLecheX86.Text.Version37.fn.pg_meta := by rfl

end ConLecheX86.Prove.F1.PgMeta
