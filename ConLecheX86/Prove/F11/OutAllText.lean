import ConLecheX86.Prove.F11.OutAll
import ConLecheX86Text.F11G4_1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.OutAll

open ConLecheX86.Prove.Lvl.Zeroness (split8 split24 any_of)

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F11G4_1.fn.ib_rule_out_all := by rfl

variable [XHost]

/-- **`ib_rule_out_all` meets its contract** (`roC V`), at its place in the reader's reading of the pinned file,
relative to `ib_alloc`'s stated contract. -/
theorem ib_rule_out_all_meets (V : OutV) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F11G4_1.fn.ib_rule_out_all k)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (roC V).Meets 0 (Kraken.Labels.label! "ib_rule_out_all") :=
  ro_meets_code V (code_eq_text ▸ hk) ha

end ConLecheX86.Prove.F11.OutAll
