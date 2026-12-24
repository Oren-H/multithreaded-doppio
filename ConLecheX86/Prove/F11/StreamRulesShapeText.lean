import ConLecheX86.Prove.F11.StreamRulesShape
import ConLecheX86.Prove.F11.StreamRulesShapeCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F11.StreamRulesShape

open ConLecheX86.Prove.F11 ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.StreamRulesShapeCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
variable [XHost]

/-- **`ib_stream_rules_shape`, the pinned text**, placed anywhere in any host program, meets
`rsC`. -/
theorem ib_stream_rules_shape_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F11Stream1.fn.ib_stream_rules_shape k) :
    rsC.Meets 0 (Kraken.Labels.label! "ib_stream_rules_shape") :=
  rules_shape_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F11.StreamRulesShape
