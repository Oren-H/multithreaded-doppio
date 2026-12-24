import ConLecheX86.Prove.F11.StreamRulesShape
import ConLecheX86Text.F2
import ConLecheX86.Prove.F11.StreamRulesShapeText

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.StreamRulesShape

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Prove.F11 ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.StreamRulesShape

variable [X86WP.XHost]

omit [X86WP.XHost] in
set_option maxRecDepth 1000000 in
theorem code_f2 :
    ConLecheX86.Text.F2.fn.ib_stream_rules_shape = ConLecheX86.Text.F11Stream1.fn.ib_stream_rules_shape := rfl

theorem ib_stream_rules_shape_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_stream_rules_shape k) :
    rsC.Meets 0 (Kraken.Labels.label! "ib_stream_rules_shape") :=
  ConLecheX86.Prove.F11.StreamRulesShape.ib_stream_rules_shape_meets (code_f2 ▸ hk)

end ConLecheX86.F2.Prove.F11.StreamRulesShape
