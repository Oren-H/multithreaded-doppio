import ConLecheX86.Prove.F11.StreamKCheck
import ConLecheX86Text.F2
import ConLecheX86.Prove.F11.StreamKCheckText

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.StreamKCheck

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.RecK ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.StreamKCheck

variable [X86WP.XHost]

omit [X86WP.XHost] in
set_option maxRecDepth 1000000 in
theorem code_f2 : ConLecheX86.Text.F2.fn.ib_stream_k_check = ConLecheX86.Text.F11Stream1.fn.ib_stream_k_check := rfl

theorem ib_stream_k_check_meets (V : ShapeV) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_stream_k_check k)
    (hrk : (rkC V).Meets 0 (Kraken.Labels.label! "ib_rec_k_expected")) :
    (kcC V).Meets 0 (Kraken.Labels.label! "ib_stream_k_check") :=
  ConLecheX86.Prove.F11.StreamKCheck.ib_stream_k_check_meets V (code_f2 ▸ hk) hrk

end ConLecheX86.F2.Prove.F11.StreamKCheck
