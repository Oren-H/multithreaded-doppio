import ConLecheX86.Prove.F11.StreamKCheck
import ConLecheX86.Prove.F11.StreamKCheckCodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F11.StreamKCheck

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.RecK ConLecheX86.Model ConLecheX86.Model.Ind
variable [XHost]
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

theorem ib_stream_k_check_meets (V : ShapeV) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F11Stream1.fn.ib_stream_k_check k)
    (hrk : (rkC V).Meets 0 (Kraken.Labels.label! "ib_rec_k_expected")) :
    (kcC V).Meets 0 (Kraken.Labels.label! "ib_stream_k_check") :=
  kc_meets_code V (StreamKCheckCode.code_eq_text ▸ hk) hrk

end ConLecheX86.Prove.F11.StreamKCheck
