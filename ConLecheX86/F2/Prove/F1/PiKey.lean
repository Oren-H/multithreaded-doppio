import ConLecheX86Text.Version37
import ConLecheX86.Hand.Prove.F1.PiKey
import ConLecheX86.Hand.Prove.F1.PiKeyText

open Kraken.X64

open X86WP

namespace ConLecheX86.F2.Prove.F1.Key

variable [XHost]

theorem pi_key_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.pi_key k) :
    ConLecheX86.Prove.F1.Key.keyC.Meets 0 (Kraken.Labels.label! "pi_key") :=
  ConLecheX86.Hand.Prove.F1.PiKey.pi_key_meets (k := k) hk

end ConLecheX86.F2.Prove.F1.Key
