import ConLecheX86Text.Version26
import ConLecheX86.Prove.F1.PsStrC16
import ConLecheX86Text.Checker3C16
import ConLecheX86.Hand.Prove.F1.PsStrFast
import ConLecheX86.Hand.Prove.F1.PsStrFastText

open Kraken.X64

open X86WP
open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F1.PsStrC16

namespace ConLecheX86.F2.Prove.F1.PsStrC16

variable [XHost]

theorem ps_str_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.ps_str k) :
    psStrC.Meets 0 (Kraken.Labels.label! "ps_str") :=
  ConLecheX86.Hand.Prove.F1.PsStrFast.ps_str_meets hk

end ConLecheX86.F2.Prove.F1.PsStrC16
