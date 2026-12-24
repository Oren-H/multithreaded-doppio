import ConLecheX86Text.Version29
import ConLecheX86.Hand.Prove.F1.SkipWs
import ConLecheX86.Hand.Prove.F1.SkipWsText

open Kraken.X64

open X86WP
open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.SkipWs

namespace ConLecheX86.F2.Prove.F1.SkipWs

variable [XHost]

theorem ps_skip_ws_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.ps_skip_ws k) :
    skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws") :=
  ConLecheX86.Hand.Prove.F1.SkipWs.ps_skip_ws_meets (k := k) hk

end ConLecheX86.F2.Prove.F1.SkipWs
