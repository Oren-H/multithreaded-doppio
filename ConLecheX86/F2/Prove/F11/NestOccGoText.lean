import ConLecheX86.F2.Prove.F11.NestOccGo
import ConLecheX86.F2.Prove.F11.NestOccCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9.LpsHas (lpsHasC Untouched)

namespace ConLecheX86.F2.Prove.F11

variable [XHost]

theorem ib_nest_occ_go_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_occ k)
    (hlps : ConLecheX86.Prove.F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has")) (n : Nat) :
    (ConLecheX86.F2.Prove.F11.NestOccGo.noccGoC n).Meets 0 (Kraken.Labels.label! "ib_nest_occ_go") :=
  ConLecheX86.F2.Prove.F11.NestOccGo.noccGo_meets (ConLecheX86.F2.Prove.F11.NestOccCode.code_eq_text ▸ hk) hlps n

end ConLecheX86.F2.Prove.F11
