import ConLecheX86Text.Version29
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.AllF5Of
import ConLecheX86.F2.Compose.F5
import ConLecheX86.F2.Compose.F8
import ConLecheX86.F2.Prove.F5c.ILPGoMeets
import ConLecheX86.F2.Prove.F5c.CtFacts
import ConLecheX86.F2.Compose.Closed.C3ClosedDis

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.CtCalleesC3Dis

theorem allF5_of_c3_holds (ro : Program) (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Compose.AllF5 ConLecheX86.Text.Version29.code ro V :=
  ConLecheX86.F2.Compose.allF5_of_c3 ro V @ConLecheX86.F2.Prove.F5c.ILPGo.inst_lparams_meets
    ConLecheX86.F2.Prove.F5c.CtAt.Facts.ilp_res

end ConLecheX86.F2.Compose.Supply.CtCalleesC3Dis
