import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Store.MkBVar2Text

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

variable [XHost]

theorem st_mk_bvar_closed {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k) :
    ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar") :=
  ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 hk

end ConLecheX86.F2.Compose.Closed
