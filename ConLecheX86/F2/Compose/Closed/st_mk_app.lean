import ConLecheX86Text.Version29
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Store.MkApp2Text

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Mech

namespace ConLecheX86.F2.Compose.Closed

variable [XHost]

theorem st_mk_app_closed [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.st_mk_app k) :
    ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app") :=
  ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hk

end ConLecheX86.F2.Compose.Closed
