import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Store.MkLamText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

variable [XHost]

theorem st_mk_lam_closed {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_lam k) :
    ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam") :=
  ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets hk

end ConLecheX86.F2.Compose.Closed
