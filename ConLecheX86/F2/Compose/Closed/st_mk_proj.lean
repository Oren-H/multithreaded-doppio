import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Store.MkProj2Text

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

variable [XHost]

theorem st_mk_proj_closed {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_proj k) :
    ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj") :=
  ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hk

end ConLecheX86.F2.Compose.Closed
