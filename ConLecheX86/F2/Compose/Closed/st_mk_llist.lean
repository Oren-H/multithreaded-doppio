import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Store.MkLListFull2

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

theorem st_mk_llist_closed [XHost] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version26.fn.st_mk_llist k) :
    ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist") := by
  exact ConLecheX86.F2.Prove.Store.MkLList.st_mk_llist_meets_full_f2 hk

end ConLecheX86.F2.Compose.Closed
