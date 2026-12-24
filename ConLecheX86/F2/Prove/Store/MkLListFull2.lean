import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.Store.MkLListMeets2

open Kraken.X64

open X86WP X86WP.Mech
open ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLList

variable [XHost]

/-- **`st_mk_llist` meets `mkLListC`** when its text is placed in the host program. -/
theorem st_mk_llist_meets_full_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.st_mk_llist k) :
    mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist") :=
  st_mk_llist_meets_f2 hk

end ConLecheX86.F2.Prove.Store.MkLList
