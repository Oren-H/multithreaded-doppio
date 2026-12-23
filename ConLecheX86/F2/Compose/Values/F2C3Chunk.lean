import ConLecheX86Text.Version14
import ConLecheX86.Hand.Compose.Placed3.GenVarLs
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.Store.GenChunkMkFull2
import ConLecheX86.F2.Prove.Store.MkLListFull2

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Values.F2C3

theorem st_mk_llist_c3 {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ro] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_llist k) :
    ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist") :=
  (ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.Hand.Compose.Placed3.inf3_st_gen_var_ls).elim fun _ hv =>
    ConLecheX86.F2.Prove.Store.MkLList.st_mk_llist_meets_full_f2 hk hv

end ConLecheX86.F2.Compose.Values.F2C3
