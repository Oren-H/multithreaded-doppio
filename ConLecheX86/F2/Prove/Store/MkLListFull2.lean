import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Store.MkLListMeets2
import ConLecheX86.Hand.Prove.Store.GenVarLsProof

open Kraken.X64

open X86WP X86WP.Mech
open ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLList

variable [XHost]

/-- **`st_mk_llist` meets `mkLListC`** when its text and the text of `st_gen_var_ls` are placed in the host
program. -/
theorem st_mk_llist_meets_full_f2 {k kv : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_llist k)
    (hkv : XInfixAt ConLecheX86.Text.Version14.fn.st_gen_var_ls kv) :
    mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist") :=
  st_mk_llist_meets_f2 hk (ConLecheX86.Hand.Prove.Store.GenVarLs.st_gen_var_ls_meets hkv)

end ConLecheX86.F2.Prove.Store.MkLList
