import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.Store.MkLListCode2
import ConLecheX86.F2.Prove.Store.MkLListRW2
import ConLecheX86.F2.Prove.Store.MkLListRO2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLList

variable [XHost]

omit [XHost] in
theorem code_eq_text : ConLecheX86.F2.Prove.Store.MkLList.code = ConLecheX86.Text.Version37.fn.st_mk_llist := by rfl

/-- `st_mk_llist` meets `mkLListC` at every placement of its text, from the blocks' read-only contract `hR`. -/
theorem st_mk_llist_meets_f2_of
    (hR : ∀ {k : Nat}, XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k →
      ConLecheX86.F2.Prove.Store.MkLListRO.mkLListCR.Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_llist k) :
    mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist") :=
  ConLecheX86.F2.Prove.Store.MkLListIn.mkLListC_of_CR (hR (code_eq_text ▸ hk))

/-- **`st_mk_llist` meets `mkLListC`.** The code the reader reads from the text of `st_mk_llist`, placed anywhere
in any host program, meets `mkLListC`. -/
theorem st_mk_llist_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_llist k) :
    mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist") :=
  st_mk_llist_meets_f2_of (fun hk => ConLecheX86.F2.Prove.Store.MkLListRO.mkLListR_meets_code hk) hk

end ConLecheX86.F2.Prove.Store.MkLList
