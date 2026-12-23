import ConLecheX86.FlushCone.Cap16.PartRetopEntry
import ConLecheX86.F2.Flush.FlushWF2

open Kraken.X64

namespace ConLecheX86.F2.Prove.Cap16.RetopEntry

open ConLecheX86.Model (Store Handle)

export ConLecheX86.Prove.Cap16.RetopEntry (below z_empty_of_top z_empty_entry top_retop sb_top_entry)

theorem stok_entry {st : Store} (hwf : st.WF2) {t c : Nat} (ht : st.top ≤ t) (htc : t ≤ c)
    (hc : c ≤ 2 ^ 32) :
    ConLecheX86.Prove.F11.BelowKeep.StOK
      (st.restrict (ConLecheX86.Prove.Cap16.RetopEntry.below st) t c) :=
  ConLecheX86.Prove.F11.BelowKeep.StOK.of_WF (Store.retop_WF2 hwf ht htc hc).toWF

end ConLecheX86.F2.Prove.Cap16.RetopEntry
