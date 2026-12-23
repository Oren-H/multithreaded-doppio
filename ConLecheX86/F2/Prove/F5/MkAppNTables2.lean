import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.M2.ResOK
import ConLecheX86.F2.Model2.RepairResOK

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.View

theorem storeStepR_intern2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hg : v.chunk2 = false) (hi : st.intern2 v = some (h, st')) : StoreStepR st st' :=
  storeStepR_of_grows hwf (ConLecheX86.Link.intern2_spec hwf hk hi).1
    (ConLecheX86.Link.Kept.intern_growsF2 hwf hk hi)

end ConLecheX86.Prove.View
