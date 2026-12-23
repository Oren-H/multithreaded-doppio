import ConLecheX86.F2.Prove.Lvl.LvlIntern

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Lvl.LvlC

/-- A hit of the find-first `intern2`: the index's handle, the store unchanged. -/
theorem intern2_of_index {st : Store} {v : Node} {h : Handle} (hf : st.index[v]? = some h) :
    st.intern2 v = some (h, st) := by
  unfold Store.intern2
  rw [hf]

/-- **`internLHF2` on a hit**: a level node in the index is interned to its
handle with the state unchanged. -/
theorem internLH_hit2 {v : NodeL} {s : RState} {h : Handle} (hf : s.store.index[Node.l v]? = some h) :
    internLHF2 v s = .ok (h, s) :=
  internLH_ok (intern2_of_index hf)

end ConLecheX86.F2.Prove.Lvl.LvlC
