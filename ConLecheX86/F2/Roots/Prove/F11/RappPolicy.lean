import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F11.Replace

/-- `Replace.internAny_found` at `intern2`. Its image at `internC2` is FALSE (a found chunk node, odd top: the store
comes back padded). -/
theorem internAny_found {st st2 : Store} {v : Node} {r : Handle} (h2 : st2.WF) (hx : Ext st st2)
    (hn : st.node? r = some v) : st2.intern2 v = some (r, st2) := by
  have hidx : st2.index[v]? = some r := (h2.index v r).mpr (hx.node? hn)
  unfold Store.intern2
  rw [hidx]

/-- `Replace.internAny_node` at `intern2`. -/
theorem internAny_node {st st' : Store} {v : Node} {r : Handle} (hwf : st.WF)
    (hi : st.intern2 v = some (r, st')) : st'.node? r = some v := by
  rcases intern2_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact (hwf.index _ r).mp hidx
  · exact addNode2_node_place _ _

end ConLecheX86.F2.Prove.F11.Replace
