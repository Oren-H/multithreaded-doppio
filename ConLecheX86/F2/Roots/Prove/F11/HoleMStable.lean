import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.Prove.F11.HoleMStable

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F11.Rfv.HoleM

open ConLecheX86.Prove.F11.Rfv.HoleM (Gr)

/-- A hit of `intern2` that returns its own store: the index has the node (the add arm raises the top). -/
theorem intern2_self_index {st : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st)) :
    st.index[v]? = some h := by
  rcases intern2_cases hi with ⟨hx, -⟩ | ⟨-, -, -, rfl, he⟩
  · exact hx
  · have e := congrArg Store.top he
    have := Node.units_pos v
    have := top_le_place st.top v
    simp only [addNode2] at e
    omega

/-- `Rfv.HoleM.intern_gr` at `intern2`. -/
theorem intern_gr {s s1 : Store} {v : Node} {r : Handle} (h : s.intern2 v = some (r, s1)) : Gr s s1 := by
  rcases intern2_cases h with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact Or.inl rfl
  · right; have := Node.units_pos v; have := top_le_place s.top v; simp only [addNode2]; omega

/-- `Rfv.HoleM.intern_st` at `intern2`. Its image at `internC2` is FALSE: a chunk node found in
`s` (even top) is found in a larger `s2` with an odd top too, and `internC2` then returns `s2.padTop2 v`, not `s2`. -/
theorem intern_st {s s2 : Store} {v : Node} {r : Handle} (hw : s.WF) (h : s.intern2 v = some (r, s))
    (hx : Ext s s2) (hw2 : s2.WF) : s2.intern2 v = some (r, s2) := by
  have hn : s.node? r = some v := (hw.index v r).mp (intern2_self_index h)
  have hidx : s2.index[v]? = some r := (hw2.index v r).mpr (hx.node? hn)
  unfold Store.intern2; rw [hidx]

end ConLecheX86.F2.Prove.F11.Rfv.HoleM
