import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.Prove.Store.StoreLemmas

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F5c.ILPGo.Sort

/-- `ILPGo.Sort.intern_lt32` at `intern2`. -/
theorem intern_lt32 {st st' : Store} {v : Node} {r : Handle} (_hwf : st.WF) (hwf' : st'.WF)
    (hi : st.intern2 v = some (r, st')) : r < 2 ^ 32 := by
  rcases intern2_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact (ConLecheX86.Prove.Store.handle_bounds hwf' ((hwf'.index v r).mp hidx)).2
  · exact (ConLecheX86.Prove.Store.handle_bounds hwf' (addNode2_node_place st v)).2

end ConLecheX86.F2.Prove.F5c.ILPGo.Sort
