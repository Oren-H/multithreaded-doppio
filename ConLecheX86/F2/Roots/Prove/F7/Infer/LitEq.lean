import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.Prove.F7.Infer.LitEq

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F7.Infer.Body.LitEq

/-- `Infer.Body.LitEq.le_intern_hit` at `intern2`. Its image at `internC2` is FALSE: a string node at `h` in a store with an odd top takes the chunk arm and returns
`(h, st.padTop2 v)` with the top raised by one. -/
theorem le_intern_hit {st : Store} (hwf : st.WF) {v : Node} {h : Handle} (hn : st.node? h = some v) :
    st.intern2 v = some (h, st) := by
  have hix : st.index[v]? = some h := (hwf.index v h).mpr hn
  unfold Store.intern2; rw [hix]

end ConLecheX86.F2.Prove.F7.Infer.Body.LitEq
