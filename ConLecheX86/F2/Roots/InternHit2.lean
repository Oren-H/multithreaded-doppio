import ConLecheX86.F2.Store.Store2
import ConLecheX86.Prove.F9.PinsC.InternHit
import ConLecheX86.Prove.Env.QuotAt

open ConLecheX86.Model

namespace ConLecheX86.F2.Prove.F9.PinsC

theorem intern_hitN {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v) :
    st.intern2 v = some (h, st) := by
  unfold Store.intern2
  rw [(hwf.index v h).mpr hv]

end ConLecheX86.F2.Prove.F9.PinsC

namespace ConLecheX86.F2.Prove.Env.QuotAt

theorem intern_hit {st : Store} (hw : st.WF) {v : Node} {h : Handle} (hn : st.node? h = some v) :
    st.intern2 v = some (h, st) := by
  have hi : st.index[v]? = some h := (hw.index v h).2 hn
  unfold Store.intern2
  rw [hi]

end ConLecheX86.F2.Prove.Env.QuotAt
