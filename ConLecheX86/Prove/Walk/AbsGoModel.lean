import ConLecheX86.Prove.Walk.AbsModel
import ConLecheX86.Prove.Walk.AbsSelf
import ConLecheX86.Prove.Store.Views
import ConLecheX86.M1.LinkInternAux

open Kraken.X64

namespace ConLecheX86.Prove.Walk.AbsGo

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.Walk

/-- A viewed node's children lie below it. -/
theorem kids_lt {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    ∀ k ∈ (Node.e v).kids, k < h :=
  hwf.kids_lt (node?_of_viewE hv)

end ConLecheX86.Prove.Walk.AbsGo
