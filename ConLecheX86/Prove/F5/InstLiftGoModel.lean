import ConLecheX86.Prove.F5.InstLiftModel
import ConLecheX86.Prove.F5.InstLiftC
import ConLecheX86.Prove.Store.Views
import ConLecheX86.M1.LinkInternAux

open Kraken.X64

namespace ConLecheX86.Prove.F5.InstLift

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.Walk

/-- A viewed node's children lie below it. -/
theorem il_kids_lt {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    ∀ k ∈ (Node.e v).kids, k < h :=
  hwf.kids_lt (node?_of_viewE hv)

/-- The value of a `bvar` past the cursor, read from the range cells: `vs[t] = cs[k - 1 - t]`. -/
theorem valsOf_get {cs : List (BitVec 32)} {t : Nat} (ht : t < (valsOf cs).size) :
    (valsOf cs)[t] = (cs[cs.length - 1 - t]'(by simp [valsOf] at ht; omega)).toNat := by
  simp only [valsOf, List.getElem_toArray, List.getElem_map, List.getElem_reverse]

theorem valsOf_size (cs : List (BitVec 32)) : (valsOf cs).size = cs.length := by
  simp [valsOf]

end ConLecheX86.Prove.F5.InstLift
