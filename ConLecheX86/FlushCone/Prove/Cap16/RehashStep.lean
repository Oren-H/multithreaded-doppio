import ConLecheX86.FlushCone.Prove.Cap16.RehashWord

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16

variable [XHost]

omit [XHost] in
/-- The walk's own node is in the wider cut. -/
theorem cutTo_step_at {st : Store} {i sz : Nat} {ent : Entry} (hsz : 1 ≤ sz)
    (hP : st.nodes[i]? = some ent) : (cutTo st (i + sz)).nodes[i]? = some ent := by
  have hlt : i < i + sz := by omega
  simp [cutTo, ConLecheX86.Link.restrict_nodes, hlt, hP]

omit [XHost] in
/-- Below the walk's handle the two cuts have the same F_RES bits. -/
theorem cutTo_step_resBit_lt {st : Store} {i sz q : Nat} (h : q < i) :
    (cutTo st (i + sz)).resBit q = (cutTo st i).resBit q := by
  have h2 : q < i + sz := by omega
  simp [cutTo, ConLecheX86.Link.restrict_resBit, h, h2]

omit [XHost] in
/-- The F_RES bit of the walk's node is the store's. -/
theorem cutTo_step_resBit {st : Store} {i sz : Nat} (hsz : 1 ≤ sz) :
    (cutTo st (i + sz)).resBit i = st.resBit i := by
  have hlt : i < i + sz := by omega
  simp [cutTo, ConLecheX86.Link.restrict_resBit, hlt]

/-! ## The table views carry to a store with one node more -/

/-! ## The step of a node no table holds -/

end ConLecheX86.Prove.Cap16
