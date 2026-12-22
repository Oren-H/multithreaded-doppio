import ConLecheX86.M3a.InstRevLink

namespace ConLecheX86.Prove.Walk

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

/-! ## Store facts -/

/-- A handle that decodes has an entry. -/
theorem nodes_of_decodeE {a : Store} {h : Handle} {E : Expr} (hd : a.decodeE h = some E) :
    ∃ ent, a.nodes[h]? = some ent := by
  cases hn : a.nodes[h]? with
  | some ent => exact ⟨ent, rfl⟩
  | none =>
    exfalso
    have h0 : a.viewE? h = none := by simp [Store.viewE?, Store.node?, hn]
    rw [Store.decodeE, h0] at hd
    simp at hd

/-! ## The stability of the memo-free walk -/

/-! ## The slot predicate of T14 for `inst_rev` -/

end ConLecheX86.Prove.Walk
