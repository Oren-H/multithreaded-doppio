import ConLecheX86.FlushCone.Prove.Cap16.PartRehash

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link ConLecheX86.Link.Kept

namespace ConLecheX86.Prove.Cap16

/-- The store cut to `[1, i)`, the scan's partial store (top and capacity as they were: the text writes
neither `S_ARENA_TOP` nor `S_ARENA_LIMIT`). -/
def cutTo (st : Store) (i : Nat) : Store := st.restrict (fun h => decide (h < i)) i st.cap

/-! ## Counting the nodes of one kind -/

/-- The cut store's top is the cut handle. -/
theorem cutTo_top (st : Store) (i : Nat) : (cutTo st i).top = i := rfl

/-- The nodes of the cut, as `node?`. -/
theorem cutTo_node? (st : Store) (i : Nat) (q : Handle) :
    (cutTo st i).node? q = if (q : Nat) < i then st.node? q else none := by
  unfold cutTo
  rw [ConLecheX86.Link.restrict_node?]
  by_cases hq : (q : Nat) < i <;> simp [hq]

/-- A node of the cut is a node of the store, with its entry. -/
theorem cut_entry {st : Store} {P : Nat} {q : Handle} {v : Node}
    (hv : (cutTo st P).node? q = some v) : ∃ e, st.nodes[q]? = some e ∧ e.node = v := by
  rw [cutTo_node?] at hv
  by_cases hlt : (q : Nat) < P
  · rw [if_pos hlt] at hv
    unfold ConLecheX86.Model.Store.node? at hv
    cases hq : st.nodes[q]? with
    | none => rw [hq] at hv; simp at hv
    | some e => exact ⟨e, rfl, by rw [hq] at hv; simpa using hv⟩
  · rw [if_neg hlt] at hv; simp at hv

/-- A node below the narrower cut is a node of it. -/
theorem cut_narrow {st : Store} {P P' : Nat} {q : Handle} {v : Node} (hq : (q : Nat) < P)
    (hv : (cutTo st P').node? q = some v) : (cutTo st P).node? q = some v := by
  rw [cutTo_node?, if_pos hq]
  rw [cutTo_node?] at hv
  by_cases hlt : (q : Nat) < P'
  · rwa [if_pos hlt] at hv
  · rw [if_neg hlt] at hv; simp at hv

/-- One handle more. -/
theorem nodeCount_succ (st : Store) (P : Nat) (p : Node → Bool) :
    nodeCount st (P + 1) p =
      nodeCount st P p + (if (match st.node? P with | some v => p v | none => false) = true then 1 else 0) := by
  unfold nodeCount
  rw [List.range_succ, List.countP_append]
  simp only [List.countP_cons, List.countP_nil, Nat.zero_add]
  first
    | rfl
    | (congr 1 <;> first | rfl | exact Subsingleton.elim _ _)
    | simp

end ConLecheX86.Prove.Cap16
