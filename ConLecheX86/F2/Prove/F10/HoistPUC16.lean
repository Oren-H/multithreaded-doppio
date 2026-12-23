import ConLecheX86.Prove.F10.HoistPUC16
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Tag2

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F10.HoistC16

private theorem viewE_entry {st : Store} {e : Handle} {v : NodeE} (hv : st.viewE? e = some v) :
    ∃ ent, st.nodes[e]? = some ent ∧ ent.node = .e v := by
  simp only [Store.viewE?, Store.node?] at hv
  cases h : st.nodes[e]? with
  | none => simp [h] at hv
  | some ent =>
    rw [h] at hv
    refine ⟨ent, rfl, ?_⟩
    revert hv
    simp only [Option.map_some]
    generalize ent.node = nd
    cases nd <;> simp

/-- A live expression node in the arena units: below the arena's length (3 units; 6 for a node that is not
12 bytes; 8 for a constant, a let and a projection) and `2^32`, its tag byte, its fields (`FieldsOK2`). -/
theorem arena_node {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {e : Handle} {v : NodeE}
    (hv : st.viewE? e = some v) :
    e + 3 ≤ img.us.length ∧
      (tagOf (.e v) ≠ 5 ∧ tagOf (.e v) ≠ 6 ∧ tagOf (.e v) ≠ 7 → e + 6 ≤ img.us.length) ∧
      (tagOf (.e v) = 4 ∨ tagOf (.e v) = 8 ∨ tagOf (.e v) = 11 → e + 8 ≤ img.us.length) ∧ e < 2 ^ 32 ∧
      (img.us.getD e 0).toNat % 256 = tagOf (.e v) ∧ FieldsOK2 img.us e (.e v) := by
  obtain ⟨ent, hent, hnode⟩ := viewE_entry hv
  have hspan := hok.wf2.span e ent hent
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have hlen := hok.arena.len
  have htag := hok.arena.tag_byte hent
  have hfld := (hok.arena.node e ent hent).2
  rw [hnode] at hspan htag hfld
  have hu3 : 3 ≤ (Node.e v).units := by
    cases v <;> simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] <;> (try split) <;> (try split) <;> omega
  have hu6 : tagOf (.e v) ≠ 5 ∧ tagOf (.e v) ≠ 6 ∧ tagOf (.e v) ≠ 7 → 6 ≤ (Node.e v).units := by
    intro ht
    cases v <;> simp only [tagOf, Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;> (try split) <;>
      (try split) <;> omega
  have hu8 : tagOf (.e v) = 4 ∨ tagOf (.e v) = 8 ∨ tagOf (.e v) = 11 → 8 ≤ (Node.e v).units := by
    intro ht
    cases v <;> simp only [tagOf, Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;> (try split) <;>
      (try split) <;> omega
  have hle : st.top ≤ img.us.length := Nat.le_trans htop (Nat.le_of_eq hlen.symm)
  have hs : e + (Node.e v).units ≤ img.us.length := Nat.le_trans hspan.2 hle
  refine ⟨Nat.le_trans (Nat.add_le_add_left hu3 e) hs,
    fun ht => Nat.le_trans (Nat.add_le_add_left (hu6 ht) e) hs,
    fun ht => Nat.le_trans (Nat.add_le_add_left (hu8 ht) e) hs, ?_, htag, hfld⟩
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Node.units_pos _)) hspan.2)
    (Nat.le_trans htop hcap)

end ConLecheX86.F2.Prove.F10.HoistC16
