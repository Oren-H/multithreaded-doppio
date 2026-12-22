module

public import ConLecheX86.M1.LinkIntern

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-- The handle of a node that reads as a string carries no mark. -/
theorem lt_mark_of_decodeS {st : Store} (hwf : st.WF) {sh : Handle} {x : String} (hs : st.decodeS sh = some x) :
    sh < byteMark := by
  obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp (isSome_nodes_of_decodeS (c := sh) (by rw [hs]; rfl))
  exact Nat.lt_of_lt_of_le (hwf.lt_top he) (Nat.le_trans hwf.top_le hwf.cap_le)

theorem kidsOK_strLit {st : Store} (hwf : st.WF) {sh : Handle} {x : String} (hs : st.decodeS sh = some x) :
    st.KidsOK (.e (.strLit sh)) := by
  simp only [KidsOK, lt_mark_of_decodeS hwf hs, ↓reduceIte, hs, Option.isSome_some]

theorem kidsOK_byteLit {st : Store} {bh : Handle} {b : ByteArray} (hb : st.decodeB bh = some b) :
    st.KidsOK (.e (.strLit (bh + byteMark))) := by
  have hm : ¬ bh + byteMark < byteMark := Nat.not_lt.2 (Nat.le_add_left ..)
  simp only [KidsOK, hm, ↓reduceIte, Nat.add_sub_cancel, hb, Option.isSome_some]

theorem kidsOK_bytes (st : Store) (b : ByteArray) : st.KidsOK (bytesNode b) := by
  rcases bytesNode_cases b with ⟨s, -, h⟩ | ⟨-, h⟩ <;> rw [h] <;> trivial

theorem decodeE_strLit_node {st st' : Store} (hwf : st.WF) (hX : Ext st st') (hwf' : st'.WF) {sh h : Handle}
    {x : String} (hs : st.decodeS sh = some x) (hN : st'.node? h = some (.e (.strLit sh))) :
    st'.decodeE h = some (.lit (.strVal x)) := by
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]
  simp only [lt_mark_of_decodeS hwf hs, ↓reduceIte, decodeS_ext hX hs, Option.map_some]

theorem decodeE_byteLit_node {st st' : Store} (hX : Ext st st') (hwf' : st'.WF) {bh h : Handle} {b : ByteArray}
    (hb : st.decodeB bh = some b) (hN : st'.node? h = some (.e (.strLit (bh + byteMark)))) :
    st'.decodeE h = some (.lit (.byteArrayVal b)) := by
  have hm : ¬ bh + byteMark < byteMark := Nat.not_lt.2 (Nat.le_add_left ..)
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]
  simp only [hm, ↓reduceIte, Nat.add_sub_cancel, decodeB_ext hX hb, Option.map_some]

end ConLecheX86.Link
