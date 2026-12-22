import ConLecheX86.Prove.Walk.LiftGoFacts
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Store2

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.LiftGo

/-- **A viewed node's units in the image**: its header unit stands for it (with the store's header at `h`), its
fields are `FieldsOK2`, and it lies inside the arena in units (`h + units ≤ length`, `h < 2^32`). -/
theorem node_words {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) :
    (∃ res, HdrOK (hdrAt img.us h) (.e v) (st.hdrD h) res) ∧ FieldsOK2 img.us h (.e v) ∧
      h + (Node.e v).units ≤ img.us.length ∧ h < 2 ^ 32 := by
  have hn : st.node? h = some (.e v) := by
    unfold Store.viewE? at hv
    split at hv
    · rename_i w hw; cases hv; exact hw
    · cases hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  obtain ⟨hhdr, hf⟩ := hok.arena.node h ent hent
  have hd : st.hdrD h = ent.hdr := by
    simp only [Store.hdrD, Store.hdr?, hent, Option.map_some, Option.getD_some]
  have hspan := hok.wf2.span h ent hent
  have h2 := hok.wf2.top_le
  have h3 := hok.wf2.cap_le
  have h4 := hok.arena.len
  have h5 := Node.units_pos ent.node
  rw [hev] at hhdr hf hspan h5
  obtain ⟨-, hs⟩ := hspan
  refine ⟨⟨st.resBit h, by rw [hd]; exact hhdr⟩, hf, ?_, ?_⟩ <;> simp only [Handle] at hs h5 ⊢ <;> omega

/-- The text's range read is the header's `lbr` (D10: bits 16..31 of the header unit). -/
theorem range_half {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : fld (hdrAt img.us h) 16 16 = st.lbr h := by
  obtain ⟨⟨res, hh⟩, -⟩ := node_words hok hv
  exact hh.lbr

end ConLecheX86.F2.Prove.Walk.LiftGo
