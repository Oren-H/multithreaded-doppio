import ConLecheX86.M1.LinkInternAux

namespace ConLecheX86.Prove.Lib.ConstLsLen

open ConLecheX86.Model ConLecheX86.Link

/-- The level list of a constant node of a well-formed store has a view. -/
theorem viewLs_of_const {st : Store} (hwf : st.WF) {h n us : Handle}
    (hv : st.viewE? h = some (.const n us)) : ∃ hs, st.viewLs? us = some hs := by
  have hd := decodeE_isSome_of_view hwf hv
  rw [decodeE_of_view hwf hv] at hd
  dsimp only at hd
  rw [opt2_isSome, Bool.and_eq_true] at hd
  obtain ⟨US, hUS⟩ := Option.isSome_iff_exists.mp hd.2
  obtain ⟨hs, hvs, -, -⟩ := decodeLs_inv hUS
  exact ⟨hs, hvs⟩

/-- The conjunct of m5's `ncSig.regs`: a constant node of a well-formed store has a level-list length. -/
theorem lsLen_of_const {st : Store} (hwf : st.WF) {h n us : Handle}
    (hv : st.viewE? h = some (.const n us)) : (st.lsLen? us).isSome := by
  obtain ⟨hs, hvs⟩ := viewLs_of_const hwf hv
  show ((st.viewLs? us).map List.length).isSome
  rw [hvs]; rfl

end ConLecheX86.Prove.Lib.ConstLsLen
