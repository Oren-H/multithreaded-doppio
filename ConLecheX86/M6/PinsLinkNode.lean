import ConLecheX86.M6.PinsLink

namespace ConLecheX86.Link

open ConLecheX86.Model ConLecheX86.Model.Store

/-- **`InlineOK` is kept when `node?` agrees at its two handles.** Unlike `InlineOK.ext` this asks for no
store growth, no well-formedness and no closure: each of the two facts names a leaf, so each reads `node?` at
one handle. -/
theorem InlineOK.of_node? {st st' : Store} {a l : Handle}
    (ha : st'.node? a = st.node? a) (hl : st'.node? l = st.node? l) (hc : st'.ctx = st.ctx)
    (h : InlineOK st a l) : InlineOK st' a l where
  anon := decodeN_intro (v := .anonymous) (by
    have hv : st.viewN? a = some .anonymous := decodeN_inv h.anon
    unfold Store.viewN? at hv ⊢
    rw [ha]
    exact hv)
  lzero := decodeL_intro (v := .zero) (by
    have hv : st.viewL? l = some .zero := decodeL_inv h.lzero
    unfold Store.viewL? at hv ⊢
    rw [hl]
    exact hv)
  ctx := hc.trans h.ctx

end ConLecheX86.Link
