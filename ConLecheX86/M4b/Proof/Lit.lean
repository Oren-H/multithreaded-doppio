module

public import ConLecheX86.M2.LitNode

@[expose] public section

namespace ConLecheX86.Link.Ind

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-- `l` is a literal that a node over bytes with word `w` can decode to. -/
def IsBytesLit (w : Handle) (l : Literal) : Prop :=
  (w < byteMark ∧ ∃ s, l = .strVal s) ∨ (¬ w < byteMark ∧ ∃ b, l = .byteArrayVal b)

/-- **A decoded node over bytes is a literal**, of the kind its word says. -/
theorem decodeE_bytesLit {st : Store} {h w : Handle} {e : Expr} (hv : st.viewE? h = some (.strLit w))
    (hd : st.decodeE h = some e) : ∃ l, IsBytesLit w l ∧ e = .lit l := by
  rcases decodeE_lit_of_view hv hd with ⟨hw, s, rfl, -⟩ | ⟨hw, b, rfl, -⟩
  · exact ⟨_, .inl ⟨hw, s, rfl⟩, rfl⟩
  · exact ⟨_, .inr ⟨hw, b, rfl⟩, rfl⟩

/-- The view of a decoded byte array literal. -/
theorem viewE_of_byteArrayVal {st : Store} {h : Handle} {b : ByteArray}
    (hd : st.decodeE h = some (.lit (.byteArrayVal b))) : ∃ w, st.viewE? h = some (.strLit w) := by
  obtain ⟨w, hv, -⟩ := view_of_decodeE_byteArrayVal hd
  exact ⟨w, hv⟩

end ConLecheX86.Link.Ind
