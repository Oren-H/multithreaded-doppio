module

public import ConLecheX86.M1.Link
public import ConLecheX86.M1.LinkLit

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-- **A decoded literal node over bytes** is a string literal (word 1 below `byteMark`) or a byte array literal over
the bytes of its child. -/
theorem decodeE_lit_of_view {st : Store} {h w : Handle} {E : Expr}
    (hv : st.viewE? h = some (.strLit w)) (hd : st.decodeE h = some E) :
    (w < byteMark ∧ ∃ s, E = .lit (.strVal s) ∧ st.decodeS w = some s) ∨
      (¬ w < byteMark ∧ ∃ b, E = .lit (.byteArrayVal b) ∧ st.decodeB (w - byteMark) = some b) := by
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  by_cases hw : w < byteMark
  · rw [ite_eq_left hw] at hd
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hd
    exact .inl ⟨hw, s, rfl, (below_eq_some.mp hs).2⟩
  · rw [ite_eq_right hw] at hd
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hd
    exact .inr ⟨hw, s, rfl, (below_eq_some.mp hs).2⟩

/-- The view of a decoded string literal, with its word below `byteMark`. -/
theorem view_of_decodeE_strVal {st : Store} {h : Handle} {s : String}
    (hd : st.decodeE h = some (.lit (.strVal s))) :
    ∃ w, st.viewE? h = some (.strLit w) ∧ w < byteMark ∧ st.decodeS w = some s := by
  obtain ⟨w, hv, -, hs⟩ := decodeE_strLit_inv hd
  exact ⟨w, hv, decodeE_strLit_lt hd hv, hs⟩

/-- The view of a decoded byte array literal, with its word at least `byteMark`. -/
theorem view_of_decodeE_byteArrayVal {st : Store} {h : Handle} {b : ByteArray}
    (hd : st.decodeE h = some (.lit (.byteArrayVal b))) :
    ∃ w, st.viewE? h = some (.strLit w) ∧ ¬ w < byteMark ∧ st.decodeB (w - byteMark) = some b := by
  obtain ⟨w, hv, hw, -, hb⟩ := decodeE_byteLit_inv hd
  exact ⟨w, hv, Nat.not_lt.2 hw, by rw [← litKid_of_le hw]; exact hb⟩

end ConLecheX86.Link
