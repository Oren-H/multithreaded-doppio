import ConLecheX86.F2.Flush.TiledS2Flush

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link

namespace ConLecheX86.Model.Store

theorem restrict_WF2 {st : Store} (hwf : st.WF2) {K : Handle → Bool} (hcl : st.ChildClosed K)
    {t c : Nat} (ht2 : 2 ≤ t) (htc : t ≤ c) (hc : c ≤ 2 ^ 32)
    (hend : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → K h = true →
      h + ent.node.units ≤ t) :
    (st.restrict K t c).WF2 := by
  have hon : ∀ {h : Handle} {ent : Entry}, (st.restrict K t c).nodes[h]? = some ent →
      K h = true ∧ st.nodes[h]? = some ent := by
    intro h ent he
    rw [restrict_nodes] at he
    split at he
    · rename_i hK; exact ⟨hK, he⟩
    · cases he
  have W := restrict_WF hwf.toWF hcl (t := t) (c := c) (by omega) htc hc (fun h ent he hK => by
    have h1 := hend h ent he hK
    have h3 := Node.words_le_units ent.node
    simp only [Handle] at *
    omega)
  exact
    { top_two := ht2
      top_le := htc
      cap_le := hc
      span := fun h ent he => by
        obtain ⟨hK, he⟩ := hon he
        exact ⟨(hwf.span h ent he).1, hend h ent he hK⟩
      apart := fun h₁ e₁ h₂ e₂ he₁ he₂ hlt => hwf.apart h₁ e₁ h₂ e₂ (hon he₁).2 (hon he₂).2 hlt
      parity := fun h ent he hs => hwf.parity h ent (hon he).2 hs
      decodes := W.decodes
      fits := W.fits
      hdr := W.hdr
      index := W.index }

theorem restrict_lt_WF2 {st : Store} (hwf : st.WF2) {b t c : Nat}
    (hb : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → h < b → h + ent.node.units ≤ b)
    (hbt : b ≤ t) (ht2 : 2 ≤ t) (htc : t ≤ c) (hc : c ≤ 2 ^ 32) :
    (st.restrict (fun h => decide (h < b)) t c).WF2 :=
  restrict_WF2 hwf (childClosed_lt hwf.toWF b) ht2 htc hc (fun h ent he hK => by
    exact Nat.le_trans (hb h ent he (by simpa using hK)) hbt)

theorem retop_WF2 {st : Store} (hwf : st.WF2) {t c : Nat} (ht : st.top ≤ t) (htc : t ≤ c)
    (hc : c ≤ 2 ^ 32) : (st.restrict (fun h => decide (h < st.top)) t c).WF2 :=
  restrict_lt_WF2 hwf (fun h ent he _ => (hwf.span h ent he).2) ht
    (Nat.le_trans hwf.top_two ht) htc hc

end ConLecheX86.Model.Store
