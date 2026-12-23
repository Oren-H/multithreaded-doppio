import ConLecheX86.F2.Store.FixLemmas2
import ConLecheX86.F2.Store.GenHit2

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

variable {st : Store}

/-- An occupied slot, second form: a live T_GEN node at a handle in
`[2, 2^32)`, its footprint of `v.units = 2 * words` units inside `[2, top)`, the slot's low half its `hash32`. -/
theorem GenOKx.occupied2 {t : GenImg} (hg : GenOKx st t) (hwf : st.WF2) {i : Nat} (hi : i < t.n)
    (hs : t.slot i ≠ 0#64) :
    ∃ v, st.node? (t.hdl i) = some v ∧ inGen v = true ∧ 2 ≤ t.hdl i ∧ t.hdl i < 2 ^ 32 ∧
      t.hdl i + v.units ≤ st.top ∧ v.units = 2 * v.words ∧ (t.slot i).toNat % 2 ^ 32 = hash32 v := by
  obtain ⟨v, hv, hin, hsw⟩ := hg.sound i hi hs
  have hb := handle_bounds hwf.toWF hv
  have hsp := gen_span_units2 hwf hv hin
  have hu := gen_units2 hin
  simp only [Handle] at hb hsp
  refine ⟨v, hv, hin, hsp.1, hb.2, by rw [hu]; exact hsp.2, hu, ?_⟩
  rw [hsw]
  exact slotWord_low hb.2

end ConLecheX86.Prove.Store
