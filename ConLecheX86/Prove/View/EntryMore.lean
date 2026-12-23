import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.View.RBits

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open ConLecheX86.Link ConLecheX86.Link.Kept

namespace ConLecheX86.Prove.View

/-- **No declaration means nothing is found**: with every name word zero, `EnvT.findH` answers `none`, so the
literal basis is `false` on every nonempty list of well-known names. -/
theorem foundBaseWk_eq_false {st : Store} {fe : EnvV} {ks : List WkN}
    (hdecl : ∀ h, st.declOf h = 0) (hne : ks ≠ []) : foundBaseWk st fe ks = false := by
  cases ks with
  | nil => exact absurd rfl hne
  | cons a as =>
    unfold foundBaseWk
    simp only [List.all_cons, Bool.and_eq_false_iff]
    left
    unfold EnvT.findH
    rw [hdecl (fe.wk.get a)]
    rfl

/-- **`KeptMore.lit` at the entry**: no declaration, every literal flag clear, and a word whose low byte is zero. -/
theorem lit_entry {st : Store} {fe : EnvV} {lr : BitVec 64} (hdecl : ∀ h, st.declOf h = 0)
    (hnat : st.natRes = false) (hstr : st.strRes = (false, false)) (hlr : lr.toNat % 2 ^ 8 = 0) :
    LitBasisWk st fe lr ∧ LitResOK st lr := by
  have hb : ∀ i, i < 3 → lr.getLsbD i = false := by
    intro i hi
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
    rcases i with _ | _ | _ | i <;> omega
  have h0 := hb 0 (by decide)
  have h1 := hb 1 (by decide)
  have h2 := hb 2 (by decide)
  have hf : ∀ {ks : List WkN}, ks ≠ [] → foundBaseWk st fe ks = false := foundBaseWk_eq_false hdecl
  refine ⟨?_, (litResOK_iff st lr).mpr ⟨by rw [h0, hnat], by rw [h1, h2, hstr]⟩⟩
  unfold LitBasisWk
  rw [h0, h1, h2, hf (by simp [natWk]), hf (by simp [natWk]), hf (by simp [natWk])]
  exact ⟨rfl, rfl⟩

end ConLecheX86.Prove.View
