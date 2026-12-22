import ConLecheX86.M3c.Defeq
import ConLecheX86.M3b.Runs
import ConLecheX86.M1.LinkInternAux

open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link

namespace ConLecheX86.Prove.F7.RecEtaTele

variable {e : Bool} {k : KnotH} {fe : EnvV}

/-- A node the intern returns fits the machine's fields (found: by `WF.fits`; added: checked). -/
theorem intern_fits {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hi : st.intern v = some (h, st')) :
    v.fits = true := by
  rcases intern_cases hi with ⟨hidx, -⟩ | ⟨-, hf, -⟩
  · have hn := (hwf.index v h).mp hidx
    simp only [Store.node?, Option.map_eq_some_iff] at hn
    obtain ⟨ent, he, rfl⟩ := hn
    exact hwf.fits h ent he
  · exact hf

/-- An fvar the maker made has an index below `2^32`. -/
theorem mkFVar_idx {d dom fv : Nat} {σ σ' : RState} (hwf : σ.store.WF) (h : mkFVarH d dom σ = .ok (fv, σ')) :
    d < 2 ^ 32 := by
  unfold mkFVarH mkE at h
  obtain ⟨st', hi, -⟩ := liftW_ok.mp h
  have := intern_fits hwf hi
  simpa [Node.fits] using this

end ConLecheX86.Prove.F7.RecEtaTele
