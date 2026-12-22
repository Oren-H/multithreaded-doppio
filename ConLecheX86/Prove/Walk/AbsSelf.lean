import ConLecheX86.Prove.Walk.AbsModel
import ConLecheX86.M3a.AbstractLink

namespace ConLecheX86.Prove.Walk

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

/-- The model cuts wherever the header's F_FVAR test cuts. -/
theorem absCut_of_fvCut {st : Store} {d : Nat} {h : Handle} (hc : fvCut st h = true) : absCut st d h = true := by
  simp only [absCut, hc, Bool.true_or]

end ConLecheX86.Prove.Walk
