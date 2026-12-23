import ConLecheX86.Prove.F11.DabsSpec
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.M3a.RedBase
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.Prove.F11.WalkArena

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F11.TargetAbs

open ConLecheX86.Prove.F11

variable {names : List Handle} {lvls : Handle} {holes : List Handle}

/-- The two children of a constant are below it. -/
theorem const_kids_lt {st : Store} (hwf : st.WF) {e nm us : Handle} (hv : st.viewE? e = some (.const nm us)) :
    nm < e ∧ us < e := by
  have hd := decodeE_isSome_of_view hwf hv
  rw [Store.decodeE.eq_def] at hd
  simp only [hv] at hd
  obtain ⟨h1, h2⟩ := (opt2_isSome_iff _ _ _).1 hd
  unfold below at h1 h2
  constructor
  · by_cases hc : nm < e
    · exact hc
    · simp [hc] at h1
  · by_cases hc : us < e
    · exact hc
    · simp [hc] at h2

/-! ## The const arm's value from the text's names loop -/

end ConLecheX86.Prove.F11.TargetAbs
