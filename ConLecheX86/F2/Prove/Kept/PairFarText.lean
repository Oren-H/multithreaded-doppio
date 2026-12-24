import ConLecheX86.F2.Prove.Kept.PairFarOver
import ConLecheX86Text.Version29

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Kept.PairFar

theorem code_eq_text : ConLecheX86.Text.Version29.fn.pm_far = codeW ++ codeF ++ codeI ++ codeO := by rfl

variable [XHost]

/-- **`pm_far` at the text's placement.** -/
theorem pm_far_meets_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.pm_far k) : farC.Meets 32 (Kraken.Labels.label! "pm_far") := by
  rw [code_eq_text] at hk
  exact pm_far_code hk.append_left.append_left.append_right (pm_way_code hk.append_left.append_left.append_left)

/-- **`pm_over` at the text's placement.** -/
theorem pm_over_meets_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.pm_far k) : overC.Meets 64 (Kraken.Labels.label! "pm_over") := by
  rw [code_eq_text] at hk
  exact pm_over_code hk.append_right (pm_in_code hk.append_left.append_right (pm_way_code hk.append_left.append_left.append_left))

end ConLecheX86.F2.Prove.Kept.PairFar
