import ConLecheX86.Prove.F0.LayoutFacts

open Kraken.X64

namespace ConLecheX86.Hand.Prove.F0.LogOf

open ConLecheX86.Prove.F0.Layout (logOf logOf_range)

/-- The unclamped part of the log is at least `mn`. -/
theorem clog_ge (y mn : Nat) (h1 : 1 ≤ mn) : mn ≤ Nat.log2 (max y (2 ^ mn) - 1) + 1 := by
  have h := (logOf_range y mn mn h1 (Nat.le_refl _)).1
  unfold logOf at h
  exact Nat.le_trans h (Nat.min_le_left _ _)

/-- **With the largest log at most the smallest, the log is the largest log**, for every `y`. -/
theorem logOf_of_le (y mn mx : Nat) (h1 : 1 ≤ mn) (h2 : mx ≤ mn) : logOf y mn mx = mx := by
  have h := clog_ge y mn h1
  unfold logOf
  exact Nat.min_eq_right (by omega)

/-- **The log is at least `min mn mx`.** -/
theorem logOf_ge_min (y mn mx : Nat) (h1 : 1 ≤ mn) : min mn mx ≤ logOf y mn mx := by
  have h := clog_ge y mn h1
  unfold logOf
  omega

/-- **The log is at most `mx`.** -/
theorem logOf_le (y mn mx : Nat) : logOf y mn mx ≤ mx := Nat.min_le_right _ _

end ConLecheX86.Hand.Prove.F0.LogOf
