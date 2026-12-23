import ConLecheX86.Prove.F0.LayoutSpec
import ConLecheX86.M3k.Model

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout

namespace ConLecheX86.Prove.View

/-! ## Two facts of `Nat.log2` -/

/-- `m < 2^(k+1) → log2 m ≤ k`. -/
theorem log2_le_of_lt (k : Nat) : ∀ {m : Nat}, m < 2 ^ (k + 1) → Nat.log2 m ≤ k := by
  induction k with
  | zero =>
    intro m h
    have h2 : m < 2 := by simpa using h
    rw [Nat.log2_def]
    split <;> omega
  | succ k ih =>
    intro m h
    have hp : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 := by rw [Nat.pow_succ]
    rw [Nat.log2_def]
    split
    · have hd : m / 2 < 2 ^ (k + 1) := by omega
      have := ih hd
      omega
    · omega

/-- `2^k ≤ m → k ≤ log2 m`. -/
theorem le_log2_of_le (k : Nat) : ∀ {m : Nat}, 2 ^ k ≤ m → k ≤ Nat.log2 m := by
  induction k with
  | zero => intro m _; omega
  | succ k ih =>
    intro m h
    have hp : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
    have hk : 0 < 2 ^ k := Nat.two_pow_pos k
    have hm : 2 ≤ m := by omega
    have hd : 2 ^ k ≤ m / 2 := by omega
    rw [Nat.log2_def]
    split
    · have := ih hd
      omega
    · omega

/-- `log2 (2^k - 1) = k - 1` for `k ≥ 1`: the machine's `bsr` of a full mask. -/
theorem log2_pow_sub_one (k : Nat) (hk : 1 ≤ k) : Nat.log2 (2 ^ k - 1) = k - 1 := by
  have hpk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpk1 : 0 < 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
  have he : 2 ^ k = 2 ^ (k - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  have h1 : 2 ^ (k - 1) ≤ 2 ^ k - 1 := by omega
  have h2 : 2 ^ k - 1 < 2 ^ (k - 1 + 1) := by
    rw [show k - 1 + 1 = k from by omega]; omega
  have a := le_log2_of_le (k - 1) h1
  have b := log2_le_of_lt (k - 1) h2
  omega

/-! ## The two clamp forms agree -/

/-- The arithmetic heart: with the ceiling `mx` at or below the clamp's own log `j`, the text's inner floor and
the model's outer floor give the same number, for every `y`. -/
theorem clamp_log_eq {mn mx j y : Nat} (hmn : 1 ≤ mn) (hmnx : mn ≤ mx) (hmxj : mx ≤ j) :
    min (Nat.log2 (max (min y (2 ^ j)) (2 ^ mn) - 1) + 1) mx
      = max mn (min mx (if y ≤ 1 then 0 else Nat.log2 (y - 1) + 1)) := by
  have hmnj : 2 ^ mn ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
  have h2mn : 2 ≤ 2 ^ mn := by
    have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) hmn
    simpa using this
  have hmn1 : 2 ^ mn = 2 ^ (mn - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
  have hp1 : 0 < 2 ^ (mn - 1) := Nat.two_pow_pos (mn - 1)
  rcases Nat.le_total y (2 ^ mn) with h1 | h1
  · rw [show min y (2 ^ j) = y from by omega, show max y (2 ^ mn) = 2 ^ mn from by omega,
      log2_pow_sub_one mn hmn]
    split
    · omega
    · have hb : Nat.log2 (y - 1) ≤ mn - 1 := by
        refine log2_le_of_lt (mn - 1) ?_
        rw [show mn - 1 + 1 = mn from by omega]
        omega
      omega
  · rw [show max (min y (2 ^ j)) (2 ^ mn) = min y (2 ^ j) from by omega]
    split
    · omega
    · rcases Nat.lt_or_ge (2 ^ j) y with h3 | h3
      · rw [show min y (2 ^ j) = 2 ^ j from by omega, log2_pow_sub_one j (by omega)]
        have hlb : j ≤ Nat.log2 (y - 1) := le_log2_of_le j (by omega)
        omega
      · rw [show min y (2 ^ j) = y from by omega]
        have hlb : mn - 1 ≤ Nat.log2 (y - 1) := le_log2_of_le (mn - 1) (by omega)
        omega

/-- **The text's log is the model's clamp**, for every table whose ceiling fits under the input clamp. -/
theorem logOf_eq_clamp {d mn mx : Nat} (hmn : 1 ≤ mn) (hmnx : mn ≤ mx) (hd : d + mx ≤ 47) (inl : Nat) :
    logOf (xOf inl / 2 ^ d) mn mx = max mn (min mx (clog2 (inl >>> d))) := by
  have hdp : 0 < 2 ^ d := Nat.two_pow_pos d
  have hdvd : ∀ a b : Nat, min a b / 2 ^ d = min (a / 2 ^ d) (b / 2 ^ d) := by
    intro a b
    rcases Nat.le_total a b with h | h
    · have hab : a / 2 ^ d ≤ b / 2 ^ d := Nat.div_le_div_right h
      rw [show min a b = a from by omega]
      omega
    · have hab : b / 2 ^ d ≤ a / 2 ^ d := Nat.div_le_div_right h
      rw [show min a b = b from by omega]
      omega
  have hclamp : C_INLEN_CLAMP / 2 ^ d = 2 ^ (47 - d) := by
    rw [show C_INLEN_CLAMP = 2 ^ (47 - d) * 2 ^ d from by
      rw [← Nat.pow_add, show 47 - d + d = 47 from by omega]; rfl, Nat.mul_div_cancel _ hdp]
  rw [logOf, xOf, hdvd, hclamp, clog2, Nat.shiftRight_eq_div_pow]
  exact clamp_log_eq hmn hmnx (by omega)

/-! ## The three tables -/

end ConLecheX86.Prove.View
