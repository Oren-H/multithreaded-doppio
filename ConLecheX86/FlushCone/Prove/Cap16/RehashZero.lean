import ConLecheX86.Prove.Env.Halves
import ConLecheX86.Prove.Cap16.ZeroSide.Words
import ConLecheX86.FlushCone.Prove.Cap16.PartRehash

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16

/-- `2 ^ lg = 16 c` with `c ≥ 1` once `4 ≤ lg`. -/
theorem two_pow_sixteen : ∀ {lg : Nat}, 4 ≤ lg → ∃ c, 1 ≤ c ∧ 2 ^ lg = 16 * c
  | 0, h | 1, h | 2, h | 3, h => by omega
  | 4, _ => ⟨1, by omega, rfl⟩
  | (n + 5), _ => by
    obtain ⟨c, hc1, hc⟩ := two_pow_sixteen (lg := n + 4) (by omega)
    exact ⟨2 * c, by omega, by rw [Nat.pow_succ, hc]; omega⟩

/-- `2 ^ lg = 8 c` with `c ≥ 1` once `3 ≤ lg`. -/
theorem two_pow_eight : ∀ {lg : Nat}, 3 ≤ lg → ∃ c, 1 ≤ c ∧ 2 ^ lg = 8 * c
  | 0, h | 1, h | 2, h => by omega
  | 3, _ => ⟨1, by omega, rfl⟩
  | (n + 4), _ => by
    obtain ⟨c, hc1, hc⟩ := two_pow_eight (lg := n + 3) (by omega)
    exact ⟨2 * c, by omega, by rw [Nat.pow_succ, hc]; omega⟩

/-- **A hot table's cells are a word list**: the same assertion at the same address, so the pre of
`cap_zero_words` is reached by a rewrite and not by a new memory fact. -/
theorem hot_cells_as_words (a : BitVec 64) (vs : List (BitVec 32)) (h : vs.length % 2 = 0) :
    (a ↦₃₂* vs) = (a ↦₆₄* join32 vs) := by
  rw [words_halves, halves_join vs h]

/-- `halves` of a list of zero words is a list of zero cells. -/
theorem halves_replicate_zero (k : Nat) :
    halves (List.replicate k 0#64) = List.replicate (2 * k) 0#32 := by
  have h0 : (0#64 : BitVec 64).extractLsb' 0 32 = 0#32 := by decide
  have h32 : (0#64 : BitVec 64).extractLsb' 32 32 = 0#32 := by decide
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    simp only [List.replicate_succ, halves, h0, h32, ih, hk]

/-- **The call's post, back as cells**: after `cap_zero_words` the table's `2 k` cells are all zero. -/
theorem zero_words_as_cells (a : BitVec 64) (k : Nat) :
    (a ↦₆₄* List.replicate k 0#64) = (a ↦₃₂* List.replicate (2 * k) 0#32) := by
  rw [words_halves, halves_replicate_zero]

/-- **A hot table's word count is `8 m` with `m ≥ 1`**, which is `zwC.args`' second clause: `2 ^ lg` cells with
`4 ≤ lg` pair into `2 ^ lg / 2` words, and `16 ∣ 2 ^ lg`. -/
theorem hot_words_len {lg : Nat} (vs : List (BitVec 32)) (hlen : vs.length = 2 ^ lg) (hlg : 4 ≤ lg) :
    ∃ m : Nat, 1 ≤ m ∧ (join32 vs).length = 8 * m := by
  obtain ⟨c, hc1, hc⟩ := two_pow_sixteen hlg
  have he : vs.length % 2 = 0 := by omega
  exact ⟨c, hc1, by rw [length_join32 vs he]; omega⟩

/-- **T_GEN's word count is `8 m` with `m ≥ 1`**: its slots are already 64-bit, so there is no pairing - this is
what `ZeroOK`'s `3 ≤ lg` is for. -/
theorem gen_words_len {lg : Nat} (vs : List (BitVec 64)) (hlen : vs.length = 2 ^ lg) (hlg : 3 ≤ lg) :
    ∃ m : Nat, 1 ≤ m ∧ vs.length = 8 * m := by
  obtain ⟨c, hc1, hc⟩ := two_pow_eight hlg
  exact ⟨c, hc1, by omega⟩

end ConLecheX86.Prove.Cap16
