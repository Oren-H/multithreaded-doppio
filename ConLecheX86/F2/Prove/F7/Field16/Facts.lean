import ConLecheX86.F2.Prove.F7.ProjFieldCuts
import ConLecheX86.F2.Prove.F7.ProjFieldHead
import ConLecheX86.F2.Prove.F7.ProjFieldRun
import ConLecheX86.F2.Prove.F7.ProjFieldEntry
import ConLecheX86.F2.Models.Head.MaskUse

open X86WP X86WP.Heap
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ProjField16

/-! ## The differences -/

/-- One difference more: the OR is 0 where every pair is one node. -/
theorem or_sub (c a b : BitVec 32) : c ||| (a - b) = 0#32 ↔ c = 0#32 ∧ a = b := by
  rw [BitVec.or_eq_zero_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => by rw [h, BitVec.sub_self]⟩
  have := congrArg (· + b) h
  simpa [BitVec.sub_add_cancel] using this

/-! ## The two applications in one register -/

theorem tops_lo {r : BitVec 64} {a b : Nat} (h : r.toNat = a + 2 ^ 32 * b) (ha : a < 2 ^ 32) : (BitVec.setWidth 32 r).toNat = a := by
  rw [BitVec.toNat_setWidth, h]; omega

theorem tops_hi {r : BitVec 64} {a b : Nat} (h : r.toNat = a + 2 ^ 32 * b) (ha : a < 2 ^ 32) : (r >>> 32).toNat = b := by
  rw [BitVec.toNat_ushiftRight, h, Nat.shiftRight_eq_div_pow]; omega

/-! ## The row with its stop bit -/

def packR (r : List Nat) : Nat := r.foldr (fun j n => j + 16 * n) 1

theorem packR_cons (j : Nat) (r : List Nat) : packR (j :: r) = j + 16 * packR r := rfl

theorem packR_pos (r : List Nat) : 1 ≤ packR r := by
  induction r with
  | nil => exact Nat.le_refl 1
  | cons j r ih => rw [packR_cons]; omega

/-- Only the empty row is 1. -/
theorem packR_one {r : List Nat} : packR r = 1 ↔ r = [] := by
  cases r with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons j r =>
    refine ⟨fun h => ?_, fun h => by cases h⟩
    have := packR_pos r
    rw [packR_cons] at h; omega

/-- The next number and the rest. -/
theorem packR_step {j : Nat} {r : List Nat} (hj : j < 16) : packR (j :: r) % 16 = j ∧ packR (j :: r) / 16 = packR r := by
  rw [packR_cons]; omega

/-- A number of `c` digits is its digits. -/
theorem digits (c : Nat) : ∀ z : Nat, z < 16 ^ c → ((List.range c).map fun i => z / 16 ^ i % 16).foldr (fun j n => j + 16 * n) 0 = z := by
  induction c with
  | zero => intro z h; simp at h; subst h; rfl
  | succ c ih =>
    intro z h
    have h1 : z / 16 < 16 ^ c := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      rwa [Nat.pow_succ] at h
    have h2 := ih (z / 16) h1
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldr_cons]
    have e : (fun i => z / 16 ^ i % 16) ∘ Nat.succ = fun i => z / 16 / 16 ^ i % 16 := by
      funext i
      show z / 16 ^ (i + 1) % 16 = _
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    rw [e, h2, Nat.pow_zero, Nat.div_one]
    omega

/-- **The row as the text packs it**: no digit stands above the count, so the stop bit over the 24 bits is the row's own. -/
theorem pack_row {y : Nat} {r : List Nat} (h : rowR y = some r) (hz : y % 2 ^ 24 < 16 ^ (y / 2 ^ 24 % 8)) :
    y % 2 ^ 24 + 2 ^ (4 * r.length) = packR r ∧ y % 2 ^ 24 < 2 ^ (4 * r.length) := by
  unfold rowR at h
  by_cases h7 : y / 2 ^ 24 % 8 = 7
  · rw [ite_eq_left h7] at h; cases h
  rw [ite_eq_right h7] at h
  have e := Option.some.inj h
  obtain ⟨c, hc⟩ : ∃ c, y / 2 ^ 24 % 8 = c := ⟨_, rfl⟩
  rw [hc] at e hz
  have hl : r.length = c := by rw [← e]; simp
  have hp : (2 : Nat) ^ (4 * r.length) = 16 ^ c := by rw [hl, Nat.pow_mul]
  rw [hp]
  refine ⟨?_, hz⟩
  have hd : ∀ i, i < c → y / 16 ^ i % 16 = y % 2 ^ 24 / 16 ^ i % 16 := by
    intro i hi
    have hc6 : c ≤ 6 := by omega
    have e1 : (2 : Nat) ^ 24 = 16 ^ i * (16 * 16 ^ (5 - i)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add, show i + (5 - i + 1) = 6 by omega]
    rw [e1, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  have er : r = (List.range c).map fun i => y % 2 ^ 24 / 16 ^ i % 16 := by
    rw [← e]
    exact List.map_congr_left fun i hi => hd i (List.mem_range.mp hi)
  unfold packR
  rw [row_base r 1, hl, Nat.mul_one]
  congr 1
  rw [er]
  exact (digits c _ hz).symm

end ConLecheX86.F2.Prove.F7.ProjField16
