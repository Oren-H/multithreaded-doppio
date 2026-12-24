import ConLecheX86.Prove.F0.LayoutSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout

namespace ConLecheX86.Prove.F0.Layout

/-! ## Helpers (pure) -/

/-- The text's clamped log lies in `[mn, mx]` when `1 ≤ mn ≤ mx`. -/
theorem logOf_range (y mn mx : Nat) (h1 : 1 ≤ mn) (h2 : mn ≤ mx) :
    mn ≤ logOf y mn mx ∧ logOf y mn mx ≤ mx := by
  refine ⟨?_, Nat.min_le_right _ _⟩
  unfold logOf
  refine Nat.le_min.mpr ⟨?_, h2⟩
  obtain ⟨k, rfl⟩ : ∃ k, mn = k + 1 := ⟨mn - 1, by omega⟩
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hm : 2 ^ (k + 1) ≤ max y (2 ^ (k + 1)) := Nat.le_max_right _ _
  have e : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have hp : 2 ^ k ≤ max y (2 ^ (k + 1)) - 1 := by omega
  have hne : max y (2 ^ (k + 1)) - 1 ≠ 0 := by omega
  have := (Nat.le_log2 hne).mpr hp
  omega

/-- `getD` of a constant list. -/
theorem getD_replicate' {α : Type} (n i : Nat) (a d : α) :
    (List.replicate n a).getD i d = if i < n then a else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- The load bound lies below the capacity once there are at least 4 slots. -/
theorem hotLimit_lt (lg : Nat) (h : 2 ≤ lg) : hotLimit lg < 2 ^ lg := by
  have h4 : 4 ≤ 2 ^ lg := Nat.pow_le_pow_right (n := 2) (by decide) h
  show 2 ^ lg - 2 ^ lg / 4 < 2 ^ lg
  generalize 2 ^ lg = n at *
  omega

theorem hot0_slot (base : BitVec 64) (lg i : Nat) {near : Nat} : (hot0 base lg near).slot i = 0 := by
  simp only [HotImg.slot, hot0, getD_replicate']
  split <;> rfl

theorem hot0_occ (base : BitVec 64) (lg : Nat) {near : Nat} : (hot0 base lg near).occ = 0 := by
  unfold HotImg.occ
  rw [List.filter_eq_nil_iff.mpr (fun i _ => by rw [hot0_slot]; decide)]
  rfl

/-- (No `simp` on `bv0`: core's `List.reduceReplicate` would spell out its 65,536 cells.) -/
theorem bv0_slot (W : BitVec 64) (i : Nat) : (bv0 W).slot i = 0 := by
  show ((List.replicate 65536 (0 : BitVec 32)).getD i 0).toNat = 0
  rw [getD_replicate']
  split <;> rfl

variable [XHost]

omit [XHost] in
/-- `W' + c` as a number, when it does not wrap. -/
theorem at'_toNat (W : BitVec 64) (c : Nat) (h : W.toNat + c < 2 ^ 64) : (at' W c).toNat = W.toNat + c := by
  show (W + BitVec.ofNat 64 c).toNat = W.toNat + c
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

end ConLecheX86.Prove.F0.Layout
