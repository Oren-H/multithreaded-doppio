import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.G4.P6Spec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.Prove.F11.G4.Part144

variable [XHost]

/-- `k` word cells (contents any) from `a` upward. -/
def cellsDown (a : BitVec 64) : Nat → SepProp
  | 0 => emp
  | k + 1 => memRegion a 8 ∗ cellsDown (a + 8#64) k

/-- A region of `8 k` bytes is `k` word cells. -/
theorem memRegion_cellsDown : ∀ (k : Nat) (a : BitVec 64), 8 * k ≤ 2 ^ 64 →
    memRegion a (8 * k) = cellsDown a k
  | 0, a, _ => by rw [show 8 * 0 = 0 from rfl, memRegion_zero]; rfl
  | k + 1, a, hk => by
    rw [show 8 * (k + 1) = 8 + 8 * k from by lia, memRegion_split _ 8 (8 * k) (by lia),
      memRegion_cellsDown k (a + BitVec.ofNat 64 8) (by lia)]
    rfl

/-- The address `8 k` bytes below `r`, as a number. -/
theorem toNat_sub8k {k : Nat} {r : BitVec 64} (h : 8 * k ≤ r.toNat) (hk : 8 * k ≤ 2 ^ 64) :
    (r - BitVec.ofNat 64 (8 * k)).toNat = r.toNat - 8 * k := by
  have hr := r.isLt
  rcases Nat.eq_or_lt_of_le hk with he | hlt
  · have h0 : BitVec.ofNat 64 (8 * k) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, ← he]
      simp
    rw [h0]
    have : r.toNat - 8 * k = r.toNat := by lia
    rw [this]
    simp
  · rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    lia

/-- `i + j` cells are `i` cells and `j` cells above them. -/
theorem cellsDown_add : ∀ (i j : Nat) (a : BitVec 64),
    cellsDown a (i + j) = cellsDown a i ∗ cellsDown (a + BitVec.ofNat 64 (8 * i)) j
  | 0, j, a => by
    rw [show 0 + j = j from by lia, show 8 * 0 = 0 from rfl]
    simp only [cellsDown, emp_sepConj]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp
  | i + 1, j, a => by
    rw [show i + 1 + j = (i + j) + 1 from by lia]
    simp only [cellsDown]
    rw [cellsDown_add i j (a + 8#64), sepConj_assoc]
    congr 2
    have e : a + 8#64 + BitVec.ofNat 64 (8 * i) = a + BitVec.ofNat 64 (8 * (i + 1)) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : (8 : Nat) * (i + 1) = 8 * i + 8 := by lia
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1]
      lia
    rw [e]

/-- **The stack area split into its top `k` word cells and the rest.** -/
theorem frameN (k : Nat) {lo r : BitVec 64} (h : lo.toNat + 8 * k ≤ r.toNat) (hk : 8 * k ≤ 2 ^ 64) :
    memRegion lo (r.toNat - lo.toNat) = cellsDown (r - BitVec.ofNat 64 (8 * k)) k ∗
      memRegion lo ((r - BitVec.ofNat 64 (8 * k)).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8 * k) h, memRegion_cellsDown k _ hk,
    toNat_sub8k (by lia) hk]

/-- **The frame of `ib_class_minor_ty` at the return**: the area below the return address is the thirteen
slots, the four saved registers, and the rest. -/
theorem frame17s {lo r : BitVec 64} (h : lo.toNat + 136 ≤ (r + 136#64).toNat) :
    memRegion lo ((r + 136#64).toNat - lo.toNat) =
      cellsDown r 13 ∗ (memRegion (r + 104#64) 8 ∗ (memRegion (r + 112#64) 8 ∗
        (memRegion (r + 120#64) 8 ∗ (memRegion (r + 128#64) 8 ∗ memRegion lo (r.toNat - lo.toNat))))) := by
  rw [frameN 17 h (by lia)]
  have e0 : r + 136#64 - BitVec.ofNat 64 (8 * 17) = r := by
    rw [show (8 : Nat) * 17 = 136 from rfl]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e0, show (17 : Nat) = 13 + 4 from rfl, cellsDown_add 13 4]
  rw [show (8 : Nat) * 13 = 104 from rfl]
  have e1 : r + BitVec.ofNat 64 104 + 8#64 = r + 112#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 112#64 + 8#64 = r + 120#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 120#64 + 8#64 = r + 128#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [cellsDown, e1, e2, e3, sepConj_emp, sepConj_assoc]

end ConLecheX86.Prove.F11.G4.Part144
